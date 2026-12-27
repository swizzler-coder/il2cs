// Decompiles every wanted function in parallel. Arguments: native folder, output file, threads, [name filter]
//@category il2cs
import ghidra.app.decompiler.*;
import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.*;
import ghidra.program.model.data.*;
import ghidra.program.model.listing.*;
import ghidra.program.model.pcode.*;
import ghidra.program.model.symbol.*;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class Il2csDecompile extends GhidraScript {
	private static String json(String s) {
		StringBuilder b = new StringBuilder("\"");
		for (char c : s.toCharArray()) {
			if (c == '"' || c == '\\') b.append('\\').append(c);
			else if (c == '\n') b.append("\\n");
			else if (c < 32 || c > 126) b.append(String.format("\\u%04x", (int) c));
			else b.append(c);
		}
		return b.append('"').toString();
	}

	private DataType parse(String text) {
		if (text.startsWith("=")) text = text.substring(1);
		int stars = 0;
		while (text.endsWith("*")) { text = text.substring(0, text.length() - 1); stars++; }
		DataTypeManager dtm = currentProgram.getDataTypeManager();
		DataType t = switch (text) {
			case "void" -> VoidDataType.dataType; case "bool" -> BooleanDataType.dataType; case "wchar16" -> WideChar16DataType.dataType;
			case "sbyte" -> SignedByteDataType.dataType; case "byte" -> ByteDataType.dataType; case "short" -> ShortDataType.dataType;
			case "ushort" -> UnsignedShortDataType.dataType; case "int" -> IntegerDataType.dataType; case "uint" -> UnsignedIntegerDataType.dataType;
			case "longlong" -> LongLongDataType.dataType; case "ulonglong" -> UnsignedLongLongDataType.dataType;
			case "float" -> FloatDataType.dataType; case "double" -> DoubleDataType.dataType;
			default -> dtm.getDataType(new CategoryPath("/il2cs"), text);
		};
		if (t == null) t = stars > 0 ? VoidDataType.dataType : LongLongDataType.dataType;
		for (int i = 0; i < stars; i++) t = new PointerDataType(t, 8, dtm);
		return t;
	}

	private void prototype(Function f, String[] c, int first) throws Exception {
		List<ParameterImpl> params = new ArrayList<>();
		for (int i = first + 1; i < c.length; i++) {
			int q = c[i].indexOf(' ');
			params.add(new ParameterImpl(c[i].substring(q + 1), parse(c[i].substring(0, q)), currentProgram));
		}
		f.updateFunction("__fastcall", new ReturnParameterImpl(parse(c[first]), currentProgram), params,
			Function.FunctionUpdateType.DYNAMIC_STORAGE_ALL_PARAMS, true, SourceType.USER_DEFINED);
	}

	/** Folded functions are decompiled once for every method they stand for, each time with that method's own types. */
	private void variants(String[] args, int threads, PrintWriter out, String filter) throws Exception {
		AddressSpace space = currentProgram.getAddressFactory().getDefaultAddressSpace();
		Map<String, Deque<String[]>> left = new LinkedHashMap<>();
		Map<String, String[]> neutral = new HashMap<>();
		for (String row : Files.readAllLines(Paths.get(args[0], "variants.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t");
			if (filter == null || chosen(c[2], filter)) left.computeIfAbsent(c[0], k -> new ArrayDeque<>()).add(c);
		}
		for (String row : Files.readAllLines(Paths.get(args[0], "functions.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t");
			if (left.containsKey(c[0])) neutral.put(c[0], c);
		}
		Map<String, Function> at = new HashMap<>();
		Map<String, Set<Function>> calls = new HashMap<>();
		for (String a : left.keySet()) {
			Function f = currentProgram.getFunctionManager().getFunctionAt(space.getAddress(Long.parseUnsignedLong(a, 16)));
			at.put(a, f); calls.put(a, f.getCalledFunctions(monitor));
		}
		List<DecompInterface> pool = new ArrayList<>();
		for (int t = 0; t < threads; t++) pool.add(open());
		int rounds = 0;
		AtomicInteger done = new AtomicInteger(), failed = new AtomicInteger();
		while (!left.isEmpty()) {
			rounds++;
			ConcurrentLinkedQueue<String[]> work = new ConcurrentLinkedQueue<>();
			Set<Function> chosen = new HashSet<>(), touched = new HashSet<>();
			for (Iterator<Map.Entry<String, Deque<String[]>>> i = left.entrySet().iterator(); i.hasNext();) {
				Map.Entry<String, Deque<String[]>> e = i.next();
				Function f = at.get(e.getKey());
				Set<Function> uses = new HashSet<>(calls.get(e.getKey()));
				uses.remove(f);
				if (touched.contains(f) || !Collections.disjoint(uses, chosen)) continue;  // a caller must see the neutral prototype
				chosen.add(f); touched.addAll(uses);
				work.add(e.getValue().poll());
				if (e.getValue().isEmpty()) i.remove();
			}
			List<String[]> all = new ArrayList<>(work);
			for (String[] c : all) prototype(at.get(c[0]), c, 3);
			List<Thread> running = new ArrayList<>();
			for (DecompInterface d : pool) {
				d.flushCache();
				Thread t = new Thread(() -> {
					String[] c;
					while ((c = work.poll()) != null) { if (!decompile(d, at.get(c[0]), c[2], c[1], out)) failed.incrementAndGet(); done.incrementAndGet(); }
				});
				t.start(); running.add(t);
			}
			for (Thread t : running) t.join();
			for (String[] c : all) prototype(at.get(c[0]), neutral.get(c[0]), 3);
		}
		for (DecompInterface d : pool) d.dispose();
		println("folded methods " + done.get() + " failed " + failed.get() + " in " + rounds + " rounds");
	}

	/** Signature of each interface method, by the name of the interface's global and the slot. */
	private final Map<String, String[]> interfaces = new HashMap<>();
	/** Signature of the method a global stands for. */
	private final Map<String, String> methods = new HashMap<>();

	private Varnode plain(Varnode v) {
		while (v != null && v.getDef() != null && (v.getDef().getOpcode() == PcodeOp.CAST || v.getDef().getOpcode() == PcodeOp.COPY || v.getDef().getOpcode() == PcodeOp.INDIRECT)) v = v.getDef().getInput(0);
		return v;
	}

	/** The name of the global a value was read from. */
	private String global(Varnode v) {
		v = plain(v);
		if (v == null) return null;
		Address a = v.isAddress() ? v.getAddress() : null;
		PcodeOp def = v.getDef();
		if (a == null && def != null && def.getOpcode() == PcodeOp.PTRSUB && def.getInput(1).isConstant()) a = toAddr(def.getInput(1).getOffset());
		if (a == null && def != null && def.getOpcode() == PcodeOp.LOAD) { Varnode p = plain(def.getInput(1)); if (p != null && p.isConstant()) a = toAddr(p.getOffset()); }
		if (a == null && def != null && def.getOpcode() == PcodeOp.CALL && def.getNumInputs() > 1 && called(currentProgram, def).startsWith("il2cpp_init")) return global(def.getInput(1));  // passed through an initialiser
		if (a == null) return null;
		Symbol s = currentProgram.getSymbolTable().getPrimarySymbol(a);
		return s == null ? null : s.getName();
	}

	/** The interface a value stands for when it was read from the interface's global. */
	private String[] kind(Varnode v) {
		String n = global(v);
		return n == null ? null : interfaces.get(n);
	}

	/** Exact signature of a call that hands over the method it stands for, when the called function was declared differently. */
	private String exact(PcodeOp op) {
		if (op.getOpcode() != PcodeOp.CALL) return null;
		Function f = currentProgram.getFunctionManager().getFunctionAt(op.getInput(0).getAddress());
		if (f == null || f.getName().startsWith("il2cpp_")) return null;
		for (int k = op.getNumInputs() - 1; k > 0; k--) {
			String n = global(op.getInput(k)), row = n == null ? null : methods.get(n);
			if (row == null) continue;
			String[] c = row.split(",");
			boolean hidden = c[0].startsWith("=") && f.getParameterCount() > 0 && f.getParameter(0).getName().equals("__return_storage_ptr__") || f.getReturn().isForcedIndirect();
			if (k != c.length - 1 && !(hidden && k == c.length)) continue;
			if (k <= f.getParameterCount() && f.getParameter(k - 1).getDataType() instanceof AbstractIntegerDataType t && t.getLength() == 8) continue;  // a delegate is given the method it will call
			boolean same = f.getSignature().getArguments().length == c.length - 1 && f.getSignature().getReturnType().getName().equals(parse(c[0]).getName());
			for (int i = 1; same && i < c.length; i++) same = f.getSignature().getArguments()[i - 1].getDataType().getName().equals(parse(c[i]).getName());
			return same ? null : row;
		}
		return null;
	}

	private static String called(Program p, PcodeOp op) {
		if (op.getOpcode() != PcodeOp.CALL) return "";
		Function f = p.getFunctionManager().getFunctionAt(op.getInput(0).getAddress());
		return f == null ? "" : f.getName();
	}

	/** Shape of the method an interface lookup finds, following the table search in front of it. */
	private String lookup(Varnode v, int depth) {
		v = plain(v);
		if (v == null || depth > 6 || v.getDef() == null) return null;
		PcodeOp op = v.getDef();
		if (called(currentProgram, op).startsWith("il2cpp_interface_lookup") && op.getNumInputs() > 3) {
			String[] rows = kind(op.getInput(2));
			Varnode slot = plain(op.getInput(3));
			return rows != null && slot.isConstant() && slot.getOffset() < rows.length ? rows[(int) slot.getOffset()] : null;
		}
		if (op.getOpcode() == PcodeOp.LOAD) return lookup(op.getInput(1), depth + 1);
		if (op.getOpcode() == PcodeOp.PTRSUB || op.getOpcode() == PcodeOp.PTRADD || op.getOpcode() == PcodeOp.INT_ADD) return lookup(op.getInput(0), depth + 1);
		if (op.getOpcode() == PcodeOp.MULTIEQUAL) for (int i = 0; i < op.getNumInputs(); i++) { String s = lookup(op.getInput(i), depth + 1); if (s != null) return s; }
		return null;
	}

	/** {address of a call: signature} for calls through interfaces, whose arguments the decompiler can only guess. */
	private Map<Address, String> sites(HighFunction h) {
		Map<Address, String> out = new HashMap<>();
		for (Iterator<PcodeOpAST> i = h.getPcodeOps(); i.hasNext();) {
			PcodeOp op = i.next();
			if (op.getOpcode() == PcodeOp.CALLIND) {
				String shape = lookup(op.getInput(0), 0);
				if (shape != null && !shape.isEmpty()) out.put(op.getSeqnum().getTarget(), shape);
			}
			String row = exact(op);
			if (row != null) { out.put(op.getSeqnum().getTarget(), row); continue; }
			if (called(currentProgram, op).startsWith("il2cpp_virtual_invoke")) {
				for (int k = 1; k + 1 < op.getNumInputs() && k < 3; k++) {
					Varnode slot = plain(op.getInput(k));
					if (!slot.isConstant()) continue;
					String[] c = method(op.getInput(k + 1), (int) slot.getOffset() & 0xFFFF);
					if (c == null) continue;
					List<String> s = new ArrayList<>(Arrays.asList(c));
					s.remove(s.size() - 1);
					s.add(k, "ulonglong");
					out.put(op.getSeqnum().getTarget(), String.join(",", s));
					break;
				}
				continue;
			}
			if (!called(currentProgram, op).startsWith("il2cpp_interface_invoke")) continue;
			for (int k = 1; k + 1 < op.getNumInputs() && k < 3; k++) {
				Varnode slot = plain(op.getInput(k));
				String[] rows = kind(op.getInput(k + 1));
				if (rows == null || !slot.isConstant() || slot.getOffset() >= rows.length || rows[(int) slot.getOffset()].isEmpty()) continue;
				List<String> s = new ArrayList<>(Arrays.asList(rows[(int) slot.getOffset()].split(",")));
				s.remove(s.size() - 1);
				s.addAll(k, List.of("ulonglong", "Il2CppClass*"));
				out.put(op.getSeqnum().getTarget(), String.join(",", s));
				break;
			}
		}
		return out;
	}

	/** Signature of a virtual method, taken from the type of the object and the slot. */
	private int vtable = 0x138;
	private String[] method(Varnode v, int slot) {
		for (int i = 0; i < 4 && v != null; i++) {
			DataType t = v.getHigh() == null ? null : v.getHigh().getDataType();
			if (t instanceof Pointer p && p.getDataType() instanceof Structure s && s.getNumDefinedComponents() > 0 && s.getDefinedComponents()[0].getDataType() instanceof Pointer k && k.getDataType() instanceof Structure c) {
				DataTypeComponent x = c.getComponentContaining(vtable + 16 * slot);
				if (x != null && x.getDataType().getName().startsWith("VirtualInvoke_")) return x.getDataType().getName().substring(14).replace("voidp", "void*").split("_");
			}
			if (v.getDef() == null || v.getDef().getOpcode() != PcodeOp.CAST && v.getDef().getOpcode() != PcodeOp.COPY) return null;
			v = v.getDef().getInput(0);
		}
		return null;
	}

	// ---- catch blocks ------------------------------------------------------------------------------
	private Address cave, flags;
	/** Address ranges of the code inside each try block: {number, from, to}. */
	private final Map<Address, List<long[]>> guarded = new HashMap<>();

	private byte[] near(int first, int second, long at, int size, long target, int... tail) {
		java.nio.ByteBuffer b = java.nio.ByteBuffer.allocate(size).order(java.nio.ByteOrder.LITTLE_ENDIAN);
		if (first >= 0) b.put((byte) first);
		b.put((byte) second);
		if (first == 0x48) b.put((byte) tail[0]);
		b.putInt((int) (target - (at + size)));
		for (int i = first == 0x48 ? 1 : 0; i < tail.length; i++) b.put((byte) tail[i]);
		return b.array();
	}

	private byte[] frame(int[] head, int offset, int... tail) {
		java.nio.ByteBuffer b = java.nio.ByteBuffer.allocate(head.length + 4 + tail.length).order(java.nio.ByteOrder.LITTLE_ENDIAN);
		for (int x : head) b.put((byte) x);
		b.putInt(offset);
		for (int x : tail) b.put((byte) x);
		return b.array();
	}

	private class Stub {
		final ByteArrayOutputStream code = new ByteArrayOutputStream();
		final long start = cave.getOffset();
		long here() { return start + code.size(); }
		void add(byte[] b) { code.writeBytes(b); }
		void jump(long to) { add(near(-1, 0xE9, here(), 5, to)); }
		void set(long flag) { add(near(0xC6, 0x05, here(), 7, flag, 1)); }

		/** Copies an instruction to another place without changing what it does. */
		void move(Instruction i) throws Exception {
			byte[] b = i.getBytes();
			long at = i.getAddress().getOffset(), end = at + b.length;
			int op = b[0] & 0xFF;
			if (op == 0xE8 || op == 0xE9) { add(near(-1, op, here(), 5, end + java.nio.ByteBuffer.wrap(b, 1, 4).order(java.nio.ByteOrder.LITTLE_ENDIAN).getInt())); return; }
			if (op == 0xEB) { jump(end + b[1]); return; }
			if (op >= 0x70 && op < 0x80) { add(near(0x0F, op + 0x10, here(), 6, end + b[1])); return; }
			if (op == 0x0F && (b[1] & 0xF0) == 0x80) { add(near(0x0F, b[1] & 0xFF, here(), 6, end + java.nio.ByteBuffer.wrap(b, 2, 4).order(java.nio.ByteOrder.LITTLE_ENDIAN).getInt())); return; }
			Set<Long> places = new HashSet<>();
			for (int k = 0; k < i.getNumOperands(); k++) for (Object x : i.getOpObjects(k)) {
				if (x instanceof Address y) places.add(y.getOffset());
				if (x instanceof ghidra.program.model.scalar.Scalar y) places.add(y.getUnsignedValue());
			}
			for (int k = 2; k + 4 <= b.length; k++) {
				java.nio.ByteBuffer w = java.nio.ByteBuffer.wrap(b, k, 4).order(java.nio.ByteOrder.LITTLE_ENDIAN);
				long target = end + w.getInt();
				if ((b[k - 1] & 0xC7) == 5 && places.contains(target)) { java.nio.ByteBuffer.wrap(b).order(java.nio.ByteOrder.LITTLE_ENDIAN).putInt(k, (int) (target - here() - b.length)); break; }
			}
			add(b);
		}
	}

	private interface Fill { void run(Stub s, List<Instruction> moved) throws Exception; }

	/** Replaces the instructions at an address by a jump to new code that ends up behind them. */
	private void detour(Address at, Fill fill) throws Exception {
		Listing listing = currentProgram.getListing();
		List<Instruction> moved = new ArrayList<>();
		Address next = at;
		while (next.subtract(at) < 5) {
			Instruction i = listing.getInstructionAt(next);
			if (i == null) { new ghidra.app.cmd.disassemble.DisassembleCommand(next, null, true).applyTo(currentProgram, monitor); i = listing.getInstructionAt(next); }
			if (i == null) throw new Exception("no instruction at " + next);
			moved.add(i);
			next = next.add(i.getLength());
		}
		Stub s = new Stub();
		fill.run(s, moved);
		s.jump(next.getOffset());
		currentProgram.getMemory().setBytes(cave, s.code.toByteArray());
		listing.clearCodeUnits(at, next.subtract(1), false);
		currentProgram.getMemory().setBytes(at, near(-1, 0xE9, at.getOffset(), 5, s.start));
		new ghidra.app.cmd.disassemble.DisassembleCommand(at, new AddressSet(at, at.add(4)), false).applyTo(currentProgram, monitor);
		cave = cave.add((s.code.size() + 31) & ~15);
	}

	private Address flag(String name, DataType t) throws Exception {
		Address a = flags;
		flags = flags.add(16);
		currentProgram.getSymbolTable().createLabel(a, name, SourceType.USER_DEFINED).setPrimary();
		currentProgram.getListing().createData(a, t);
		return a;
	}

	/** Where an unconditional jump goes, null for other instructions. */
	private Address target(Instruction i) {
		return i != null && i.getFlowType().isJump() && i.getFlowType().isUnConditional() && i.getFlows().length == 1 ? i.getFlows()[0] : null;
	}

	private boolean inside(Address a, List<Address> starts, List<Address> ends) {
		for (int i = 0; a != null && i < starts.size(); i++) if (a.compareTo(starts.get(i)) >= 0 && a.compareTo(ends.get(i)) < 0) return true;
		return false;
	}

	/** The place where the program leaves a try block at the end of one of its parts, null when that part goes on elsewhere in the try block or returns. */
	private Address exit(Address end, List<Address> starts, List<Address> ends) {
		Instruction last = currentProgram.getListing().getInstructionBefore(end), next = currentProgram.getListing().getInstructionAt(end);
		if (last == null || next == null) return null;
		boolean joined = last.getAddress().add(last.getLength()).equals(end);
		if (joined && target(last) != null) return outside(target(last), starts, ends) ? last.getAddress() : null;
		if (joined && last.getFallThrough() == null || !outside(end, starts, ends)) return null;
		return end;
	}

	/** Does nothing follow but an exception? */
	private boolean dead(Address a) {
		for (int k = 0; k < 4 && a != null; k++) {
			Instruction i = currentProgram.getListing().getInstructionAt(a);
			if (i == null) return false;
			if (i.getFlowType().isCall()) {
				Function f = i.getFlows().length == 1 ? getFunctionAt(i.getFlows()[0]) : null;
				return i.getFallThrough() == null || f != null && f.hasNoReturn();
			}
			a = target(i) != null ? target(i) : i.getFallThrough();
			if (i.getFlowType().isConditional()) return false;
		}
		return false;
	}

	/** Where a branch in the try block leaves it, as the end of a loop does; the end of one of its parts if there is a choice. */
	private Address branch(List<Address> starts, List<Address> ends, Address to) {
		TreeSet<Address> found = new TreeSet<>();
		for (int k = 0; k < starts.size(); k++) for (Address a = starts.get(k); a != null && a.compareTo(ends.get(k)) < 0; ) {
			Instruction i = currentProgram.getListing().getInstructionAt(a);
			if (i == null) break;
			if (i.getFlowType().isJump() && i.getFlowType().isConditional()) for (Address x : i.getFlows()) if (outside(x, starts, ends) && !dead(x)) found.add(x);
			a = a.add(i.getLength());
		}
		for (Address e : ends) if (found.contains(e)) return e;
		for (Address x : found) if (x.compareTo(to) < 0) return x;
		return found.isEmpty() ? null : found.first();
	}

	/** Does the program stay out of the try block from here on? Pieces of it that cannot fail are not listed as part of it. */
	private boolean outside(Address from, List<Address> starts, List<Address> ends) {
		ArrayDeque<Address> ahead = new ArrayDeque<>(List.of(from));
		Set<Address> passed = new HashSet<>();
		while (!ahead.isEmpty() && passed.size() < 300) {
			Address a = ahead.poll();
			if (inside(a, starts, ends)) return false;
			Instruction i = currentProgram.getListing().getInstructionAt(a);
			if (i == null || !passed.add(a) || i.getFlowType().isCall()) continue;
			if (i.getFallThrough() != null) ahead.add(i.getFallThrough());
			if (i.getFlowType().isJump()) ahead.addAll(Arrays.asList(i.getFlows()));
		}
		return true;
	}

	/** The first place outside after a part of the try block that only seems to end. */
	private Address way(Address from, List<Address> starts, List<Address> ends) {
		Set<Address> passed = new HashSet<>();
		for (Address a = from; a != null && passed.add(a) && !inside(a, starts, ends); ) {
			Instruction i = currentProgram.getListing().getInstructionAt(a);
			if (i == null || i.getFlowType().isCall()) return null;
			if (outside(a, starts, ends)) return a;
			if (i.getFlowType().isJump() && i.getFlowType().isConditional()) for (Address x : i.getFlows()) if (outside(x, starts, ends)) return x;
			a = target(i) != null ? target(i) : i.getFallThrough();
		}
		return null;
	}

	/** Exceptions jump into catch blocks behind the decompiler's back. An explicit branch at the end of each try block makes them visible. */
	private Set<String> showCatches(String folder, boolean finals) throws Exception {
		AddressSpace space = currentProgram.getAddressFactory().getDefaultAddressSpace();
		ghidra.program.model.mem.Memory memory = currentProgram.getMemory();
		long top = memory.getMaxAddress().getOffset() + 0x10000 & ~0xFFFFL;
		for (ghidra.program.model.mem.MemoryBlock b : memory.getBlocks()) if (b.getStart().getAddressSpace() == space) top = Math.max(top, b.getEnd().getOffset() + 0x10000 & ~0xFFFFL);
		if (!finals) {
		cave = space.getAddress(top); flags = space.getAddress(top + 0x100000);
		memory.createInitializedBlock("il2cs_code", cave, 0x40000, (byte) 0xCC, monitor, false).setExecute(true);
		memory.createInitializedBlock("il2cs_data", flags, 0x40000, (byte) 0, monitor, false).setWrite(true);
		}
		Set<String> touched = new HashSet<>();
		int n = 0;
		for (String row : Files.readAllLines(Paths.get(folder, "catches.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t", -1);
			if (c[3].isEmpty() || c[2].isEmpty()) continue;
			n++;
			if (c[3].equals("finally") != finals) continue;
			touched.add(c[0]);
			try {
				Address to = space.getAddress(Long.parseUnsignedLong(c[2].split(",")[0], 16));
				List<Address> starts = new ArrayList<>(), ends = new ArrayList<>();
				for (String r : c[5].split(" ")) {
					starts.add(space.getAddress(Long.parseUnsignedLong(r.split("-")[0], 16)));
					ends.add(space.getAddress(Long.parseUnsignedLong(r.split("-")[1], 16)));
				}
				List<Address> known = new ArrayList<>(starts);  // where the program goes can only be seen in code that is disassembled
				known.addAll(ends);
				known.add(space.getAddress(Long.parseUnsignedLong(c[0], 16)));
				for (Address e : known) if (currentProgram.getListing().getInstructionAt(e) == null) new ghidra.app.cmd.disassemble.DisassembleCommand(e, null, true).applyTo(currentProgram, monitor);
				Address leave = null;
				for (Address e : ends) {
					Instruction i = currentProgram.getListing().getInstructionAt(e);
					if (i != null && i.getFlowType().isUnConditional() && i.getFlowType().isJump() && e.add(i.getLength()).equals(to)) leave = e;
				}
				if (leave != null && !outside(leave, starts, ends)) leave = null;  // a rare case that goes on in the middle of the try block
				if (leave == null) for (int late = 0; late < 2 && leave == null; late++) {
					for (Address e : ends) {
						Address x = exit(e, starts, ends);
						if (x != null && !dead(x) && x.compareTo(to) < 0 == (late == 0) && (leave == null || late == 0 == x.compareTo(leave) > 0)) leave = x;
					}
					if (leave == null && late == 0) leave = branch(starts, ends, to);
				}
				if (leave == null) for (Address e : ends) if (leave == null) leave = way(e, starts, ends);
				if (leave == null) for (Address e : ends) if (e.compareTo(to) < 0) leave = e;
				String[] slots = c[6].split(",");
				int slot = Integer.parseInt(slots[0]), counter = Integer.parseInt(slots[1]);
				long begin = flag("il2cpp_try_" + n, ByteDataType.dataType).getOffset(), end = flag("il2cpp_leave_" + n, ByteDataType.dataType).getOffset(),
					hit = flag("il2cpp_caught_" + n, ByteDataType.dataType).getOffset(), value = flag("il2cpp_exception_" + n, new PointerDataType(VoidDataType.dataType, 8, currentProgram.getDataTypeManager())).getOffset();
				long before = cave.getOffset();
				detour(starts.get(0), (s, moved) -> { s.set(begin); for (Instruction i : moved) s.move(i); });
				List<long[]> parts = guarded.computeIfAbsent(space.getAddress(Long.parseUnsignedLong(c[0], 16)), k -> new ArrayList<>());
				parts.add(new long[] { n, before, cave.getOffset() });
				for (int i = 0; i < starts.size(); i++) parts.add(new long[] { n, starts.get(i).getOffset(), ends.get(i).getOffset() });
				Address from = leave;
				detour(leave, (s, moved) -> {
					s.add(near(0x80, 0x3D, s.here(), 7, hit, 0));
					Stub x = s;
					int patch = x.code.size();
					x.add(new byte[6]);
					x.set(end);
					int k = 0;
					while (k < moved.size() && !moved.get(k).getAddress().equals(to)) x.move(moved.get(k++));
					Address after = moved.get(moved.size() - 1).getAddress().add(moved.get(moved.size() - 1).getLength());
					if (k == moved.size() || !moved.get(k - 1).getFlowType().isUnConditional()) x.jump(k == moved.size() ? after.getOffset() : to.getOffset());
					long landing = x.here();
					if (slot != -1) {
						x.add(near(0x48, 0x8B, x.here(), 7, value, 0x05));
						x.add(frame(new int[] { 0x48, 0x89, 0x84, 0x24 }, slot));
						if (counter != -1) x.add(frame(new int[] { 0xC7, 0x84, 0x24 }, counter, 1, 0, 0, 0));
					}
					if (k < moved.size()) while (k < moved.size()) x.move(moved.get(k++));
					else x.jump(to.getOffset());
					byte[] all = x.code.toByteArray();
					byte[] branch = near(0x0F, 0x85, x.start + patch, 6, landing);
					System.arraycopy(branch, 0, all, patch, 6);
					x.code.reset(); x.code.writeBytes(all);
				});
			} catch (Exception e) { println("catch " + c[0] + ": " + e); }
		}
		println("catch blocks " + n + " in " + touched.size() + " functions");
		return touched;
	}

	/** Decompiles functions that call interfaces a second time, with the signatures of those calls. */
	private void override(Function f, Address at, String signature) throws Exception {
		String[] c = signature.split(",");
		FunctionDefinitionDataType t = new FunctionDefinitionDataType("call");
		t.setReturnType(parse(c[0]));
		ParameterDefinition[] args = new ParameterDefinition[c.length - 1];
		for (int i = 1; i < c.length; i++) args[i - 1] = new ParameterDefinitionImpl("a" + i, parse(c[i]), null);
		t.setArguments(args);
		t.setCallingConvention("__fastcall");
		HighFunctionDBUtil.writeOverride(f, at, t);
	}

	/** Decompiles functions again with the signatures found for their calls. Better types may show further calls, hence the rounds. */
	private void again(Map<String[], Map<Address, String>> found, Map<String[], String> first, int threads, PrintWriter out) throws Exception {
		AddressSpace space = currentProgram.getAddressFactory().getDefaultAddressSpace();
		Map<String[], Set<Address>> known = new ConcurrentHashMap<>();
		int n = 0, all = found.size();
		for (int round = 0; round < 3 && !found.isEmpty(); round++) {
			for (Map.Entry<String[], Map<Address, String>> e : found.entrySet()) {
				Function f = currentProgram.getFunctionManager().getFunctionAt(space.getAddress(Long.parseUnsignedLong(e.getKey()[0], 16)));
				Set<Address> done = known.computeIfAbsent(e.getKey(), k -> new HashSet<>());
				for (Map.Entry<Address, String> x : e.getValue().entrySet()) if (done.add(x.getKey())) { override(f, x.getKey(), x.getValue()); n++; }
			}
			ConcurrentLinkedQueue<String[]> work = new ConcurrentLinkedQueue<>(found.keySet());
			Map<String[], Map<Address, String>> next = new ConcurrentHashMap<>();
			parallel(threads, d -> {
				String[] c;
				while ((c = work.poll()) != null) {
					Map<Address, String> more = new HashMap<>();
					String text = line(d, currentProgram.getFunctionManager().getFunctionAt(space.getAddress(Long.parseUnsignedLong(c[0], 16))), c[2], "", more);
					if (!text.endsWith("\"c\":\"\"}")) first.put(c, text);
					more.keySet().removeAll(known.get(c));
					if (!more.isEmpty()) next.put(c, more);
				}
			});
			println("signatures for " + n + " calls in " + found.size() + " functions");
			found = next;
		}
		for (String text : first.values()) out.println(text);
		println("exact calls " + n + " in " + all + " functions");
	}

	private interface Job { void run(DecompInterface d); }

	private void parallel(int threads, Job job) throws Exception {
		List<Thread> running = new ArrayList<>();
		for (int t = 0; t < threads; t++) {
			Thread x = new Thread(() -> { DecompInterface d = open(); job.run(d); d.dispose(); });
			x.start(); running.add(x);
		}
		for (Thread x : running) x.join();
	}

	/** Functions without a name take what their own code reads, so that callers pass all of it. */
	private void helpers(String folder) throws Exception {
		DecompInterface d = open();
		int n = 0;
		List<String> rows = new ArrayList<>(Files.readAllLines(Paths.get(folder, "extra.tsv"), StandardCharsets.UTF_8));
		rows.addAll(Files.readAllLines(Paths.get(folder, "helpers.tsv"), StandardCharsets.UTF_8));
		for (String row : rows) {
			String[] c = row.split("\t");
			boolean invoker = c[1].matches("(interface|virtual)_invoke.*");
			if (!c[1].startsWith("sub_") && !invoker) continue;
			Function f = currentProgram.getFunctionManager().getFunctionAt(currentProgram.getAddressFactory().getDefaultAddressSpace().getAddress(Long.parseUnsignedLong(c[0], 16)));
			if (f == null) continue;
			if (invoker) {  // how many arguments it hands on is only visible in its code
				f.replaceParameters(new ArrayList<Variable>(), Function.FunctionUpdateType.DYNAMIC_STORAGE_ALL_PARAMS, true, SourceType.DEFAULT);
				f.setReturnType(DataType.DEFAULT, SourceType.DEFAULT);
				f.setSignatureSource(SourceType.DEFAULT);
			}
			DecompileResults r = d.decompileFunction(f, 400, monitor);
			if (r.getHighFunction() == null) continue;
			HighFunctionDBUtil.commitParamsToDatabase(r.getHighFunction(), true, HighFunctionDBUtil.ReturnCommitOption.COMMIT, SourceType.ANALYSIS);
			if (invoker && f.getReturnType() instanceof VoidDataType) f.setReturn(Undefined8DataType.dataType, new VariableStorage(currentProgram, currentProgram.getRegister("RAX")), SourceType.ANALYSIS);  // callers know better whether something comes back
			n++;
		}
		d.dispose();
		println("helpers " + n);
	}

	/** Does a name start with one of the names separated by commas? */
	private static boolean chosen(String name, String filter) {
		for (String x : filter.split(",")) if (name.startsWith(x)) return true;
		return false;
	}

	private DecompInterface open() {
		DecompInterface d = new DecompInterface();
		DecompileOptions options = new DecompileOptions();
		options.grabFromProgram(currentProgram);
		options.setMaxWidth(4000);
		options.setEliminateUnreachable(true);
		d.setOptions(options);
		d.toggleCCode(true); d.toggleSyntaxTree(true);
		d.openProgram(currentProgram);
		return d;
	}

	private boolean decompile(DecompInterface d, Function f, String name, String method, PrintWriter out) {
		String text = line(d, f, name, method, null);
		synchronized (out) { out.println(text); }
		return !text.endsWith("\"c\":\"\"}");
	}

	// ---- C text --------------------------------------------------------------------------------------
	private static final Set<String> NUMBERS = Set.of("float", "double", "int", "uint", "longlong", "ulonglong", "short", "ushort", "byte", "sbyte", "char", "uchar", "undefined4", "undefined8", "long", "ulong");

	private void flatten(ClangNode n, List<ClangToken> out) {
		if (n instanceof ClangTokenGroup g) for (int i = 0; i < g.numChildren(); i++) flatten(g.Child(i), out);
		else if (n instanceof ClangBreak || !(n instanceof ClangCommentToken) && n.toString() != null && !n.toString().isBlank()) out.add((ClangToken) n);
	}

	private static boolean is(List<ClangToken> t, int i, String text) { return i < t.size() && t.get(i).getText() != null && t.get(i).getText().strip().equals(text); }

	private static int skip(List<ClangToken> t, int i) { while (i < t.size() && t.get(i) instanceof ClangBreak) i++; return i; }

	/** Index of the ')' of a cast that starts here, or -1. */
	private static int cast(List<ClangToken> t, int i) {
		if (!is(t, i, "(") || !(i + 1 < t.size() && t.get(i + 1) instanceof ClangTypeToken)) return -1;
		int k = i + 2;
		while (k < t.size() && t.get(k).getText() != null && t.get(k).getText().strip().matches("\\*+")) k++;
		return is(t, k, ")") ? k : -1;
	}

	private static int close(List<ClangToken> t, int i) {
		int depth = 0;
		for (; i < t.size(); i++) {
			if (is(t, i, "(") || is(t, i, "[")) depth++;
			if ((is(t, i, ")") || is(t, i, "]")) && --depth == 0) return i;
		}
		return t.size() - 1;
	}

	/** End of the operand of a cast. */
	private static int operand(List<ClangToken> t, int i) {
		i = skip(t, i);
		int c = cast(t, i);
		if (c >= 0) return operand(t, c + 1);
		if (is(t, i, "*") || is(t, i, "-") || is(t, i, "&") || is(t, i, "!") || is(t, i, "~")) return operand(t, i + 1);
		int end = is(t, i, "(") ? close(t, i) : i;
		while (true) {
			int k = skip(t, end + 1);
			if (is(t, k, "->") || is(t, k, ".")) end = skip(t, k + 1);
			else if (is(t, k, "[") || is(t, k, "(")) end = close(t, k);
			else return end;
		}
	}

	private static boolean converts(PcodeOp op) { int c = op.getOpcode(); return c == PcodeOp.FLOAT_INT2FLOAT || c == PcodeOp.FLOAT_TRUNC || c == PcodeOp.FLOAT_FLOAT2FLOAT; }

	private static boolean resizes(PcodeOp op) { int c = op.getOpcode(); return converts(op) || c == PcodeOp.CAST || c == PcodeOp.INT_ZEXT || c == PcodeOp.INT_SEXT || c == PcodeOp.SUBPIECE; }

	private static boolean passes(PcodeOp op) { int c = op.getOpcode(); return c == PcodeOp.LOAD || c == PcodeOp.PTRSUB || c == PcodeOp.PTRADD || c == PcodeOp.COPY || c == PcodeOp.INDIRECT; }

	private static List<PcodeOp> readers(PcodeOp op) {
		List<PcodeOp> out = new ArrayList<>();
		if (op.getOutput() != null) for (Iterator<PcodeOp> i = op.getOutput().getDescendants(); i.hasNext(); ) out.add(i.next());
		return out;
	}

	/** Conversions of the value computed by the tokens [from, to], innermost first: the operations printed as casts around it. */
	private static List<PcodeOp> around(List<ClangToken> t, int from, int to, List<String> casts) {
		List<PcodeOp> all = new ArrayList<>();
		int words = 0;
		for (int i = from; i <= to; i++) {
			if (t.get(i).getPcodeOp() != null) all.add(t.get(i).getPcodeOp());
			if (t.get(i) instanceof ClangVariableToken || t.get(i) instanceof ClangFieldToken || t.get(i) instanceof ClangOpToken) words++;
		}
		Set<PcodeOp> mine = new HashSet<>(all);
		PcodeOp root = null;
		for (PcodeOp op : all) {  // the last operation is the one no other uses
			Set<PcodeOp> seen = new HashSet<>();
			Deque<PcodeOp> next = new ArrayDeque<>(readers(op));
			boolean last = true;
			while (last && !next.isEmpty() && seen.size() < 80) {
				PcodeOp x = next.poll();
				if (x == op || !seen.add(x)) continue;
				if (mine.contains(x)) last = false;
				else if (resizes(x) || passes(x)) next.addAll(readers(x));
			}
			if (last) root = op;
		}
		List<PcodeOp> out = new ArrayList<>();
		if (root == null) return out;
		PcodeOp op = root;
		boolean first = !(words == 1 && (resizes(root) || passes(root)));
		for (int steps = 0; op != null && steps < 40; steps++) {
			if (!first) {
				if (resizes(op)) out.add(op);
				else if (!(out.isEmpty() && passes(op))) break;
			}
			first = false;
			List<PcodeOp> ways = readers(op);
			if (ways.size() > 1) {
				String want = casts.size() > out.size() ? casts.get(casts.size() - 1 - out.size()) : "";
				List<PcodeOp> good = new ArrayList<>();
				for (PcodeOp x : ways) if (resizes(x) || out.isEmpty() && passes(x)) good.add(x);
				List<PcodeOp> same = new ArrayList<>();
				for (PcodeOp x : good) if (x.getOutput() != null && x.getOutput().getHigh() != null && x.getOutput().getHigh().getDataType().getName().equals(want)) same.add(x);
				ways = same.isEmpty() ? good : same;
			}
			op = ways.isEmpty() ? null : ways.get(0);
		}
		return out;
	}

	/** The C text, with number conversions written as (to_int) to tell them from casts that keep the bits. */
	private String print(String name, ClangNode root, HighFunction high) {
		List<ClangToken> t = new ArrayList<>();
		flatten(root, t);
		Set<Integer> convert = new HashSet<>(), widen = new HashSet<>();
		Set<PcodeOp> seen = new HashSet<>();
		for (int i = 0; i < t.size(); i++) {
			if (cast(t, i) < 0 || i > 0 && cast(t, i - 3 < 0 ? 0 : i - 3) == i - 1) continue;
			List<Integer> casts = new ArrayList<>();
			int k = i, c;
			while ((c = cast(t, k)) >= 0) { casts.add(k + 1); k = skip(t, c + 1); }
			boolean number = false;
			for (int x : casts) if (NUMBERS.contains(t.get(x).getText())) number = true;
			if (!number) continue;
			List<String> names = new ArrayList<>();
			for (int x : casts) names.add(t.get(x).getText().strip());
			List<PcodeOp> ops = around(t, k, operand(t, k), names);
			int o = 0, hidden = Math.max(0, ops.size() - casts.size());
			boolean unsigned = false;
			for (int x = casts.size() - 1; x >= 0 && o < ops.size(); ) {
				int code = ops.get(o).getOpcode();
				if (hidden > 0 && (code == PcodeOp.INT_ZEXT || code == PcodeOp.INT_SEXT)) { hidden--; o++; unsigned = code == PcodeOp.INT_ZEXT; continue; }
				if (code == PcodeOp.FLOAT_INT2FLOAT || code == PcodeOp.FLOAT_TRUNC || code == PcodeOp.FLOAT_FLOAT2FLOAT) { convert.add(casts.get(x)); seen.add(ops.get(o)); if (unsigned) widen.add(casts.get(x)); }
				unsigned = false;
				x--; o++;
			}
		}
		for (Iterator<PcodeOpAST> all = high.getPcodeOps(); all.hasNext(); ) {
			PcodeOp op = all.next();
			int code = op.getOpcode();
			if ((code == PcodeOp.FLOAT_INT2FLOAT || code == PcodeOp.FLOAT_TRUNC || code == PcodeOp.FLOAT_FLOAT2FLOAT) && !seen.contains(op)) println("unmarked " + name + " " + op.getSeqnum().getTarget() + " " + op.getMnemonic());
		}
		StringBuilder b = new StringBuilder();
		List<long[]> parts = guarded.getOrDefault(high.getFunction().getEntryPoint(), List.of());
		ClangNode statement = null;
		Set<String> names = new HashSet<>();
		Map<String, Integer> extra = new TreeMap<>();
		Map<String, Integer> small = new HashMap<>();
		if (high != null) for (Iterator<HighSymbol> i = high.getLocalSymbolMap().getSymbols(); i.hasNext();) {
			HighSymbol s = i.next();
			if (s.getDataType() instanceof Array a && a.getDataType().getLength() == 1 && a.getLength() <= 8) small.put(s.getName().replace('$', '_'), a.getLength());
		}
		for (ClangToken x : t) if (x instanceof ClangVariableToken) names.add(x.getText().strip().replace('$', '_'));
		for (int i = 0; i < t.size(); i++) {
			ClangToken x = t.get(i);
			if (!parts.isEmpty() && x.Parent() instanceof ClangStatement y && y != statement && !(x instanceof ClangBreak)) {
				statement = y;
				String before = b.toString().stripTrailing();
				if (y.getPcodeOp() != null && !before.isEmpty() && ";{}:".indexOf(before.charAt(before.length() - 1)) >= 0) {
					long at = y.getPcodeOp().getSeqnum().getTarget().getOffset();
					Set<Long> done = new HashSet<>();
					for (long[] q : parts) if (at >= q[1] && at < q[2] && done.add(q[0])) { b.append("il2cpp_in_" + q[0] + "; "); }
				}
			}
			if (x instanceof ClangBreak k) { b.append('\n').append(" ".repeat(Math.max(0, k.getIndent()))); continue; }
			String text = x.getText().strip().replace('$', '_');
			if (convert.contains(i)) text = "to_" + text;
			if (x instanceof ClangVariableToken && x.getVarnode() != null) {  // storage wider than the variable it belongs to, or without any
				int size = x.getVarnode().getSize();
				if (text.startsWith("_") && size <= 8 && names.contains(text.substring(1))) text = "(*(undefined" + size + " *)&" + text.substring(1) + ")";
				else if (text.startsWith("unique0x")) extra.put(text, size);
				else if (size > 1 && size == small.getOrDefault(text, 0)) text = "(*(undefined" + size + " *)&" + text + ")";  // the bytes themselves, not their address
			}
			if (b.length() > 0) {
				char l = b.charAt(b.length() - 1), r = text.charAt(0);
				if (l != ' ' && l != '\n' && l != '(' && l != '[' && l != '.' && l != '>' && r != ')' && r != ']' && r != ',' && r != ';' && r != '.' && r != '(' && r != '[' && !text.equals("->") || "=<+-*/|&%^?:".indexOf(l) >= 0 && b.length() > 1 && b.charAt(b.length() - 2) == ' ' && l != '*' || l == '>' && b.length() > 1 && b.charAt(b.length() - 2) != '-') b.append(' ');
			}
			b.append(text);
			if (widen.contains(i)) { b.append(")(ulonglong"); }
		}
		int at = b.indexOf("{");
		for (Map.Entry<String, Integer> e : extra.entrySet()) if (at >= 0) b.insert(at + 1, "\n  " + (e.getValue() <= 8 ? "undefined" + e.getValue() + " " + e.getKey() : "undefined1 " + e.getKey() + "[" + e.getValue() + "]") + ";");
		return b.toString();
	}

	private String line(DecompInterface d, Function f, String name, String method, Map<Address, String> calls) {
		String text, error = "";
		try {
			DecompileResults r = d.decompileFunction(f, 400, monitor);
			if (calls != null && r.getHighFunction() != null) calls.putAll(sites(r.getHighFunction()));
			text = r.decompileCompleted() && r.getCCodeMarkup() != null ? print(name, r.getCCodeMarkup(), r.getHighFunction()) : "";
			if (text.isEmpty()) error = String.valueOf(r.getErrorMessage());
		} catch (Exception e) { text = ""; error = e.toString(); }
		return "{\"address\":\"" + Long.toHexString(f.getEntryPoint().getOffset()).toUpperCase() + "\",\"name\":" + json(name) + (method.isEmpty() ? "" : ",\"method\":" + method)
			+ ",\"error\":" + json(error) + ",\"c\":" + json(text) + "}";
	}

	@Override
	public void run() throws Exception {
		String[] args = getScriptArgs();
		if (Files.exists(Paths.get(args[0], "layout.tsv"))) for (String row : Files.readAllLines(Paths.get(args[0], "layout.tsv"))) if (row.startsWith("vtable\t")) vtable = Integer.parseInt(row.substring(7), 16);
		int threads = Integer.parseInt(args[2]);
		String filter = args.length > 3 ? args[3] : null;
		ConcurrentLinkedQueue<String[]> work = new ConcurrentLinkedQueue<>();
		for (String row : Files.readAllLines(Paths.get(args[0], "functions.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t");
			if (c[1].equals("1") && (filter == null || chosen(c[2], filter))) work.add(c);
		}
		List<String[]> every = new ArrayList<>(work);
		if (filter == null) for (String row : Files.readAllLines(Paths.get(args[0], "extra.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t");
			if (c[1].startsWith("sub_")) work.add(new String[] { c[0], "1", c[1] });
		}
		for (String row : Files.readAllLines(Paths.get(args[0], "interfaces.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t", -1);
			interfaces.put(c[0], Arrays.copyOfRange(c, 1, c.length));
		}
		for (String row : Files.readAllLines(Paths.get(args[0], "methods.tsv"), StandardCharsets.UTF_8)) {
			String[] c = row.split("\t");
			methods.put(c[0], String.join(",", Arrays.copyOfRange(c, 1, c.length)));
		}
		showCatches(args[0], false);
		helpers(args[0]);
		int total = work.size();
		Map<String[], Map<Address, String>> found = new ConcurrentHashMap<>();
		Map<String[], String> first = new ConcurrentHashMap<>();
		AtomicInteger done = new AtomicInteger(), failed = new AtomicInteger();
		AddressSpace space = currentProgram.getAddressFactory().getDefaultAddressSpace();
		long start = System.currentTimeMillis();
		try (PrintWriter out = new PrintWriter(new OutputStreamWriter(new BufferedOutputStream(new FileOutputStream(args[1])), StandardCharsets.UTF_8))) {
			ExecutorService pool = Executors.newFixedThreadPool(threads);
			for (int t = 0; t < threads; t++) pool.submit(() -> {
				DecompInterface d = open();
				String[] c;
				while ((c = work.poll()) != null) {
					Function f = currentProgram.getFunctionManager().getFunctionAt(space.getAddress(Long.parseUnsignedLong(c[0], 16)));
					Map<Address, String> calls = new HashMap<>();
					String text = line(d, f, c[2], "", calls);
					if (!calls.isEmpty()) { found.put(c, calls); first.put(c, text); }
					else synchronized (out) { out.println(text); }
					if (text.endsWith("\"c\":\"\"}")) failed.incrementAndGet();
					int n = done.incrementAndGet();
					if (n % 1000 == 0) println(n + " of " + total);
				}
				d.dispose();
			});
			pool.shutdown();
			pool.awaitTermination(12, TimeUnit.HOURS);
			again(found, first, threads, out);
			variants(args, threads, out, filter);
		}
		Set<String> guarded = showCatches(args[0], true);  // once more with the finally blocks shown; most of them belong to loops that need no help
		ConcurrentLinkedQueue<String[]> rest = new ConcurrentLinkedQueue<>();
		for (String[] c : every) if (guarded.contains(c[0])) rest.add(c);
		try (PrintWriter out = new PrintWriter(new OutputStreamWriter(new BufferedOutputStream(new FileOutputStream(args[1].replaceAll("\\.jsonl$", "") + ".finally.jsonl")), StandardCharsets.UTF_8))) {
			parallel(threads, d -> {
				String[] c;
				while ((c = rest.poll()) != null) decompile(d, currentProgram.getFunctionManager().getFunctionAt(space.getAddress(Long.parseUnsignedLong(c[0], 16))), c[2], "", out);
			});
		}
		println("decompiled " + total + " failed " + failed.get() + " in " + (System.currentTimeMillis() - start) / 1000 + " s");
	}
}
