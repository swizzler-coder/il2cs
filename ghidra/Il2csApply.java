// Loads the types, prototypes and symbols written by "il2cs native" into the current program.
//@category il2cs
import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.*;
import ghidra.program.model.data.*;
import ghidra.program.model.listing.*;
import ghidra.program.model.symbol.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;

public class Il2csApply extends GhidraScript {
	private final Map<String, DataType> types = new HashMap<>();
	private final CategoryPath path = new CategoryPath("/il2cs");
	private DataTypeManager dtm;

	/** Pointer to a function described as "return,argument,argument". */
	private DataType function(String shape) {
		DataType known = types.get("fn:" + shape);
		if (known != null) return known;
		String[] c = shape.split(",");
		FunctionDefinitionDataType f = new FunctionDefinitionDataType(path, "fn_" + shape.replace("*", "p").replace(",", "_"), dtm);
		f.setReturnType(parse(c[0]));
		ParameterDefinition[] args = new ParameterDefinition[c.length - 1];
		for (int i = 1; i < c.length; i++) args[i - 1] = new ParameterDefinitionImpl("a" + i, parse(c[i]), null);
		f.setArguments(args);
		try { f.setCallingConvention("__fastcall"); } catch (Exception e) { }
		DataType t = new PointerDataType(dtm.addDataType(f, DataTypeConflictHandler.KEEP_HANDLER), 8, dtm);
		types.put("fn:" + shape, t);
		return t;
	}

	/** One entry of a virtual method table whose method takes these arguments. */
	private DataType invoke(String shape) {
		String name = "VirtualInvoke_" + shape.replace("*", "p").replace(",", "_");
		DataType known = types.get(name);
		if (known != null) return known;
		StructureDataType s = new StructureDataType(path, name, 16, dtm);
		s.replaceAtOffset(0, function(shape), 8, "methodPtr", null);
		s.replaceAtOffset(8, parse("MethodInfo*"), 8, "method", null);
		DataType t = dtm.addDataType(s, DataTypeConflictHandler.REPLACE_HANDLER);
		types.put(name, t);
		return t;
	}

	private DataType parse(String text) {
		if (text.startsWith("fn:")) return function(text.substring(3));
		if (text.startsWith("=")) text = text.substring(1);
		int stars = 0;
		while (text.endsWith("*")) { text = text.substring(0, text.length() - 1); stars++; }
		DataType t = types.get(text);
		if (t == null) t = stars > 0 ? VoidDataType.dataType : LongLongDataType.dataType;
		for (int i = 0; i < stars; i++) t = new PointerDataType(t, 8, dtm);
		return t;
	}

	private Structure struct(String name, int size) {
		StructureDataType s = new StructureDataType(path, name, Math.max(size, 1), dtm);
		Structure r = (Structure) dtm.addDataType(s, DataTypeConflictHandler.REPLACE_HANDLER);
		types.put(name, r);
		return r;
	}

	private void field(StructureDataType s, int offset, String type, String name) {
		DataType t = parse(type);
		int size = t.getLength();
		if (size <= 0 || offset + size > s.getLength()) return;
		try { s.replaceAtOffset(offset, t, size, name, null); } catch (IllegalArgumentException e) { /* overlapping explicit layout */ }
	}

	private void commit(StructureDataType s) { ((Structure) types.get(s.getName())).replaceWith(s); }

	private List<String> lines(String folder, String file) throws Exception {
		return Files.readAllLines(Paths.get(folder, file), StandardCharsets.UTF_8);
	}

	@Override
	public void run() throws Exception {
		String folder = getScriptArgs()[0];
		dtm = currentProgram.getDataTypeManager();
		Object[][] basic = { { "void", VoidDataType.dataType }, { "bool", BooleanDataType.dataType }, { "wchar16", WideChar16DataType.dataType },
			{ "sbyte", SignedByteDataType.dataType }, { "byte", ByteDataType.dataType }, { "short", ShortDataType.dataType },
			{ "ushort", UnsignedShortDataType.dataType }, { "int", IntegerDataType.dataType }, { "uint", UnsignedIntegerDataType.dataType },
			{ "longlong", LongLongDataType.dataType }, { "ulonglong", UnsignedLongLongDataType.dataType },
			{ "float", FloatDataType.dataType }, { "double", DoubleDataType.dataType } };
		for (Object[] b : basic) types.put((String) b[0], (DataType) b[1]);
		Map<String, Integer> layout = new HashMap<>(Map.of("vtable", 0x138, "finished", 0xE4));
		if (Files.exists(Paths.get(folder, "layout.tsv"))) for (String row : lines(folder, "layout.tsv")) layout.put(row.split("\t")[0], Integer.parseInt(row.split("\t")[1], 16));
		struct("Il2CppClass", layout.get("vtable")); struct("Il2CppType", 16); struct("MethodInfo", 0x58); struct("Object", 16); struct("VirtualInvokeData", 16);
		StructureDataType v = new StructureDataType(path, "VirtualInvokeData", 16, dtm);
		field(v, 0, "void*", "methodPtr"); field(v, 8, "MethodInfo*", "method"); commit(v);
		StructureDataType o = new StructureDataType(path, "Object", 16, dtm);
		field(o, 0, "Il2CppClass*", "klass"); field(o, 8, "void*", "monitor"); commit(o);
		StructureDataType mi = new StructureDataType(path, "MethodInfo", 0x58, dtm);
		field(mi, 0, "void*", "methodPointer"); field(mi, 0x20, "Il2CppClass*", "klass"); field(mi, 0x38, "void**", "rgctx_data"); commit(mi);

		List<String> rows = lines(folder, "types.tsv");
		Set<String> value = new HashSet<>();
		for (String row : rows) {
			String[] c = row.split("\t", -1);
			switch (c[0]) {
				case "E":
					EnumDataType e = new EnumDataType(path, c[1], Math.max(1, Integer.parseInt(c[2])), dtm);
					for (int i = 3; i < c.length; i++) {
						int q = c[i].lastIndexOf('=');
						if (q > 0) try { e.add(c[1] + "_" + c[i].substring(0, q), Long.parseLong(c[i].substring(q + 1))); } catch (Exception x) { /* out of range */ }
					}
					types.put(c[1], dtm.addDataType(e, DataTypeConflictHandler.REPLACE_HANDLER));
					break;
				case "S": struct(c[1], Integer.parseInt(c[2])); if (c[3].equals("1")) value.add(c[1]); break;
				case "T": struct(c[1] + "_s", Integer.parseInt(c[2])); break;
				case "V": struct(c[1] + "_c", Integer.parseInt(c[2]) + 16 * (c[3].isEmpty() ? 0 : c.length - 3)); break;
				case "A": struct(c[1], 0x20); break;
			}
		}
		println("types declared " + types.size());
		for (String row : rows) {
			String[] c = row.split("\t", -1);
			if (c[0].equals("S") || c[0].equals("T")) {
				String name = c[0].equals("S") ? c[1] : c[1] + "_s";
				StructureDataType s = new StructureDataType(path, name, Math.max(1, Integer.parseInt(c[2])), dtm);
				if (c[0].equals("S") && !value.contains(name)) { field(s, 0, name + "_c*", "klass"); field(s, 8, "void*", "monitor"); }
				for (int i = c[0].equals("S") ? 4 : 3; i < c.length; i++) {
					String[] f = c[i].split(" ", 3);
					if (f.length == 3) field(s, Integer.parseInt(f[0]), f[1], f[2]);
				}
				commit(s);
			}
			else if (c[0].equals("V")) {
				int base = Integer.parseInt(c[2]), n = c[3].isEmpty() ? 0 : c.length - 3;
				StructureDataType s = new StructureDataType(path, c[1] + "_c", base + 16 * n, dtm);
				field(s, 0xB8, c[1] + "_s*", "static_fields"); field(s, layout.get("finished"), "int", "cctor_finished");
				for (int i = 0; i < n; i++) {
					int q = c[3 + i].indexOf('|');
					if (q < 0) field(s, base + 16 * i, "VirtualInvokeData", "vt" + c[3 + i]);
					else s.replaceAtOffset(base + 16 * i, invoke(c[3 + i].substring(q + 1)), 16, "vt" + c[3 + i].substring(0, q), null);
				}
				commit(s);
			}
			else if (c[0].equals("A")) {
				DataType item = parse(c[2]);
				int size = Math.max(1, item.getLength()), n = Math.min(65535, 0x4000000 / size);
				StructureDataType s = new StructureDataType(path, c[1], 0x20 + size * n, dtm);
				field(s, 0, "Il2CppClass*", "klass"); field(s, 8, "void*", "monitor"); field(s, 16, "void*", "bounds"); field(s, 24, "ulonglong", "max_length");
				try { s.replaceAtOffset(0x20, new ArrayDataType(item, n, size), size * n, "m_Items", null); } catch (IllegalArgumentException e) { }
				commit(s);
			}
			monitor.checkCancelled();
		}
		println("types filled");

		AddressSpace space = currentProgram.getAddressFactory().getDefaultAddressSpace();
		Listing listing = currentProgram.getListing();
		SymbolTable symbols = currentProgram.getSymbolTable();
		int bad = 0, count = 0;
		for (String row : lines(folder, "globals.tsv")) {
			String[] c = row.split("\t");
			Address a = space.getAddress(Long.parseUnsignedLong(c[0], 16));
			try {
				symbols.createLabel(a, c[1], SourceType.USER_DEFINED).setPrimary();
				listing.clearCodeUnits(a, a.add(7), false);
				listing.createData(a, parse(c[2]));
				count++;
			} catch (Exception e) { bad++; }
		}
		println("globals " + count + " failed " + bad);

		FunctionManager functions = currentProgram.getFunctionManager();
		Set<String> stops = new HashSet<>(lines(folder, "noreturn.tsv"));
		count = bad = 0;
		for (String row : lines(folder, "functions.tsv")) {
			String[] c = row.split("\t");
			Address a = space.getAddress(Long.parseUnsignedLong(c[0], 16));
			try {
				Function f = functions.getFunctionAt(a);
				if (f == null) f = functions.createFunction(c[2], a, new AddressSet(a, a), SourceType.USER_DEFINED);
				else f.setName(c[2], SourceType.USER_DEFINED);
				List<ParameterImpl> params = new ArrayList<>();
				for (int i = 4; i < c.length; i++) {
					int q = c[i].indexOf(' ');
					params.add(new ParameterImpl(c[i].substring(q + 1) + (i < c.length - 1 && c[i].endsWith(" method") ? "_" : ""), parse(c[i].substring(0, q)), currentProgram));
				}
				f.updateFunction("__fastcall", new ReturnParameterImpl(parse(c[3]), currentProgram), params,
					Function.FunctionUpdateType.DYNAMIC_STORAGE_ALL_PARAMS, true, SourceType.USER_DEFINED);
				if (stops.contains(c[0])) f.setNoReturn(true);
				count++;
			} catch (Exception e) { if (bad++ < 5) println("function " + c[2] + ": " + e); }
			monitor.checkCancelled();
		}
		println("functions " + count + " failed " + bad);
		for (String row : lines(folder, "helpers.tsv")) {
			String[] c = row.split("\t", -1);
			Address a = space.getAddress(Long.parseUnsignedLong(c[0], 16));
			Function f = functions.getFunctionAt(a);
			if (f == null) f = functions.createFunction("il2cpp_" + c[1], a, new AddressSet(a, a), SourceType.USER_DEFINED);
			else f.setName("il2cpp_" + c[1], SourceType.USER_DEFINED);
			if (c[1].startsWith("stack_probe")) { f.setCallFixup("alloca_probe"); continue; }
			if (c[2].isEmpty()) continue;
			List<ParameterImpl> params = new ArrayList<>();
			for (int i = 3; i < c.length; i++) if (!c[i].isEmpty())
				params.add(new ParameterImpl(c[i].substring(c[i].indexOf(' ') + 1), parse(c[i].substring(0, c[i].indexOf(' '))), currentProgram));
			f.updateFunction("__fastcall", new ReturnParameterImpl(parse(c[2]), currentProgram), params,
				Function.FunctionUpdateType.DYNAMIC_STORAGE_ALL_PARAMS, true, SourceType.USER_DEFINED);
		}
		for (String row : lines(folder, "extra.tsv")) {
			String[] c = row.split("\t");
			Address a = space.getAddress(Long.parseUnsignedLong(c[0], 16));
			Function f = functions.getFunctionAt(a);
			if (f == null) functions.createFunction(c[1], a, new AddressSet(a, a), SourceType.USER_DEFINED);
			else f.setName(c[1], SourceType.USER_DEFINED);
		}
		int tails = 0;
		for (String row : lines(folder, "tails.tsv")) {
			Address a = space.getAddress(Long.parseUnsignedLong(row.split("\t")[0], 16));
			ghidra.app.cmd.disassemble.DisassembleCommand one = new ghidra.app.cmd.disassemble.DisassembleCommand(a, new AddressSet(a, a), false);
			one.enableCodeAnalysis(false);
			one.applyTo(currentProgram, monitor);
			Instruction jump = currentProgram.getListing().getInstructionAt(a);
			if (jump == null || !jump.getFlowType().isJump()) continue;
			jump.setFlowOverride(FlowOverride.CALL_RETURN); tails++;
		}
		println("tail calls " + tails);
		for (String s : stops) {
			Address a = space.getAddress(Long.parseUnsignedLong(s, 16));
			Function f = functions.getFunctionAt(a);
			if (f == null) f = functions.createFunction("raise_" + s, a, new AddressSet(a, a), SourceType.USER_DEFINED);
			f.setNoReturn(true);
		}
		println("never return " + stops.size());
	}
}
