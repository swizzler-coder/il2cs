"""Reads MSVC exception tables (the compressed format of __CxxFrameHandler4 and the older one)."""
import re
import struct


class Reader:
    def __init__(self, binary, rva): self.d, self.o = binary.data, binary.at(binary.base + rva)

    def u(self):
        """An unsigned number whose low bits tell its length."""
        x = self.d[self.o]
        n = 1 if not x & 1 else 2 if not x & 2 else 3 if not x & 4 else 4 if not x & 8 else 5
        if n == 5: v = struct.unpack_from('<I', self.d, self.o + 1)[0]
        else: v = int.from_bytes(self.d[self.o:self.o + n], 'little') >> n
        self.o += n
        return v

    def i(self): self.o += 4; return struct.unpack_from('<i', self.d, self.o - 4)[0]

    def b(self): self.o += 1; return self.d[self.o - 1]


def compact(binary, start, rva):
    """{'try': [(low, high, catch high, [handler address], [continuations])], 'ranges': [(address, state)], 'unwind': [(next, kind, action)]}"""
    base, r = binary.base, Reader(binary, rva)
    h = r.b()
    if h & 4: r.u()
    unwind = r.i() if h & 8 else 0
    tries = r.i() if h & 16 else 0
    if h & 2: return None  # split functions do not occur in this kind of code
    states = r.i()
    out = {'try': [], 'ranges': [], 'unwind': []}
    if unwind:
        r = Reader(binary, unwind)
        for _ in range(r.u()):
            x = r.u()
            action = r.i() if x & 3 else 0
            if x & 3 in (1, 2): r.u()
            out['unwind'].append((x >> 2, x & 3, base + action if action else 0))
    if tries:
        r = Reader(binary, tries)
        for _ in range(r.u()):
            low, high, top, at = r.u(), r.u(), r.u(), r.i()
            q, rows = Reader(binary, at), []
            for _ in range(q.u()):
                k = q.b()
                if k & 1: q.u()
                if k & 2: q.i()
                if k & 4: q.u()
                handler, to = base + q.i(), []
                for _ in range(k >> 4 & 3): to.append(base + q.i() if k & 8 else start + q.u())
                rows.append((handler, to))
            out['try'].append((low, high, top, rows))
    if states:
        r, at = Reader(binary, states), start
        for _ in range(r.u()):
            at += r.u()
            out['ranges'].append((at, r.u() - 1))
    return out


def continued(binary, handler):
    """Where the function goes on after a catch block: the block returns that address."""
    o = binary.at(handler)
    if o is None: return []
    code, out = binary.data[o:o + (binary.functions.get(handler - binary.base) or 0x80)], []
    for x in re.finditer(rb'\x48\x8D\x05(....)(?:\x48\x83\xC4.|\x48\x81\xC4....|\x41?[\x58-\x5F]|\x48\x8B\x5C\x24.)*(?:\xC3|\xEB)', code, re.S):
        to = handler + x.start() + 7 + struct.unpack('<i', x[1])[0]
        if to not in out: out.append(to)
    return out


def classic(binary, start, rva):
    """The same from __CxxFrameHandler3 tables."""
    base, d = binary.base, binary.data
    o = binary.at(base + rva)
    magic, states, unwind, tries, tryMap, ips, ipMap = struct.unpack_from('<Iiiiiii', d, o)
    if magic & 0x1FFFFFFF not in (0x19930520, 0x19930521, 0x19930522): return None
    out = {'try': [], 'ranges': [], 'unwind': []}
    for k in range(states):
        to, action = struct.unpack_from('<ii', d, binary.at(base + unwind) + 8 * k)
        out['unwind'].append((to, int(action != 0), base + action if action else 0))
    for k in range(tries):
        low, high, top, n, at = struct.unpack_from('<iiiii', d, binary.at(base + tryMap) + 20 * k)
        rows = []
        for j in range(n):
            handler = base + struct.unpack_from('<iiiii', d, binary.at(base + at) + 20 * j)[3]
            rows.append((handler, continued(binary, handler)))
        out['try'].append((low, high, top, rows))
    for k in range(ips):
        ip, state = struct.unpack_from('<ii', d, binary.at(base + ipMap) + 8 * k)
        out['ranges'].append((base + ip, state))
    return out


def tables(binary):
    """{function address: tables} for everything with C++ exception handling."""
    d, base, out = binary.data, binary.base, {}
    pe = struct.unpack_from('<I', d, 0x3C)[0]
    at, size = struct.unpack_from('<II', d, pe + 24 + 112 + 24)
    o = binary.at(base + at)
    for i in range(0, size, 12):
        start, end, info = struct.unpack_from('<III', d, o + i)
        q = binary.at(base + info)
        if q is None or d[q] >> 3 & 4 or not d[q] >> 3 & 3: continue
        rva = struct.unpack_from('<I', d, q + 4 + 2 * (d[q + 2] + 1 & ~1) + 4)[0]
        for read in (classic, compact):
            try: r = read(binary, base + start, rva)
            except (struct.error, TypeError, IndexError): r = None
            if r and all(binary.at(h) is not None for t in r['try'] for h, _ in t[3]) and len(r['try']) < 1000: out[base + start] = r; break
    return out
