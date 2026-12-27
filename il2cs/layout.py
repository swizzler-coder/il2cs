"""Finds where the runtime keeps things inside a class object. That differs between Unity versions, and the game's own code gives it away."""
import collections
import re
import struct

DEFAULT = {'vtable': 0x138, 'finished': 0xE4, 'flags': 0, 'depth': 0x130, 'offsets': 0x12E}


def detect(binary):
    """{'vtable': first virtual method, 'finished': cctor_finished, 'flags': byte that is tested before it or 0, 'depth': typeHierarchyDepth, 'offsets': interface_offsets_count}"""
    code = b''.join(binary.data[raw:raw + size] for _, _, _, raw, size, flags in binary.sections if flags & 0x20000000)

    def most(pattern, *groups):
        found = collections.Counter(tuple(struct.unpack('<I', m[i])[0] for i in groups) for m in re.finditer(pattern, code, re.S))
        return found.most_common(1)[0] if found else (None, 0)
    out = dict(DEFAULT)
    for key, pattern in (('vtable', rb'\x48\xC1[\xE0-\xE7]\x04\x48(?:\x05|\x81[\xC0-\xC7])(....)'), ('finished', rb'\x83[\xB8-\xBF](....)\x00\x75'),
                         ('depth', rb'\x0F\xB6[\x80-\xBF](....)\x44?\x38[\x80-\xBF](?:....)\x72'), ('offsets', rb'\x0F\xB7[\x80-\xBF](....)')):
        value, count = most(pattern, 1)
        if count >= 20: out[key] = value[0]
    value, count = most(rb'\xF6[\x80-\x87](....)\x02\x74.\x83[\xB8-\xBF](....)\x00\x75', 1, 2)
    if count >= 20 and value[1] == out['finished']: out['flags'] = value[0]
    return out
