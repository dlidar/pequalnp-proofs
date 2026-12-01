"""Verify the monotone witness against the original edge list on every Boolean input."""
edges = [(0, 4), (1, 4), (0, 5), (1, 5), (0, 6), (1, 6), (2, 6),
         (4, 6), (5, 6), (0, 7), (1, 7), (3, 7), (4, 7), (5, 7), (6, 7)]
gates = [('or', 0, 1), ('or', 4, 5), ('and', 8, 9), ('or', 8, 9),
         ('or', 6, 7), ('or', 6, 3), ('or', 7, 2), ('or', 10, 12),
         ('and', 13, 14), ('or', 11, 16), ('and', 15, 17)]
for mask in range(256):
    wires = [bool(mask & (1 << bit)) for bit in range(8)]
    target = any(wires[a] and wires[b] for a, b in edges)
    for operation, a, b in gates:
        assert max(a, b) < len(wires)
        wires.append(wires[a] and wires[b] if operation == 'and' else wires[a] or wires[b])
    assert wires[-1] == target, mask
print('The 11-gate AND/OR witness agrees on all 256 inputs.')
