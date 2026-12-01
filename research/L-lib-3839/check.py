"""Check affine coordinates over the integers for all Boolean targets."""
relation = {1, 2, 3, 10, 12, 14, 17, 18, 19, 20, 22, 41, 43, 44, 45, 46,
            49, 51, 53, 60, 61, 62}
basis = (1, 2, 3, 10, 12, 17, 41)
assert set(basis) <= relation and 0 not in relation
for mask in range(64):
    a, b, c, d, e, f = [(mask >> i) & 1 for i in range(6)]
    coefficients = (1-b-c-e-f, 1-a-d+f, -1+a+b+c, -c+d-f, c, e, f)
    assert sum(coefficients) == 1
    for i in range(6):
        assert sum(w * (m >> i & 1) for w, m in zip(coefficients, basis)) == (mask >> i & 1)
print('All 64 points satisfy all seven integer coordinate equations.')
