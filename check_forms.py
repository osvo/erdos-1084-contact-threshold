"""Independent exact checks of the quadratic-form calculations at small sizes."""

from collections import Counter
from itertools import combinations


def make_field(m, modulus):
    q = 1 << m

    def product(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            a <<= 1
            if a >= q:
                a ^= modulus
            b >>= 1
        return c

    table = [[product(x, y) for y in range(q)] for x in range(q)]
    assert all(len(set(r)) == q for r in table[1:])
    sq = [r[x] for x, r in enumerate(table)]

    def trace(x):
        t, y = 0, x
        for _ in range(m):
            t ^= y
            y = sq[y]
        assert y == x and t in (0, 1)
        return t

    return table, sq, [trace(x) for x in range(q)]


def hadamard(values):
    a = list(values)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2 * h):
            for j in range(i, i + h):
                a[j], a[j+h] = a[j]+a[j+h], a[j]-a[j+h]
        h *= 2
    return a


def test(m, modulus):
    q = 1 << m
    d = 2*q
    mul, sq, tr = make_field(m, modulus)
    basis = [1 << j for j in range(m+1)]

    def polar(i, z, w):
        s, a = divmod(i, q)
        u, x = divmod(z, q)
        v, y = divmod(w, q)
        sx, sy = tr[mul[s][x]], tr[mul[s][y]]
        return (tr[mul[sq[s]][mul[x][y]]] ^ (sx & sy) ^ (u & sy) ^ (v & sx)
                ^ tr[mul[a][mul[sq[x]][y] ^ mul[x][sq[y]]]])

    def radical(i, j):
        columns = [[polar(i, z, w) ^ polar(j, z, w) for w in basis] for z in basis]
        cols = [sum(b << k for k, b in enumerate(r)) for r in columns]
        span = {0}
        for c in cols:
            span |= {x ^ c for x in span}
        return d//len(span)

    sizes = [radical(0, i) for i in range(q*q)]
    assert set(sizes) == {1, 4, d}
    indicator = [int(r == 4) for r in sizes]
    vals = hadamard(indicator)
    assert 3 * vals[0] == (2*q-1)*(q-1)
    assert max(3 * abs(v) for v in vals[1:]) <= 5*q+1
    print(f"q={q}: degree={vals[0]}, nonprincipal eigenvalues {dict(sorted(Counter(vals[1:]).items()))}")
    if m != 3:
        return

    all_bases = list(range(q*q))
    for i, j in combinations(all_bases, 2):
        assert radical(i, j) == sizes[i ^ j]

    words = []
    for i in all_bases:
        pairs = [(x,y) for x,y in combinations(basis, 2) if polar(i,x,y)]
        quad = [sum(bool(z & x) and bool(z & y) for x,y in pairs) & 1
                for z in range(d)]
        for r in range(d):
            w = sum((quad[z] ^ ((r & z).bit_count() & 1)) << z for z in range(d))
            words += [w, w ^ ((1 << d)-1)]
    assert len(set(words)) == 2*d*q*q
    columns = [sum(((w >> j) & 1) << i for i,w in enumerate(words)) for j in range(d)]
    signs = [columns[z] ^ columns[w] for z,w in combinations(range(d), 2)]
    assert all(2*v.bit_count() == len(words) for v in signs)
    assert all(2*(v^w).bit_count() == len(words) for v,w in combinations(signs, 2))

    def contact_pairs(subset):
        count = 0
        total_square = 0
        for i,j in combinations(subset,2):
            raw = d - 2 * (words[i]^words[j]).bit_count()
            assert raw % 4 == 0 and raw <= 8
            g = raw//4
            s,t = i//(2*d), j//(2*d)
            if s != t:
                R = indicator[s ^ t]
                assert 8*(g == 2) == g*g-1+R+2*g*R
            total_square += 2*g*g
            count += int(g == 2)
        N = len(subset)
        total_square += N*d
        projection = sum(sum(1-2*((v>>i)&1) for i in subset)**2 for v in signs)
        assert d*(total_square-N*N) == 2*projection
        return count

    assert contact_pairs(list(range(len(words)))) == 143360
    assert contact_pairs([i for i in range(len(words)) if (i//(2*d)) % q == 0]) == 0
    selection = [i for i,w in enumerate(words) if w.bit_count() <= 7]
    print("D=16, all 2048 points: 143360 contacts")
    print(f"Selection by sign weight: {len(selection)} points, {contact_pairs(selection)} pairs at full-set minimum")


if __name__ == "__main__":
    test(3, 0b1011)
    test(5, 0b100101)
    test(7, 0b10000011)
