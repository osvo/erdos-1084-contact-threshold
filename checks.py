"""Reproduce small ovoid counts and the strictly rounded exponential constant.

Only Python's standard library is needed. No floating-point test is used.
The ovoid examples test the formulas at selected primes. The Witt and rate
checks use exhaustive enumeration and integer arithmetic respectively.
"""

from collections import Counter
from itertools import product
from math import comb, isqrt


def verify_ovoid(q):
    assert q > 2 and all(q % j for j in range(2, isqrt(q) + 1))
    residues = {i * i % q for i in range(q)}
    t = next(i for i in range(1, q) if i not in residues)
    grid = [(x, y, (x*x - t*y*y) % q) for x, y in product(range(q), repeat=2)]
    counts = Counter()
    for a, l, m, b in product(range(q), repeat=4):
        weight = int(a != 0)
        weight += sum((a*z + l*x + m*y + b) % q != 0 for x, y, z in grid)
        counts[weight] += 1
    size = q**4
    d = (q-1)*(q*q + 1)
    expect = Counter({0: 1, q*q - q: size - 1 - d, q*q: d})
    assert counts == expect, (counts, expect)
    missing = size * counts[q*q] // 2
    assert (q+1)*missing == comb(size, 2)
    print(f"q={q:2d}  d={d:4d}  n={size:5d}  noncontacts={missing:9d}  weights={dict(sorted(counts.items()))}")


def verify_projection(m, s, modulus):
    # The binary polynomial defining GF(2^m) has bit mask modulus.
    q, h = 2**m, 2**s
    b = q//h

    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x >= q:
                x ^= modulus
            y >>= 1
        return z

    factors = [[multiply(x,y) for y in range(q)] for x in range(q)]
    assert all(len(set(row)) == q for row in factors[1:])
    squares = [row[i] for i, row in enumerate(factors)]
    # z^2 + z + t has no root. Its quadratic norm is x^2 + xy + t*y^2.
    image = {squares[x] ^ x for x in range(q)}
    t = next(i for i in range(q) if i not in image)
    grid = [(x,y,squares[x] ^ factors[x][y] ^ factors[t][squares[y]])
            for x in range(q) for y in range(q)]
    assert sum(z == 0 for x,y,z in grid) == 1
    histogram = Counter()
    for a, l, u in product(range(q), repeat=3):
        row = [0]*h
        for x,y,z in grid:
            # Projection onto the s least significant coordinates.
            row[(factors[a][z] ^ factors[l][x] ^ factors[u][y]) % h] += 1
        for agreements in row:
            histogram[q*q - agreements + b*(a != 0)] += 1
    size = q**3*h
    missing_degree = (q-1)*q*q + h - 1
    short_sq = q*(q-b)
    long_sq = short_sq + q
    expect = Counter({0: 1, short_sq: size-1-missing_degree})
    expect[long_sq] += (q-1)*q*q
    expect[q*q] += h-1
    assert histogram == expect
    d = q*q*(h-1) + q-1
    assert h*missing_degree <= size-1
    print(f"q={q:2d}  h={h:2d}  d={d:4d}  n={size:6d}  missing degree={missing_degree:5d}")


def verify_witt():
    # Coefficients of a binary polynomial are stored in the bits of an integer.
    from itertools import combinations

    generator = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    blocks = set()
    for mask in range(1 << 12):
        w = 0
        for i in range(12):
            if (mask >> i) & 1:
                w ^= generator << i
        if w.bit_count() == 7:
            blocks.add(w)
    assert len(blocks) == 253 and all(w < 1 << 23 for w in blocks)
    assert {(x & y).bit_count() for x, y in combinations(blocks, 2)} == {1, 3}

    # Encode a vector as the orthogonal projection to the sum-zero
    # hyperplane, plus h times sqrt(3/23) on the perpendicular unit vector.
    lines = [(1 << j, 2, -3) for j in range(23)] + [(w, 1, 1) for w in sorted(blocks)]

    def dot23(x, y):
        s, c, h = x
        t, u, k = y
        return c*u*(23*(s & t).bit_count() - s.bit_count()*t.bit_count()) + 3*h*k

    assert all(dot23(x, x) == 5*23 for x in lines)
    assert all(abs(dot23(x, y)) == 23 for x, y in combinations(lines, 2))
    alphabet = [(s, -c, -h) for s, c, h in lines] + lines[23:]
    assert len(alphabet) == 23**2
    dots = Counter(dot23(x, y) for x, y in combinations(alphabet, 2))
    assert max(dots) == 23 and 2*dots[23] == comb(529, 2)
    print(f"Witt blocks={len(blocks)}  letters={len(alphabet)}  inner products times 23={dict(sorted(dots.items()))}")


def verify_rate():
    # At p = 23, delta = 1/3, the alphabet has contact fraction 1/2.
    # B = log2(792/529) - log2(529)/22.
    assert 792**11924 > 2**2039 * 529**12466
    assert 2039*10000000 > 74347*23*11924
    print("Strict rate bound B/23 > 0.0074347 passed.")


if __name__ == "__main__":
    for q in (3, 5, 7, 11, 13):
        verify_ovoid(q)
    for m, mod in [(1,3),(2,7),(3,11),(4,19)]:
        for s in range(1, m+1):
            verify_projection(m,s,mod)
    verify_witt()
    verify_rate()
