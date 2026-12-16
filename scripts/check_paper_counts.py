"""Reproduce the finite computations of Sections 5 and 7, using only integers."""
from itertools import product


def g(n):
    return [1, 1, 2, 3, 4][n] if n < 5 else 3 * g(n - 3)


def nmax(t):
    return 5 * (t + 1) + (26*t + 84) * g(t + 1) + (26*t + 20) * g(t)**2


def phi(t, p, q, refined):
    # In the refined scheme, one fewer negative witness is available.
    count = p + q
    edges = 2 * count - 2
    neg = q + int(refined)
    w = 1 if t == 1 else t + 1

    def group(width, ceiling, anchors, locations, multiplicity):
        def tau(k):
            h = p - k
            if not (1 <= h <= width and k <= anchors):
                return 0
            if refined:
                d, e = divmod(width, h)
                return min(ceiling, d**(h-e) * (d+1)**e)
            return min(ceiling, 2**(width-h))

        triple = multiplicity * tau(3)
        if refined:
            assert triple % 3 == 0
            triple //= 3
        return locations * tau(0) + multiplicity * (tau(1) + tau(2)) + triple

    total = (2*count - 1) * (t+1) if count <= 3 else 0
    if max(p, neg) <= t + 2:
        total += 3 * group(t+1, g(t+1), 1-max(0, neg-t-1), count, p)
    if max(p, neg) <= t + 3:
        total += group(t+1, g(t+1), 2-max(0, neg-t-1), count, p+2)
    if max(p, neg) <= w + 3 and (t != 1 or count <= 5):
        total += group(w, g(w), 3-max(0, neg-w), edges, 3*p)
    if max(p, neg) <= 2*t + 2:
        limit = 2 - max(0, neg-2*t)
        if max(p, q) <= t+3:
            limit = max(limit, 3-max(0, q-t))
        total += group(2*t, g(t)**2, limit, edges, 3*p)
    return total


def counts(t, refined):
    cap = 4*t + (1 if refined else 2)
    for p, q in product(range(1, cap+1), range(cap+1)):
        if p + q <= cap:
            yield p+q, phi(t, p, q, refined)


def main():
    for t, maximum in enumerate([61, 232, 580], 1):
        values = list(counts(t, False))
        assert max(v for _, v in values) == maximum <= 2**(2*t+4) - 1
        weighted = max(v << size for size, v in values)
        assert weighted <= (15*t + 16) << (4*t+2)
        if t <= 2:
            assert 2 * weighted == [51, 64][t-1] << (4*t+2)
    assert [nmax(t) for t in range(4, 7)] == [3137, 7356, 17171]
    assert [4*t+1+nmax(t).bit_length() for t in range(17, 20)] == [96, 101, 106]
    maxima = [61, 204, 464, 980, 2266, 5142, 11104, 25952, 60696,
              132192, 307800, 703566, 1495584, 3458376, 7747812, 16376256]
    bits = [5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]
    print("width   maximum   bits   fixed total")
    for t in range(1, 17):
        m = max(v for _, v in counts(t, True))
        b = m.bit_length() - 1
        assert (m, b) == (maxima[t-1], bits[t-1])
        assert 3 * (4*t + 1 + b) <= 16 * (t + 1)
        print(f"{t:5} {m:9} {b:6} {4*t+1+b:13}")


if __name__ == "__main__":
    main()
