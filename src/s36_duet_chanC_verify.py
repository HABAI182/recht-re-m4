"""Independent local execution of Channel C's zero-float exact verifier for Theorem A1, A2, B'."""
from fractions import Fraction as Q
from math import isqrt
from multiprocessing import Pool

y = Q(9, 64)
c = Q(1152, 3025)
nu = lambda k: (22 * k - 84) // 9
START = {51: 400, 52: 280, 53: 228, 54: 200, 55: 182, 56: 170, 57: 160, 58: 153, 59: 148, 60: 144}
start = lambda k: START.get(k) or nu(k) + 1
NTAIL = dict(zip(range(51, 78), [
    1285, 671, 480, 387, 333, 297, 272, 254, 240, 229, 220, 213, 207, 202,
    198, 195, 192, 189, 187, 186, 184, 183, 182, 181, 181, 180, 180
]))
N = lambda k: NTAIL.get(k) or start(k)


def tail(k, n):
    M, K = n - 2, k - 1
    G = 1 - Q(57, 500 * k)
    e = y * (1 + y) / (1 + y * y)
    t = Q(0)
    for r in range(1, K + 1):
        e *= G
        t += e * (r - Q(2 * r ** 3, 3 * M * M) - Q(4 * r ** 4, 3 * M ** 3) - c * (r - 1) * (1 + Q(r + 3, M - 1)))
    return t - 2 * sum((K - r) * y ** r for r in range(K))


def normB(k, n, g):
    M = n - 2
    d2 = Q(1, M * M) if M % 2 else 0
    return (1 - g / k) ** k * (1 + y) / (1 + y * y) * (1 + c * d2) ** k * (1 + y * (1 + c) ** 2 * d2 / (1 - y))


def pair(k, n):
    M, K = n - 2, k - 1
    g = Q(283, 2500) if M % 2 else Q(14, 125)
    h = Q(isqrt(int(10 ** 12 * (1 - g / k) * n / (M * (1 + y * y)))), 10 ** 6)
    assert h < 1 and normB(k, n, g) < 1
    p, m = M - M // 2, M // 2
    st = {(0, 1): (p, p), (1, -1): (m, m)}
    iid = (p, m)
    F = Q(-2 * K)
    fall = 1
    for r in range(1, K + 1):
        fall *= M - r + 1
        A = sum(a for a, _ in st.values())
        B = sum(b for _, b in st.values())
        z = h ** (2 * r) * y * (1 + y) / 64 ** (2 * r - 2)
        F += z * ((n - 1 - r) * Q(A, fall) - (n - 1) * Q(sum(iid), n ** r))
        if r < K:
            F -= 2 * (K - r) * h ** r * y * Q(B, 64 ** (r - 1) * fall)
        new = {}
        for (u, s), (a, b) in st.items():
            for t, left in ((1, p - r + u), (-1, m - u)):
                if left > 0:
                    v = (u + (t < 0), t)
                    w = 9 + 64 * s * t
                    q = new.get(v, (0, 0))
                    new[v] = (q[0] + a * w * w * left, q[1] + b * w * left)
        st = new
        iid = (p * (5329 * iid[0] + 3025 * iid[1]), m * (3025 * iid[0] + 5329 * iid[1]))
    return F > 0


def desa(n, k):
    p = n - 1
    U, V, W = (1, 0), (0, 0), (1, 0)
    for _ in range(k):
        X = (U[0] * V[0] + 2 * U[1] * V[1], U[0] * V[1] + U[1] * V[0])
        W = (4 * p * p * W[0] - 8 * p * X[0], 4 * p * p * W[1] - 8 * p * X[1])
        T = (p * U[0] - V[0], p * U[1] - V[1])
        U = (2 * T[1], T[0])
        V = (2 * n * V[0] + U[0], 2 * n * V[1] + U[1])
    pos = lambda a, b: (a > 0 or b > 0) and (a >= 0 or 2 * b * b > a * a) and (b >= 0 or a * a > 2 * b * b)
    return pos(W[0] - (2 * p) ** (2 * k), W[1]) and not pos(*U) and pos(*V)


J100 = [
    300, 301, 302, 305, 308, 312, 316, 322, 328, 335, 344, 352, 362, 373, 384, 397, 410, 424, 438, 454, 471,
    488, 506, 525, 545, 566, 587, 610, 633, 657, 682, 707, 734, 761, 790, 819, 849, 879, 911, 943, 977, 1011, 1046,
    1082, 1118, 1156, 1194, 1233, 1273
]


def chain(k):
    L, K, J, z = k - 2, k - 1, Q(J100[k - 2], 100), Q(1)
    w = Q(1, 2 ** 20)
    y_ = [z] * (L + 1)
    P = J
    for i in range(1, L + 1):
        P *= Q(1024 * i * i, 9)
    H = (4 * L + 1) * Q(25, 16) ** 4 * sum(Q(1, 4096 * i ** 4) for i in range(1, L + 1))
    for _ in range(k):
        x = [Q(0)] * (L + 1)
        for i in range(1, L + 1):
            q = Q(1, 64 * i * i) * (y_[i - 1] + Q(9, 16) * y_[i])
            x[i - 1] += q
            x[i] += Q(9, 16) * q
        x[L] += w * y_[L] + 2 * P * z
        z = w * z + w * w * y_[L] / (2 * P)
        y_ = x
    return max(y_ + [z]) < 1 and J >= 3 + Q(2, 3) * (K - 1) * H and max(8 * P * P * 2 ** 40 + 2, 8 * L * (4 * L + 1), k * k) <= 2 ** (31 * k)


if __name__ == "__main__":
    assert all(
        tail(k, N(k)) > 0 and max(normB(k, N(k), Q(57, 500)), normB(k, N(k) + 1, Q(57, 500))) < 1
        for k in range(51, 95)
    ), "tail failed"
    print("TAIL_OK: k=51..94")
    P = [(k, n) for k in range(51, 95) for n in range(start(k), N(k))]
    with Pool(8) as p:
        res_pairs = all(p.starmap(pair, P, 16))
    print(f"PAIRS_OK: {len(P)} {res_pairs}")
    res_b51 = all(desa(n, (n + 8) // 2) for n in range(7, 58))
    res_b96 = all(desa(n, max(61, (9 * n + 105) // 22)) for n in range(125, 221))
    print(f"DESA_OK: 51_rows={res_b51} 96_rows={res_b96}")
    res_chain = all(chain(k) for k in range(2, 51))
    print(f"CHAIN_OK: k=2..50={res_chain}")
    assert res_pairs and res_b51 and res_b96 and res_chain
    print("ALL_EXACT_CHECKS_PASS")
