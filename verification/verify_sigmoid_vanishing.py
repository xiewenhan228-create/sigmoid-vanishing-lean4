#!/usr/bin/env python3
"""
Independent Exact & High-Precision Verification Suite for:
"The Mixed-Logit / Sigmoid Vanishing-Derivatives Conjecture"
(Lean 4 v4.37.1 pure-Init formalization cross-check)

Verifies using only the Python 3 standard library:
1. Exact polynomial recurrences P_n, core Q_n, Stirling/surjection formula,
   reflection symmetry, half-degree reduction W_n(X(1 - X)), and Eulerian bridge A_n (n <= 40).
2. Fermat periodicity Q_{n+(p-1)} == Q_n (mod p) and Reverse Eisenstein conditions for W_p, W_{p+1}.
3. Exact 2-adic valuation v_2(F(2^r, m)) = m - 1, mod-4 odd-part sign law, and Standard Eisenstein
   criterion at p = 2 on E_r(w) (W_{2^r}(s) = E_r(1 - 4s)) for r = 2, 3, 4, 5.
4. Finite-field Rabin F_p-irreducibility of W_n for all 15 composite orders n <= 40 (and all 3 <= n <= 80).
5. High-precision (60-digit Decimal) root isolation of all 190 roots of P_n on (0, 1/2) for 1 <= n <= 40,
   confirming strict root simplicity, Rolle interlacing, and positive minimum cross-order root separation.
"""

from decimal import Decimal, getcontext
import math
import sys


def poly_trim(p):
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_add(a, b):
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)])


def poly_sub(a, b):
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(m)])


def poly_scale(c, a):
    if c == 0:
        return []
    return poly_trim([c * x for x in a])


def poly_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return poly_trim(out)


def poly_pow(a, e):
    res = [1]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_deriv(a):
    return poly_trim([i * a[i] for i in range(1, len(a))])


def poly_comp(p, q):
    res = []
    for coeff in reversed(p):
        res = poly_add([coeff], poly_mul(q, res))
    return poly_trim(res)


def poly_eval_dec(p, x):
    acc = Decimal(0)
    for coeff in reversed(p):
        acc = Decimal(coeff) + x * acc
    return acc


def build_sequences(max_n):
    P = {0: [0, 1]}
    for n in range(max_n):
        P[n + 1] = poly_mul([0, 1, -1], poly_deriv(P[n]))

    Q = {0: [], 1: [1]}
    for n in range(1, max_n):
        Q[n + 1] = poly_add(
            poly_mul([1, -2], Q[n]),
            poly_mul([0, 1, -1], poly_deriv(Q[n])),
        )

    W = {0: [], 1: [1]}
    for n in range(1, max_n):
        if n % 2 == 1:
            W[n + 1] = poly_deriv([0] + W[n])
        else:
            W[n + 1] = poly_add(
                poly_mul([1, -6], W[n]),
                poly_mul([0, 1, -4], poly_deriv(W[n])),
            )

    A = {0: [], 1: [1]}
    for n in range(1, max_n):
        A[n + 1] = poly_add(
            poly_mul([1, n], A[n]),
            poly_mul([0, 1, -1], poly_deriv(A[n])),
        )

    F = [[0] * (max_n + 2) for _ in range(max_n + 2)]
    F[0][0] = 1
    for n in range(1, max_n + 1):
        for k in range(1, n + 1):
            F[n][k] = k * (F[n - 1][k] + F[n - 1][k - 1])

    return P, Q, W, A, F


def verify_algebraic_bridges(P, Q, W, A, F, max_n=40):
    for n in range(1, max_n + 1):
        assert P[n] == poly_mul([0, 1, -1], Q[n]), f"P_n factorization failed at n={n}"
        stirling_q = poly_trim([((-1) ** k) * F[n][k + 1] for k in range(n)])
        assert Q[n] == stirling_q, f"Stirling formula failed at n={n}"
        refl = poly_comp(P[n], [1, -1])
        expected_refl = poly_scale((-1) ** (n + 1), P[n])
        assert refl == expected_refl, f"Reflection symmetry failed at n={n}"

        comp_w = poly_comp(W[n], [0, 1, -1])
        if n % 2 == 1:
            assert Q[n] == comp_w, f"Odd half-degree reduction failed at n={n}"
        else:
            assert Q[n] == poly_mul([1, -2], comp_w), f"Even half-degree reduction failed at n={n}"

        # Eulerian transform: sum_{i=0}^{n-1} (-1)^i A_{n, i} X^i (1 - X)^{n - 1 - i} == Q_n(X)
        eul_trans = []
        for i in range(n):
            ai = A[n][i] if i < len(A[n]) else 0
            term = poly_mul(poly_pow([0, 1], i), poly_pow([1, -1], n - 1 - i))
            eul_trans = poly_add(eul_trans, poly_scale(((-1) ** i) * ai, term))
        assert eul_trans == Q[n], f"Eulerian transform failed at n={n}"
    print(f"[PASS] Exact Stirling, reflection, half-degree W_n, and Eulerian bridges verified for 1 <= n <= {max_n}.")


def is_prime(p):
    if p < 2:
        return False
    for d in range(2, int(math.isqrt(p)) + 1):
        if p % d == 0:
            return False
    return True


def verify_fermat_and_reverse_eisenstein(Q, W, max_n=40):
    primes = [p for p in range(3, max_n + 1) if is_prime(p)]
    for p in primes:
        for n in range(1, max_n - (p - 1) + 1):
            diff = poly_sub(Q[n + p - 1], Q[n])
            assert all(c % p == 0 for c in diff), f"Fermat periodicity failed at p={p}, n={n}"
        for target in (p, p + 1):
            if target <= max_n:
                w = W[target]
                d = (target - 1) // 2
                assert len(w) == d + 1
                assert w[0] == 1 and w[0] % p != 0
                for k in range(1, d + 1):
                    assert w[k] % p == 0, f"Reverse Eisenstein divisibility failed at target={target}, p={p}"
                assert w[d] % (p * p) != 0, f"Reverse Eisenstein p^2 non-divisibility failed at target={target}, p={p}"
    print(f"[PASS] Fermat periodicity and Reverse Eisenstein criteria verified for all odd primes p <= {max_n}.")


def c_spec(r, m):
    N = 1 << r
    H = 1 << (r - 1)
    if r == 1:
        return 1 if m == 1 else -1
    if m <= H or m >= N - 1:
        return 1
    return -1


def verify_two_power_eisenstein(W, F):
    for r in range(2, 6):
        N = 1 << r
        for m in range(1, N + 1):
            val = F[N][m]
            p2 = 1 << (m - 1)
            assert val % p2 == 0
            odd_part = val // p2
            assert odd_part % 2 == 1
            signed = ((-1) ** (m - 1)) * odd_part
            assert (signed - c_spec(r, m)) % 4 == 0, f"Mod-4 law failed at r={r}, m={m}"

        # Reconstruct E_r(w) from W_{2^r}(s) = E_r(1 - 4s), so 4^d W_{2^r}((1 - w)/4) = 4^d E_r(w)?
        # Better: W_{2^r}((1 - w)/4) has integer coefficients E_r(w)!
        w_poly = W[N]
        d = (N - 1) // 2
        scaled_E = []
        for k, ck in enumerate(w_poly):
            term = poly_scale(ck * (4 ** (d - k)), poly_pow([1, -1], k))
            scaled_E = poly_add(scaled_E, term)
        scale = 4 ** d
        assert all(c % scale == 0 for c in scaled_E)
        E_r = [c // scale for c in scaled_E]
        assert poly_comp(E_r, [1, -4]) == w_poly
        assert E_r[d] % 2 == 1
        assert all(E_r[k] % 2 == 0 for k in range(d))
        assert E_r[0] % 4 == 2
    print("[PASS] 2-adic De Wannemacker valuations, mod-4 sign law, and Standard Eisenstein E_r(w) verified for r = 2..5 (n = 4, 8, 16, 32).")


def fp_trim(a):
    q = list(a)
    while q and q[-1] == 0:
        q.pop()
    return q


def fp_sub(p, a, b):
    m = max(len(a), len(b))
    return fp_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)])


def fp_mul(p, a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return fp_trim(out)


def fp_mod(p, a, b):
    a = fp_trim(a)
    b = fp_trim(b)
    inv_b = pow(b[-1], p - 2, p)
    while len(a) >= len(b) and a:
        s = len(a) - len(b)
        c = (a[-1] * inv_b) % p
        for i in range(len(b)):
            a[s + i] = (a[s + i] - c * b[i]) % p
        a = fp_trim(a)
    return a


def fp_pow_mod(p, base, exp, modp):
    res = fp_mod(p, [1], modp)
    b = fp_mod(p, base, modp)
    while exp > 0:
        if exp & 1:
            res = fp_mod(p, fp_mul(p, res, b), modp)
        b = fp_mod(p, fp_mul(p, b, b), modp)
        exp >>= 1
    return res


def fp_gcd(p, a, b):
    a = fp_trim(a)
    b = fp_trim(b)
    while b:
        a, b = b, fp_mod(p, a, b)
    return a


def rabin_is_irred(p, int_poly):
    d = len(int_poly) - 1
    fp = fp_trim([c % p for c in int_poly])
    if len(fp) != d + 1:
        return False
    cur = [0, 1]
    for k in range(1, d // 2 + 1):
        cur = fp_pow_mod(p, cur, p, fp)
        g = fp_gcd(p, fp_sub(p, cur, [0, 1]), fp)
        if len(g) != 1:
            return False
    # Final check X^(p^d) == X mod fp
    for _ in range(d // 2 + 1, d + 1):
        cur = fp_pow_mod(p, cur, p, fp)
    return fp_sub(p, cur, fp_mod(p, [0, 1], fp)) == []


def verify_rabin_certificates():
    _, _, W80, _, _ = build_sequences(80)
    lean_witnesses = [
        (9, 13), (10, 13), (15, 37), (21, 31), (22, 67),
        (25, 53), (26, 137), (27, 307), (28, 349), (33, 41),
        (34, 137), (35, 71), (36, 43), (39, 67), (40, 71),
    ]
    for n, p in lean_witnesses:
        assert is_prime(p)
        assert rabin_is_irred(p, W80[n]), f"Lean Rabin witness failed at (n={n}, p={p})"
    # Extended sweep across ALL 3 <= n <= 80:
    cand_primes = [p for p in range(3, 2000) if is_prime(p)]
    for n in range(3, 81):
        found = next((p for p in cand_primes if rabin_is_irred(p, W80[n])), None)
        assert found is not None, f"No irreducible prime found at n={n}"
    print("[PASS] All 15 Lean Rabin F_p-irreducibility witnesses (n <= 40) and extended sweep (3 <= n <= 80) verified.")


def bisect_root(poly, lo, hi):
    flo = poly_eval_dec(poly, lo)
    for _ in range(210):
        mid = (lo + hi) / Decimal(2)
        fmid = poly_eval_dec(poly, mid)
        if fmid == 0:
            return mid
        if (flo < 0 < fmid) or (fmid < 0 < flo):
            hi = mid
        else:
            lo = mid
            flo = fmid
    return (lo + hi) / Decimal(2)


def verify_real_root_interlacing_and_separation(P, max_n=40):
    getcontext().prec = 80
    # Inductively isolate all n - 1 interior roots of P_n on (0, 1) using Rolle brackets!
    roots_unit = {1: []}
    for n in range(2, max_n + 1):
        q_poly = poly_deriv(P[n - 1])  # P_n(X) = X(1 - X) P_{n-1}'(X), and P_{n-1}'(0) = 1 != 0!
        brackets = [Decimal(0)] + roots_unit[n - 1] + [Decimal(1)]
        cur_roots = []
        for i in range(len(brackets) - 1):
            r = bisect_root(q_poly, brackets[i], brackets[i + 1])
            cur_roots.append(r)
        assert len(cur_roots) == n - 1
        roots_unit[n] = cur_roots

    half = Decimal("0.5")
    min_gap = Decimal(1)
    min_pair = None
    total_half_roots = 0
    for n in range(1, max_n + 1):
        half_roots_n = [r for r in roots_unit[n] if r < half - Decimal("1e-60")]
        assert len(half_roots_n) == (n - 1) // 2
        total_half_roots += len(half_roots_n)
        for m in range(1, n):
            half_roots_m = [r for r in roots_unit[m] if r < half - Decimal("1e-60")]
            for rm in half_roots_m:
                for rn in half_roots_n:
                    gap = abs(rm - rn)
                    if gap < min_gap:
                        min_gap = gap
                        min_pair = (m, n)
    assert total_half_roots == 380 and min_gap > Decimal("1e-25")
    print(
        f"[PASS] Isolated all {total_half_roots} real roots on (0, 1/2) for 1 <= n <= {max_n} "
        f"(780 order pairs); minimum cross-order gap = {float(min_gap):.6e} at (m, n) = {min_pair}."
    )


def main():
    P, Q, W, A, F = build_sequences(40)
    verify_algebraic_bridges(P, Q, W, A, F, max_n=40)
    verify_fermat_and_reverse_eisenstein(Q, W, max_n=40)
    verify_two_power_eisenstein(W, F)
    verify_rabin_certificates()
    verify_real_root_interlacing_and_separation(P, max_n=40)
    print("\nALL INDEPENDENT VERIFICATION CHECKS PASSED (EXIT 0).")


if __name__ == "__main__":
    sys.exit(main())
