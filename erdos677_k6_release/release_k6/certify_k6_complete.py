#!/usr/bin/env python3
"""
Complete, self-contained unconditional certification of Erdos Problem 677 for k = 6.

Theorem proved:
  1. For all integers n >= 0, P(n, 6) / M(n, 6) = G(n, 6) in {12, 24, 60, 120},
     depending only on (n mod 4, n mod 5). Consequently, M(m, 6) = M(n, 6) with
     0 <= n < m implies b*(V-1)*(V-9)*(V-25) = a*(U-1)*(U-9)*(U-25) where
     U = (2n+7)^2, V = (2m+7)^2, and (a, b) in {(2,1), (5,1), (5,2), (10,1)}.
  2. Each of the four cubic curves is birational over Q to a globally minimal
     elliptic curve E_r with trivial torsion, exact 2-Selmer dimension 3,
     Sha(E_r/Q)[2] = 0, and exact certified Mordell-Weil basis of rank 3.
     Global 2-descent is certified unconditionally via the exact S-class-group
     2-rank squeeze dim H(S) = 1 + t - |S| + dim Cl(O_{K,S})[2] <= d_upper == d_seen,
     simultaneously proving completeness of H(S) and injectivity of the local
     fingerprint map with zero reliance on Voronoi principality or unit fundamentality.
  3. Height-difference bounds h(x(P)) - h_hat(P) <= B_elem are proved from first
     principles using exact real-root isolation (archimedean) and Res(F, G) = Delta^2
     with finite p-adic exhaustion + v_p(Delta)=1 parity exclusion (finite places),
     requiring no external citation to Kodaira/CPS tables. Canonical heights,
     index bounds (I <= 3 via 2*R < 16*lambda^3), and strict spectral lower bounds
     are certified via exact rational doubling and 60-digit interval Sylvester minors.
  4. Combining Sinnou David (1995) Theorem 2.1 (k = 5, D = 3, with all hypotheses
     and asymptotic monotonicity certified directly in 580-digit outward interval
     arithmetic) with 580-digit interval Carlson R_F enclosures, exact rational
     unimodularity-verified dual-basis 4x4 LLL reduction, filter-free exhaustive
     enumeration of [-N, N]^3, and exact integer bisection on |U| <= 5000 yields
     the complete set of ALL integer points (U, V) in Z^2 on all four cubic curves.
  5. Corollary: Among all 0 <= n < m, M(m, 6) = M(n, 6) holds if and only if
     (n, m) in {(3, 4), (5, 6), (13, 15)}, all of which overlap (m - n < 6).
     Hence Erdos Problem 677 holds unconditionally for k = 6.
"""

import hashlib
import json
import math
import time
import warnings
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from math import gcd, isqrt
import numpy as np
import mpmath as mp
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import GF

warnings.filterwarnings("ignore")

U_SYM, V_SYM = sp.symbols("U V")
TRANSCENDENTAL_COUNTS = {"log": 0, "exp": 0}


# ==============================================================================
# 0. Outward Interval Arithmetic & Certified Decimal Transcendental Backend
# ==============================================================================

def iv_rat(num, den=1):
    return mp.iv.mpf(int(num)) / int(den)

def _mpf_exact_floor(mpf_tuple):
    sign, man, exp, _ = mpf_tuple
    if man == 0:
        return 0
    val = -man if sign else man
    return (val << exp) if exp >= 0 else (val >> (-exp))

def _mpf_to_dec_outward(mpf_tuple, rounding_mode, target_prec):
    """
    Convert an exact dyadic mpf tuple (-1)^sign * man * 2^exp into a Decimal at
    `target_prec` digits with guaranteed directed rounding (ROUND_FLOOR or ROUND_CEILING).
    """
    sign, man, exp, _ = mpf_tuple
    if man == 0:
        return Decimal(0)
    signed_man = -man if sign else man
    if exp >= 0:
        exact_int = signed_man << exp
        with localcontext() as ctx:
            ctx.prec = target_prec
            ctx.rounding = rounding_mode
            return ctx.create_decimal(exact_int)
    shift = -exp
    num_d = Decimal(signed_man)
    den_d = Decimal(1 << shift)
    with localcontext() as ctx:
        ctx.prec = target_prec
        ctx.rounding = rounding_mode
        return num_d / den_d

def iv_pi():
    """Certified rational enclosure 333/106 < pi < 355/113 (independent of mpmath.iv.pi)."""
    return mp.iv.mpf([iv_rat(333, 106).a, iv_rat(355, 113).b])

def iv_log(x):
    """
    Certified outward enclosure of ln(x) using Python's Decimal.ln() at (dps + 40) digits:
    exact outward dyadic-to-Decimal conversion + 2-ulp outward padding + exact Fraction
    conversion back to mpmath.iv. Avoids heuristic scalar guard-bit assumptions in mpmath.iv.log.
    """
    assert mp.isfinite(x.a) and mp.isfinite(x.b) and x.a > 0
    TRANSCENDENTAL_COUNTS["log"] += 1
    work_prec = mp.iv.dps + 40
    lo_d = _mpf_to_dec_outward(x._mpi_[0], ROUND_FLOOR, work_prec)
    hi_d = _mpf_to_dec_outward(x._mpi_[1], ROUND_CEILING, work_prec)
    assert lo_d > 0
    with localcontext() as ctx:
        ctx.prec = work_prec
        y_lo = lo_d.ln()
        y_hi = hi_d.ln()
        pad_zero = Decimal(1).scaleb(-work_prec)
        y_lo = ctx.next_minus(ctx.next_minus(y_lo)) if y_lo != 0 else -pad_zero
        y_hi = ctx.next_plus(ctx.next_plus(y_hi)) if y_hi != 0 else pad_zero
    f_lo, f_hi = Fraction(y_lo), Fraction(y_hi)
    iv_lo = iv_rat(f_lo.numerator, f_lo.denominator)
    iv_hi = iv_rat(f_hi.numerator, f_hi.denominator)
    return mp.iv.mpf([iv_lo.a, iv_hi.b])

def iv_exp(x):
    """
    Certified outward enclosure of exp(x) using Python's Decimal.exp() at (dps + 40) digits:
    exact outward dyadic-to-Decimal conversion + 2-ulp outward padding + exact Fraction
    conversion back to mpmath.iv. Avoids heuristic scalar guard-bit assumptions in mpmath.iv.exp.
    """
    assert mp.isfinite(x.a) and mp.isfinite(x.b)
    TRANSCENDENTAL_COUNTS["exp"] += 1
    work_prec = mp.iv.dps + 40
    lo_d = _mpf_to_dec_outward(x._mpi_[0], ROUND_FLOOR, work_prec)
    hi_d = _mpf_to_dec_outward(x._mpi_[1], ROUND_CEILING, work_prec)
    with localcontext() as ctx:
        ctx.prec = work_prec
        y_lo = ctx.next_minus(ctx.next_minus(lo_d.exp()))
        y_hi = ctx.next_plus(ctx.next_plus(hi_d.exp()))
    assert y_lo > 0
    f_lo, f_hi = Fraction(y_lo), Fraction(y_hi)
    iv_lo = iv_rat(f_lo.numerator, f_lo.denominator)
    iv_hi = iv_rat(f_hi.numerator, f_hi.denominator)
    return mp.iv.mpf([iv_lo.a, iv_hi.b])

def outward_up(x, dec=6):
    """Directed outward decimal upper bound verified >= x.b both as exact Decimal and IEEE float."""
    scale = 10 ** dec
    xs = x * iv_rat(scale)
    k = _mpf_exact_floor(xs._mpi_[1])
    while not (x <= iv_rat(k, scale)):
        k += 1
    val = float(f"{Decimal(k).scaleb(-dec):.{dec}f}")
    while not (x <= mp.iv.mpf(val)):
        k += 1
        val = float(f"{Decimal(k).scaleb(-dec):.{dec}f}")
    assert x <= iv_rat(k, scale) and x <= mp.iv.mpf(val)
    return val

def outward_down(x, dec=6):
    """Directed outward decimal lower bound verified <= x.a both as exact Decimal and IEEE float."""
    scale = 10 ** dec
    xs = x * iv_rat(scale)
    k = _mpf_exact_floor(xs._mpi_[0])
    while not (iv_rat(k, scale) <= x):
        k -= 1
    val = float(f"{Decimal(k).scaleb(-dec):.{dec}f}")
    while not (mp.iv.mpf(val) <= x):
        k -= 1
        val = float(f"{Decimal(k).scaleb(-dec):.{dec}f}")
    assert iv_rat(k, scale) <= x and mp.iv.mpf(val) <= x
    return val

def outward_sci_down(x, dec=4):
    """Directed outward scientific-notation lower bound string verified <= x.a exactly."""
    assert mp.isfinite(x.a) and x.a > 0
    d_lo = _mpf_to_dec_outward(x._mpi_[0], ROUND_FLOOR, max(mp.iv.dps + 20, 40))
    exp10 = d_lo.adjusted()
    with localcontext() as ctx:
        ctx.prec = dec + 1
        ctx.rounding = ROUND_FLOOR
        mant = d_lo.scaleb(-exp10) + Decimal(0)
    s = f"{mant:.{dec}f}e{exp10:+d}"
    f_s = Fraction(Decimal(s))
    assert iv_rat(f_s.numerator, f_s.denominator) <= x
    return s

def iv_floor_upper(x):
    """Certified integer k such that x < k + 1 (hence any integer N <= x satisfies N <= k)."""
    assert mp.isfinite(x.a) and mp.isfinite(x.b)
    k = _mpf_exact_floor(x._mpi_[1])
    assert x < iv_rat(k + 1), f"iv_floor_upper verification failed: {x} vs {k + 1}"
    return k

def iv_nint_exact(x):
    """Certified nearest integer k with strict interval enclosure |x - k| < 1/2."""
    assert mp.isfinite(x.a) and mp.isfinite(x.b)
    shifted = x + iv_rat(1, 2)
    lo = _mpf_exact_floor(shifted._mpi_[0])
    hi = _mpf_exact_floor(shifted._mpi_[1])
    assert lo == hi, f"Interval straddles half-integer: lo={lo}, hi={hi}"
    assert iv_rat(lo) - iv_rat(1, 2) < x and x < iv_rat(lo) + iv_rat(1, 2)
    return lo

def bracket_real_root(coeffs_desc, lo_int, hi_int, D):
    """
    Certify a root of monic/integer polynomial (descending coeffs) in [lo, hi]/D
    by exact integer bisection, verifying opposite signs at endpoints.
    """
    def eval_scaled(t):
        y = 0
        for i, c in enumerate(coeffs_desc):
            y = y * t + c * (D ** i)
        return y

    lo, hi = lo_int * D, hi_int * D
    v_lo, v_hi = eval_scaled(lo), eval_scaled(hi)
    assert v_lo < 0 and v_hi > 0, "Bracket endpoints must satisfy f(lo) < 0 < f(hi)"
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if eval_scaled(mid) >= 0:
            hi = mid
        else:
            lo = mid
    assert eval_scaled(lo) < 0 and eval_scaled(hi) >= 0
    return mp.iv.mpf([lo, hi]) / D

def carlson_rf_iv(A, B, C, steps=775):
    """
    Certified outward interval enclosure of Carlson's R_F(A, B + iC, B - iC)
    for A >= 0, B in R, C > 0 via exact duplication + integral comparison [1/sqrt(H), 1/sqrt(L)].
    """
    for _ in range(steps):
        M = mp.iv.sqrt(B * B + C * C)
        lam = 2 * mp.iv.sqrt(A) * mp.iv.sqrt((M + B) / 2) + M
        A = (A + lam) / 4
        B = (B + lam) / 4
        C = C / 4
    L = min(A.a, B.a)
    H = max(A.b, (B + abs(C)).b)
    assert L > 0, f"Carlson R_F enclosure failed: L={L}"
    lo_iv = 1 / mp.iv.sqrt(mp.iv.mpf(H))
    hi_iv = 1 / mp.iv.sqrt(mp.iv.mpf(L))
    return mp.iv.mpf([lo_iv.a, hi_iv.b])


# ==============================================================================
# 1. Exact Elliptic Curve Arithmetic
# ==============================================================================

def ec_add(P, Q, a2, a4):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    return (x3, lam * (x1 - x3) - y1)

def ec_neg(P):
    return None if P is None else (P[0], -P[1])

def ec_mul(k, P, a2, a4):
    if k < 0:
        P, k = ec_neg(P), -k
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add(R, Q, a2, a4)
        Q = ec_add(Q, Q, a2, a4)
        k >>= 1
    return R

def ec_add_mod(P, Q, a2, a4, l):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % l == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4) * pow(2 * y1, -1, l)) % l
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, l)) % l
    x3 = (lam * lam - a2 - x1 - x2) % l
    return (x3, (lam * (x1 - x3) - y1) % l)

def ec_mul_mod(k, P, a2, a4, l):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % l)
        k = -k
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add_mod(R, Q, a2, a4, l)
        Q = ec_add_mod(Q, Q, a2, a4, l)
        k >>= 1
    return R

def count_Fp(a2, a4, a6, l):
    cnt = 1
    for x in range(l):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % l
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (l - 1) // 2, l) == 1:
            cnt += 2
    return cnt

def reduce_pt_mod(P, l):
    if P is None: return None
    x, y = P
    if x.denominator % l == 0 or y.denominator % l == 0:
        return None
    return ((x.numerator * pow(x.denominator, -1, l)) % l,
            (y.numerator * pow(y.denominator, -1, l)) % l)


# ==============================================================================
# 2. GF(2) Linear Algebra
# ==============================================================================

def gf2_rref(rows, ncols):
    basis, pivots = [], []
    for r in rows:
        v = list(r)
        for b, p in zip(basis, pivots):
            if v[p]:
                v = [v[k] ^ b[k] for k in range(ncols)]
        p = next((k for k in range(ncols) if v[k]), None)
        if p is not None:
            for i in range(len(basis)):
                if basis[i][p]:
                    basis[i] = [basis[i][k] ^ v[k] for k in range(ncols)]
            basis.append(v)
            pivots.append(p)
    pairs = sorted(zip(pivots, basis))
    return [b for _, b in pairs], [p for p, _ in pairs]

def gf2_nullspace(mat, ncols):
    rref, pivs = gf2_rref(mat, ncols)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    ns = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row, p in zip(rref, pivs):
            if row[fc]:
                vec[p] = 1
        ns.append(vec)
    return ns

def gf2_in_span(vec, basis, pivots):
    v = list(vec)
    for b, p in zip(basis, pivots):
        if v[p]:
            v = [v[k] ^ b[k] for k in range(len(v))]
    return all(x == 0 for x in v)


# ==============================================================================
# 3. Cubic Number Field Arithmetic, Maximal Order & Exact Prime Factorization
# ==============================================================================

def poly_mul_pow(a, b, f):
    a2, a4, a6 = f
    c = [Fraction(0)] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    c[3] -= a2 * c[4]; c[2] -= a4 * c[4]; c[1] -= a6 * c[4]
    c[2] -= a2 * c[3]; c[1] -= a4 * c[3]; c[0] -= a6 * c[3]
    return c[:3]

def trace_pow(a, f):
    a2, a4, a6 = f
    return 3 * a[0] + (-a2) * a[1] + (a2 * a2 - 2 * a4) * a[2]

def is_integral_pow(a, f):
    m0 = a
    m1 = poly_mul_pow(a, [Fraction(0), Fraction(1), Fraction(0)], f)
    m2 = poly_mul_pow(a, [Fraction(0), Fraction(0), Fraction(1)], f)
    M = sp.Matrix([[sp.Rational(m0[r].numerator, m0[r].denominator),
                    sp.Rational(m1[r].numerator, m1[r].denominator),
                    sp.Rational(m2[r].numerator, m2[r].denominator)] for r in range(3)])
    x = sp.Symbol("x")
    cp = sp.Poly(M.charpoly(x).as_expr(), x)
    return all(c.is_integer for c in cp.all_coeffs())

def hnf_frac_basis(vecs):
    D = 1
    for v in vecs:
        for x in v:
            D = D * x.denominator // gcd(D, x.denominator)
    rows = [[int(x * D) for x in v] for v in vecs]
    H = hermite_normal_form(sp.Matrix(rows).transpose())
    cols = []
    for j in range(H.shape[1]):
        col = [Fraction(int(H[i, j]), D) for i in range(3)]
        if any(x != 0 for x in col):
            cols.append(col)
    assert len(cols) == 3
    return cols

def order_disc_pow(basis, f):
    M = sp.Matrix(3, 3, lambda i, j: sp.Rational(trace_pow(poly_mul_pow(basis[i], basis[j], f), f)))
    return int(M.det())

def compute_maximal_order(a2, a4, a6):
    f = (a2, a4, a6)
    basis = [[Fraction(1 if i == j else 0) for i in range(3)] for j in range(3)]
    d0 = order_disc_pow(basis, f)
    for p, e in sorted(sp.factorint(abs(d0)).items()):
        if e < 2:
            continue
        while True:
            found = False
            for c0 in range(p):
                for c1 in range(p):
                    for c2 in range(p):
                        if c0 == 0 and c1 == 0 and c2 == 0:
                            continue
                        first = c0 if c0 else (c1 if c1 else c2)
                        if first != 1:
                            continue
                        v = [(c0 * basis[0][k] + c1 * basis[1][k] + c2 * basis[2][k]) / p for k in range(3)]
                        if is_integral_pow(v, f):
                            cand = hnf_frac_basis(basis + [v])
                            ok = True
                            while True:
                                prods = [poly_mul_pow(cand[i], cand[j], f) for i in range(3) for j in range(i, 3)]
                                nc = hnf_frac_basis(cand + prods)
                                if not all(is_integral_pow(w, f) for w in nc):
                                    ok = False
                                    break
                                if order_disc_pow(nc, f) == order_disc_pow(cand, f):
                                    cand = nc
                                    break
                                cand = nc
                            if ok:
                                basis = cand
                                found = True
                                break
                    if found: break
                if found: break
            if not found:
                break
    return basis, d0, order_disc_pow(basis, f)


class CubicField:
    def __init__(self, a2, a4, a6, ok_basis):
        self.f = (a2, a4, a6)
        self.a2, self.a4, self.a6 = a2, a4, a6
        self.ok_basis = ok_basis
        self.B = sp.Matrix([[sp.Rational(ok_basis[j][i].numerator, ok_basis[j][i].denominator)
                             for j in range(3)] for i in range(3)])
        self.Binv = self.B.inv()
        self.mult_tbl = [[[0] * 3 for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                prod = poly_mul_pow(ok_basis[i], ok_basis[j], self.f)
                coords = self.pow_to_ok(prod)
                assert all(c.denominator == 1 for c in coords)
                self.mult_tbl[i][j] = [int(c) for c in coords]
        self.one_ok = [int(c) for c in self.pow_to_ok([Fraction(1), Fraction(0), Fraction(0)])]
        self.theta_ok = [int(c) for c in self.pow_to_ok([Fraction(0), Fraction(1), Fraction(0)])]
        assert self.one_ok == [1, 0, 0]
        self.dK = int(sp.Matrix(3, 3, lambda i, j: self.trace_ok(self.mul_ok(
            [1 if k == i else 0 for k in range(3)],
            [1 if k == j else 0 for k in range(3)]))).det())
        # Certified signature (1,1): negative field discriminant => 1 real, 1 complex conjugate pair
        assert self.dK < 0
        # Certified Minkowski bound M_K = (3!/3^3)*(4/pi)^1 * sqrt(|d_K|) = (8/(9*pi))*sqrt(|d_K|)
        mp.iv.dps = 60
        self.MK_iv = (iv_rat(8, 9) / iv_pi()) * mp.iv.sqrt(iv_rat(abs(self.dK)))
        self.MK_upper = outward_up(self.MK_iv, 6)

        # Heuristic floating embeddings used ONLY for LLL/Voronoi candidate search (never for proofs!)
        mp.mp.dps = 60
        roots = mp.polyroots([1, a2, a4, a6])
        rr = [r for r in roots if abs(mp.im(r)) < mp.mpf("1e-35")]
        cr = [r for r in roots if mp.im(r) > mp.mpf("1e-35")]
        assert len(rr) == 1 and len(cr) == 1
        self.r_real = mp.re(rr[0])
        self.r_cplx = cr[0]
        self.emb_real_mp = [sum((mp.mpf(b[k].numerator) / b[k].denominator) * (self.r_real ** k) for k in range(3)) for b in ok_basis]
        self.emb_cplx_mp = [sum((mp.mpf(b[k].numerator) / b[k].denominator) * (self.r_cplx ** k) for k in range(3)) for b in ok_basis]
        self.emb_real = [float(x) for x in self.emb_real_mp]
        self.emb_cplx = [complex(x) for x in self.emb_cplx_mp]

    def pow_to_ok(self, a):
        v = self.Binv * sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in a])
        return [Fraction(int(v[i].p), int(v[i].q)) for i in range(3)]

    def mul_ok(self, a, b):
        out = [0, 0, 0]
        for i in range(3):
            ai = a[i]
            if ai == 0: continue
            row = self.mult_tbl[i]
            for j in range(3):
                bj = b[j]
                if bj == 0: continue
                t = row[j]; p = ai * bj
                out[0] += p * t[0]; out[1] += p * t[1]; out[2] += p * t[2]
        return out

    def mul_ok_frac(self, a, b):
        out = [Fraction(0), Fraction(0), Fraction(0)]
        for i in range(3):
            if a[i] == 0: continue
            for j in range(3):
                if b[j] == 0: continue
                p = a[i] * b[j]; t = self.mult_tbl[i][j]
                out[0] += p * t[0]; out[1] += p * t[1]; out[2] += p * t[2]
        return out

    def mult_mat(self, a):
        M = [[0] * 3 for _ in range(3)]
        for j in range(3):
            for i in range(3):
                if a[i]:
                    t = self.mult_tbl[i][j]
                    M[0][j] += a[i] * t[0]; M[1][j] += a[i] * t[1]; M[2][j] += a[i] * t[2]
        return M

    def trace_ok(self, a):
        M = self.mult_mat(a)
        return M[0][0] + M[1][1] + M[2][2]

    def norm_ok(self, a):
        M = self.mult_mat(a)
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
              - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
              + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

    def inv_elem_frac(self, a):
        M = sp.Matrix([[sp.Rational(0)] * 3 for _ in range(3)])
        for j in range(3):
            for i in range(3):
                if a[i] != 0:
                    ar = sp.Rational(a[i].numerator, a[i].denominator)
                    t = self.mult_tbl[i][j]
                    for r in range(3):
                        M[r, j] += ar * t[r]
        sol = M.LUsolve(sp.Matrix(self.one_ok))
        return [Fraction(int(sol[i].p), int(sol[i].q)) for i in range(3)]

    def real_emb_frac(self, a):
        return sum(float(a[i]) * self.emb_real[i] for i in range(3))

    def cplx_emb_frac(self, a):
        return sum(float(a[i]) * self.emb_cplx[i] for i in range(3))

    def real_emb_mp_elem(self, a):
        return sum((mp.mpf(a[i].numerator) / a[i].denominator if isinstance(a[i], Fraction) else mp.mpf(a[i])) * self.emb_real_mp[i] for i in range(3))

    def cplx_emb_mp_elem(self, a):
        return sum((mp.mpf(a[i].numerator) / a[i].denominator if isinstance(a[i], Fraction) else mp.mpf(a[i])) * self.emb_cplx_mp[i] for i in range(3))

    def real_emb_iv_elem(self, a, r_real_iv):
        """Outward interval evaluation of the real embedding of an O_K integer element."""
        tot = mp.iv.mpf(0)
        for i in range(3):
            if a[i] == 0:
                continue
            b = self.ok_basis[i]
            bi = iv_rat(b[0].numerator, b[0].denominator) \
               + iv_rat(b[1].numerator, b[1].denominator) * r_real_iv \
               + iv_rat(b[2].numerator, b[2].denominator) * (r_real_iv ** 2)
            tot += iv_rat(a[i]) * bi
        return tot

    def _lll_3d(self, basis_rows):
        B = basis_rows.astype(float).copy()
        U = np.eye(3, dtype=np.int64)
        def gs(M):
            Bs = np.zeros_like(M); mu = np.eye(3); n2 = np.zeros(3)
            for i in range(3):
                v = M[i].copy()
                for j in range(i):
                    if n2[j] > 1e-30:
                        mu[i, j] = np.dot(M[i], Bs[j]) / n2[j]
                        v -= mu[i, j] * Bs[j]
                Bs[i] = v; n2[i] = np.dot(v, v)
            return Bs, mu, n2
        k = 1
        while k < 3:
            Bs, mu, n2 = gs(B)
            for j in range(k - 1, -1, -1):
                if abs(mu[k, j]) > 0.5:
                    q = int(round(mu[k, j]))
                    B[k] -= q * B[j]; U[k] -= q * U[j]
                    Bs, mu, n2 = gs(B)
            if n2[k] >= (0.99 - mu[k, k - 1] ** 2) * n2[k - 1]:
                k += 1
            else:
                B[[k, k - 1]] = B[[k - 1, k]]; U[[k, k - 1]] = U[[k - 1, k]]
                k = max(k - 1, 1)
        return U

    def _enumerate_ellipsoid(self, B, R2):
        _, R = np.linalg.qr(B.T)
        pts = []
        r22 = abs(R[2, 2])
        if r22 < 1e-15: return []
        lim2 = int(math.sqrt(R2) / r22) + 1
        for c2 in range(-lim2, lim2 + 1):
            t2 = R[2, 2] * c2
            rem1 = R2 - t2 * t2
            if rem1 < -1e-9: continue
            rem1 = max(rem1, 0.0)
            s1 = R[1, 2] * c2; r11 = R[1, 1]
            rad1 = math.sqrt(rem1) / abs(r11); ctr1 = -s1 / r11
            for c1 in range(int(np.floor(ctr1 - rad1)) - 1, int(np.ceil(ctr1 + rad1)) + 2):
                t1 = r11 * c1 + s1
                rem0 = rem1 - t1 * t1
                if rem0 < -1e-9: continue
                rem0 = max(rem0, 0.0)
                s0 = R[0, 1] * c1 + R[0, 2] * c2; r00 = R[0, 0]
                rad0 = math.sqrt(rem0) / abs(r00); ctr0 = -s0 / r00
                for c0 in range(int(np.floor(ctr0 - rad0)) - 1, int(np.ceil(ctr0 + rad0)) + 2):
                    t0 = r00 * c0 + s0
                    if t0 * t0 + t1 * t1 + t2 * t2 <= R2 + 1e-7:
                        if c0 != 0 or c1 != 0 or c2 != 0:
                            pts.append((c0, c1, c2))
        return pts

    def _voronoi_next_minimum(self, basis_L):
        embs = [[self.real_emb_frac(b), self.cplx_emb_frac(b).real, self.cplx_emb_frac(b).imag] for b in basis_L]
        M_emb = np.array(embs, dtype=float)
        covol = abs(np.linalg.det(M_emb))
        X_max = max(2.0, (4.0 * covol / math.pi) * 1.5)
        W_emb = M_emb.copy(); W_emb[:, 0] /= X_max
        U = self._lll_3d(W_emb)
        cands = self._enumerate_ellipsoid(U @ W_emb, 2.05)
        best_r1 = 1e300; best_elem = None
        for c0, c1, c2 in cands:
            k0 = c0 * int(U[0, 0]) + c1 * int(U[1, 0]) + c2 * int(U[2, 0])
            k1 = c0 * int(U[0, 1]) + c1 * int(U[1, 1]) + c2 * int(U[2, 1])
            k2 = c0 * int(U[0, 2]) + c1 * int(U[1, 2]) + c2 * int(U[2, 2])
            r1 = k0 * embs[0][0] + k1 * embs[1][0] + k2 * embs[2][0]
            if r1 < 0: k0, k1, k2, r1 = -k0, -k1, -k2, -r1
            if r1 <= 1.0 + 1e-9 or r1 >= best_r1: continue
            z2r = k0 * embs[0][1] + k1 * embs[1][1] + k2 * embs[2][1]
            z2i = k0 * embs[0][2] + k1 * embs[1][2] + k2 * embs[2][2]
            if z2r * z2r + z2i * z2i < 1.0 - 1e-9:
                el = [k0 * basis_L[0][m] + k1 * basis_L[1][m] + k2 * basis_L[2][m] for m in range(3)]
                r1_mp = self.real_emb_mp_elem(el); z2_mp = self.cplx_emb_mp_elem(el)
                if r1_mp > 1 and abs(z2_mp) < 1 and float(r1_mp) < best_r1:
                    best_r1 = float(r1_mp); best_elem = el
        assert best_elem is not None
        return best_elem

    def find_unit_heuristic(self, max_steps=400):
        """
        Heuristic Voronoi search for a non-trivial unit in O_K^x.
        Only exact algebraic unit verification (|N(eps)| == 1, eps != +-1) is certified;
        the 2-descent S-class-group squeeze does NOT rely on Voronoi completeness or fundamentality.
        """
        L = [[Fraction(1 if i == j else 0) for i in range(3)] for j in range(3)]
        exact_prod = [Fraction(1), Fraction(0), Fraction(0)]
        for step in range(1, max_steps + 1):
            tg = self._voronoi_next_minimum(L)
            exact_prod = self.mul_ok_frac(exact_prod, tg)
            inv_tg = self.inv_elem_frac(tg)
            L_new = [self.mul_ok_frac(inv_tg, b) for b in L]
            if all(c.denominator == 1 for c in exact_prod):
                ep = [int(c) for c in exact_prod]
                if abs(self.norm_ok(ep)) == 1 and ep != self.one_ok and ep != [-c for c in self.one_ok]:
                    if self.norm_ok(ep) == -1:
                        ep = [-x for x in ep]
                    assert self.norm_ok(ep) == 1
                    return ep, step
            embs = np.array([[self.real_emb_frac(b), self.cplx_emb_frac(b).real, self.cplx_emb_frac(b).imag] for b in L_new], dtype=float)
            U = self._lll_3d(embs)
            L = [[int(U[i, 0]) * L_new[0][m] + int(U[i, 1]) * L_new[1][m] + int(U[i, 2]) * L_new[2][m] for m in range(3)] for i in range(3)]
        raise RuntimeError("Heuristic unit search exceeded max_steps")

    def factor_prime(self, p):
        x = sp.Symbol("x")
        found_alpha = None
        for c1 in range(0, min(p, 5)):
            for c2 in range(0, min(p, 5)):
                if c1 == 0 and c2 == 0: continue
                a = [0, c1, c2]
                a2_el = self.mul_ok(a, a)
                M = [[self.one_ok[i], a[i], a2_el[i]] for i in range(3)]
                det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                     - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                     + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
                if det % p != 0:
                    found_alpha = a; break
            if found_alpha: break
        if found_alpha is not None:
            M = sp.Matrix(self.mult_mat(found_alpha))
            cp = sp.Poly(M.charpoly(x).as_expr(), x)
            _, factors = sp.factor_list(cp.as_expr(), modulus=p)
            primes = []
            for g_expr, e in factors:
                g_poly = sp.Poly(g_expr, x)
                f_deg = g_poly.degree()
                coeffs = [int(c) % p for c in reversed(g_poly.all_coeffs())]
                g_val = [0, 0, 0]; pow_a = list(self.one_ok)
                for c in coeffs:
                    if c: g_val = [g_val[k] + c * pow_a[k] for k in range(3)]
                    pow_a = self.mul_ok(pow_a, found_alpha)
                primes.append(self._make_prime_ideal(p, [[p, 0, 0], [0, p, 0], [0, 0, p], g_val], e, f_deg))
        else:
            assert p == 2
            primes = []
            for v1 in [0, 1]:
                for v2 in [0, 1]:
                    vals = [1, v1, v2]; ok = True
                    for i in range(3):
                        for j in range(3):
                            t = self.mult_tbl[i][j]
                            if (vals[i] * vals[j]) % 2 != (t[0] * vals[0] + t[1] * vals[1] + t[2] * vals[2]) % 2:
                                ok = False; break
                        if not ok: break
                    if ok:
                        primes.append(self._make_prime_ideal(p, [[2, 0, 0], [0, 2, 0], [0, 0, 2], [-v1, 1, 0], [-v2, 0, 1]], 1, 1))
            assert len(primes) == 3

        # Self-certify exact prime ideal factorization: sum e_i f_i == 3 and prod P_i^{e_i} == p*O_K
        assert sum(P["e"] * P["f"] for P in primes) == 3
        H_prod = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        for P in primes:
            H_prod = self.ideal_mul_H(H_prod, self.ideal_pow_H(P["H"], P["e"]))
        assert H_prod == [[p, 0, 0], [0, p, 0], [0, 0, p]], f"Prime factorization check failed at p={p}"
        return primes

    def _make_prime_ideal(self, p, gens, e, f_deg):
        all_g = [self.mul_ok(g, [1 if k == j else 0 for k in range(3)]) for g in gens for j in range(3)]
        H = hermite_normal_form(sp.Matrix(all_g).transpose())
        H_mat = [[int(H[i, j]) for j in range(3)] for i in range(3)]
        assert H_mat[0][0] * H_mat[1][1] * H_mat[2][2] == p ** f_deg
        rows = []
        for j in range(3):
            Mc = self.mult_mat([H_mat[i][j] for i in range(3)])
            for r in range(3):
                rows.append([Mc[r][c] % p for c in range(3)])
        DM = DomainMatrix([[GF(p)(val) for val in r] for r in rows], (len(rows), 3), GF(p))
        ns = DM.nullspace()
        # dim_{F_p}(P^{-1}/O_K) == f_deg; any nonzero gamma mod p has v_P(gamma/p) = -1, v_Q(gamma/p) >= 0
        assert ns.shape[0] == f_deg
        gamma = [int(ns[0, k].element) for k in range(3)]
        assert any(val % p != 0 for val in gamma)
        return {"p": p, "e": e, "f": f_deg, "norm": p ** f_deg, "H": H_mat, "gamma": gamma}

    def val_at_prime(self, alpha, P):
        p, gamma = P["p"], P["gamma"]
        cur, v = list(alpha), 0
        while True:
            nxt = self.mul_ok(gamma, cur)
            if all(x % p == 0 for x in nxt):
                cur = [x // p for x in nxt]; v += 1
            else:
                return v

    def ideal_mul_H(self, H1, H2):
        gens = [self.mul_ok([H1[i][j1] for i in range(3)], [H2[i][j2] for i in range(3)])
                for j1 in range(3) for j2 in range(3)]
        H = hermite_normal_form(sp.Matrix(gens).transpose())
        return [[int(H[i, j]) for j in range(3)] for i in range(3)]

    def ideal_pow_H(self, H, e):
        res = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        base = H
        while e > 0:
            if e & 1: res = self.ideal_mul_H(res, base)
            base = self.ideal_mul_H(base, base)
            e >>= 1
        return res


# ==============================================================================
# 4. Local Kummer Maps for Exact 2-Descent
# ==============================================================================

class OddLocalPrime:
    def __init__(self, K, P):
        self.K, self.P, self.p = K, P, P["p"]
        self.exp = (self.p ** P["f"] - 1) // 2

    def pow_mod_p(self, a, e):
        p = self.p
        res = list(self.K.one_ok); base = [x % p for x in a]
        while e > 0:
            if e & 1: res = [x % p for x in self.K.mul_ok(res, base)]
            base = [x % p for x in self.K.mul_ok(base, base)]
            e >>= 1
        return res

    def map_int_elem(self, alpha):
        p, gamma = self.p, self.P["gamma"]
        cur, v = list(alpha), 0
        while True:
            nxt = self.K.mul_ok(gamma, cur)
            if all(x % p == 0 for x in nxt):
                cur = [x // p for x in nxt]; v += 1
            else:
                break
        pw = self.pow_mod_p(cur, self.exp)
        diff = [(pw[i] - self.K.one_ok[i]) % p for i in range(3)]
        if diff == [0, 0, 0] or self.K.val_at_prime(diff, self.P) >= 1:
            return [v & 1, 0]
        s = [(pw[i] + self.K.one_ok[i]) % p for i in range(3)]
        assert s == [0, 0, 0] or self.K.val_at_prime(s, self.P) >= 1
        return [v & 1, 1]

    def map_frac_elem(self, num, den=1):
        v1 = self.map_int_elem(num)
        if den == 1: return v1
        v2 = self.map_int_elem([den * c for c in self.K.one_ok])
        return [v1[0] ^ v2[0], v1[1] ^ v2[1]]


class LocalTwoTotallyRamified:
    def __init__(self, K, P):
        assert P["p"] == 2 and P["e"] == 3 and P["f"] == 1
        assert K.val_at_prime([2 * c for c in K.one_ok], P) == 3
        self.K, self.P = K, P
        self.pi = next([c0, c1, c2] for c0 in range(-2, 3) for c1 in range(-2, 3) for c2 in range(-2, 3)
                       if [c0, c1, c2] != [0, 0, 0] and K.val_at_prime([c0, c1, c2], P) == 1)
        self.pi_pows = [list(K.one_ok)]
        for _ in range(1, 7):
            self.pi_pows.append([c % 8 for c in K.mul_ok(self.pi_pows[-1], self.pi)])
        def to_bits(x):
            cur = [c % 8 for c in x]; bits = 0
            for k in range(7):
                if cur != [0, 0, 0] and K.val_at_prime(cur, P) == k:
                    bits |= (1 << k)
                    cur = [(cur[i] - self.pi_pows[k][i]) % 8 for i in range(3)]
            return bits
        self.to_bits = to_bits
        U_elems = []
        for idx in range(64):
            el = list(self.pi_pows[0])
            for k in range(1, 7):
                if (idx >> (k - 1)) & 1:
                    el = [(el[i] + self.pi_pows[k][i]) % 8 for i in range(3)]
            U_elems.append(el)
        mulU = [[to_bits([c % 8 for c in K.mul_ok(U_elems[i], U_elems[j])]) >> 1 for j in range(64)] for i in range(64)]
        sq_set = set(mulU[i][i] for i in range(64))
        assert len(sq_set) == 4
        cosets, coset_list = {}, []
        for i in range(64):
            if i not in cosets:
                cid = len(coset_list); coset_list.append(i)
                for s in sq_set: cosets[mulU[i][s]] = cid
        assert len(coset_list) == 16
        cmul = [[cosets[mulU[coset_list[a]][coset_list[b]]] for b in range(16)] for a in range(16)]
        gens, span = [], {0: [0, 0, 0, 0]}
        for a in range(1, 16):
            if a not in span:
                gidx = len(gens); gens.append(a)
                new_span = {}
                for kel, vec in span.items():
                    new_span[kel] = vec
                    nv = list(vec); nv[gidx] = 1
                    new_span[cmul[kel][a]] = nv
                span = new_span
        assert len(gens) == 4 and len(span) == 16
        self.unit_to_f2 = [span[cosets[i]] for i in range(64)]

    def map_int_elem(self, alpha):
        gamma = self.P["gamma"]; cur, v = list(alpha), 0
        while True:
            nxt = self.K.mul_ok(gamma, cur)
            if all(x % 2 == 0 for x in nxt):
                cur = [x // 2 for x in nxt]; v += 1
            else:
                break
        b = self.to_bits(cur); assert b & 1 == 1
        return [v & 1] + self.unit_to_f2[b >> 1]

    def map_frac_elem(self, num, den=1):
        v1 = self.map_int_elem(num)
        if den == 1: return v1
        v2 = self.map_int_elem([den * c for c in self.K.one_ok])
        return [v1[k] ^ v2[k] for k in range(5)]


class LocalTwoSplit:
    def __init__(self, K):
        a2, a4, a6 = K.a2, K.a4, K.a6
        cands = [0, 1]
        for k in range(2, 26):
            mod = 1 << k
            cands = [r + (b << (k - 1)) for r in cands for b in [0, 1]
                     if ((r + (b << (k - 1))) ** 3 + a2 * (r + (b << (k - 1))) ** 2 + a4 * (r + (b << (k - 1))) + a6) % mod == 0]
        uniq = sorted(set(r % (1 << 21) for r in cands))
        self.roots = []
        lift_mod = 1 << 40
        for r in uniq:
            cur = r
            for _ in range(5):
                fv = cur ** 3 + a2 * cur ** 2 + a4 * cur + a6
                dfv = 3 * cur ** 2 + 2 * a2 * cur + a4
                assert dfv != 0
                v_df = (dfv & -dfv).bit_length() - 1
                assert fv % (1 << v_df) == 0
                cur = (cur - (fv >> v_df) * pow(dfv >> v_df, -1, lift_mod)) % lift_mod
            # Certify Hensel's lemma hypothesis: v_2(f(cur)) > 2*v_2(f'(cur)) and exact mod 2^34
            fv_final = cur ** 3 + a2 * cur ** 2 + a4 * cur + a6
            dfv_final = 3 * cur ** 2 + 2 * a2 * cur + a4
            v_df_final = (dfv_final & -dfv_final).bit_length() - 1
            v_f_final = 40 if fv_final == 0 else (fv_final & -fv_final).bit_length() - 1
            assert v_f_final >= 38 and v_f_final > 2 * v_df_final and (v_f_final - v_df_final) >= 34
            self.roots.append(cur)
        assert len(self.roots) == 3
        for i in range(3):
            for j in range(i + 1, 3):
                diff = (self.roots[i] - self.roots[j]) % (1 << 30)
                assert diff != 0
        self.mod = 1 << 30
        self.ok_embs = []
        for r in self.roots:
            em = []
            for b in K.ok_basis:
                D = 120
                assert all((b[k] * D).denominator == 1 for k in range(3))
                v = int(b[0] * D) + int(b[1] * D) * r + int(b[2] * D) * (r * r)
                assert v % 8 == 0
                em.append(((v // 8) * pow(15, -1, self.mod)) % self.mod)
            self.ok_embs.append(em)

    def q2_class(self, x):
        x %= self.mod; assert x != 0
        v = (x & -x).bit_length() - 1; assert v <= 24
        u = (x >> v) & 7
        return [v & 1, (u >> 1) & 1, 1 if (u == 3 or u == 5) else 0]

    def map_int_elem(self, alpha):
        out = []
        for em in self.ok_embs:
            out.extend(self.q2_class((alpha[0] * em[0] + alpha[1] * em[1] + alpha[2] * em[2]) % self.mod))
        return out

    def map_frac_elem(self, num, den=1):
        v1 = self.map_int_elem(num)
        if den == 1: return v1
        v2 = self.map_int_elem([den * c for c in self.K.one_ok])
        return [v1[k] ^ v2[k] for k in range(9)]


# ==============================================================================
# 5. Exact Rational LLL and Certified Dual-Basis Lattice Distance Bound
# ==============================================================================

def exact_lll(basis_rows):
    m = len(basis_rows); n = len(basis_rows[0])
    B = [list(row) for row in basis_rows]
    def gs():
        Bstar = [[Fraction(x) for x in row] for row in B]
        mu = [[Fraction(0)] * m for _ in range(m)]
        norm2 = [Fraction(0)] * m
        for i in range(m):
            for j in range(i):
                mu[i][j] = sum(Fraction(B[i][k]) * Bstar[j][k] for k in range(n)) / norm2[j]
                for k in range(n):
                    Bstar[i][k] -= mu[i][j] * Bstar[j][k]
            norm2[i] = sum(x * x for x in Bstar[i])
        return Bstar, mu, norm2
    Bstar, mu, norm2 = gs()
    k = 1; delta = Fraction(99, 100)
    while k < m:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                num, den = mu[k][j].numerator, mu[k][j].denominator
                q = (num + den // 2) // den if num >= 0 else -((-num + den // 2) // den)
                if q != 0:
                    B[k] = [B[k][c] - q * B[j][c] for c in range(n)]
                    Bstar, mu, norm2 = gs()
        if norm2[k] >= (delta - mu[k][k - 1] ** 2) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bstar, mu, norm2 = gs()
            k = max(k - 1, 1)
    return B

def certified_dual_dist2_lb(orig_rows, red_rows, target_vec):
    """
    1. Verify exact lattice equivalence: T = M_red * M_orig^{-1} is integral with |det(T)| == 1.
    2. Compute exact rational dual matrix D = (M_red^T)^{-1} and Cauchy-Schwarz lower bound
       dist(Y, Lambda)^2 >= max_j ||(D Y)_j||_{R/Z}^2 / ||d_j||_2^2.
    """
    M_orig = sp.Matrix([[sp.Integer(x) for x in row] for row in orig_rows])
    M_red = sp.Matrix([[sp.Integer(x) for x in row] for row in red_rows])
    T = M_red * M_orig.inv()
    assert all(entry.is_integer for entry in T), "Reduced basis is not in original lattice!"
    assert abs(int(T.det())) == 1, f"Reduced basis is not unimodular: det={T.det()}"

    Y = sp.Matrix([sp.Integer(x) for x in target_vec])
    dual = M_red.T.inv()
    sv = dual * Y
    cands = []
    for j in range(len(target_vec)):
        s_rat = Fraction(int(sv[j].p), int(sv[j].q))
        num, den = s_rat.numerator, s_rat.denominator
        q_near = (num + den // 2) // den if num >= 0 else -((-num + den // 2) // den)
        d_z = abs(s_rat - q_near)
        if d_z > 0:
            row_n2 = sum(Fraction(int(dual[j, k].p), int(dual[j, k].q)) ** 2 for k in range(len(target_vec)))
            cands.append((d_z * d_z) / row_n2)
    assert len(cands) > 0, "Target lies inside lattice!"
    return max(cands)


# ==============================================================================
# 6. Birational Map (U, V) <-> Minimal Weierstrass Model (x, y)
# ==============================================================================

def derive_birational_maps(a, b, a2_min, a4_min, a6_min):
    U, V = U_SYM, V_SYM
    t, s, z, Z, X = sp.symbols("t s z Z X")
    D_t = sp.expand((b * t ** 2 - a) ** 2 + 8 * (b * t ** 3 - a) * (b * t - a))
    Q_s = sp.expand(s ** 4 * D_t.subs(t, 1 + 1 / s))
    pQ = sp.Poly(Q_s, s)
    c4, c3, c2, c1, c0 = [pQ.nth(i) for i in [4, 3, 2, 1, 0]]
    d = 3 * (a - b)
    disc_z = sp.expand((c3 * z / d - c1) ** 2 - 4 * (2 * d * z + sp.Rational(c3 ** 2, 4 * d ** 2) - c2) * (z ** 2 - c0))
    cubic_Z = sp.expand(64 * d ** 2 * disc_z.subs(z, -Z / (8 * d)))
    pZ = sp.Poly(cubic_Z, Z)
    a2_Z = pZ.nth(2)
    dep = sp.expand(cubic_Z.subs(Z, X - sp.Rational(a2_Z, 3)))
    pX = sp.Poly(dep, X)
    f1 = Fraction(str(pX.nth(1))); f0 = Fraction(str(pX.nth(0)))
    k_num = 1
    for pf in set(sp.factorint(f1.denominator)) | set(sp.factorint(f0.denominator)):
        e1 = sp.factorint(f1.denominator).get(pf, 0)
        e0 = sp.factorint(f0.denominator).get(pf, 0)
        k_num *= pf ** max((e1 + 3) // 4, (e0 + 5) // 6)
    Aw = int(f1 * k_num ** 4); Bw = int(f0 * k_num ** 6)
    k_den = 1
    g = gcd(abs(Aw), abs(Bw))
    for pf in list(sp.factorint(g)):
        while Aw % (pf ** 4) == 0 and Bw % (pf ** 6) == 0:
            Aw //= pf ** 4; Bw //= pf ** 6; k_den *= pf
    scale = sp.Rational(k_num, k_den)
    r_tot = 3 * a2_min
    assert sp.expand((9 * X + r_tot) ** 3 + Aw * (9 * X + r_tot) + Bw - 729 * (X ** 3 + a2_min * X ** 2 + a4_min * X + a6_min)) == 0
    xc = U - 9; yc = V - 9; s_uv = xc / (yc - xc)
    Wq_simp = (b * yc ** 2 - a * xc ** 2 + 32 * (b * yc - a * xc)) / (yc - xc) ** 2
    z_simp = sp.together(Wq_simp - d * s_uv ** 2 - sp.Rational(c3, 2 * d) * s_uv)
    Z_simp = -8 * d * z_simp
    x_min_uv = sp.factor(sp.together(((Z_simp + sp.Rational(a2_Z, 3)) * scale ** 2 - r_tot) / 9))
    A_s = 2 * d * z_simp + sp.Rational(c3 ** 2, 4 * d ** 2) - c2
    B_s = sp.Rational(c3, d) * z_simp - c1
    v_w = 2 * A_s * s_uv + B_s
    y_min_uv = sp.together(8 * d * v_w * scale ** 3 / 27)

    # Certify exact polynomial structure x_min_uv = P_x(U, V) / (V - U)^2 with integer coeffs, deg <= 2
    num_x, den_x = sp.fraction(sp.together(x_min_uv))
    den_ratio = sp.simplify(den_x / (V - U) ** 2)
    P_x = sp.Poly(sp.expand(num_x / den_ratio), U, V)
    assert all(c.is_integer for c in P_x.coeffs())
    assert max(eu + ev for (eu, ev), _ in P_x.terms()) <= 2

    # Certify exact algebraic invariant differential identity in function field Q(U,V)/(b*F(V)-a*F(U)):
    # dx/(2y) == 8 * dU / (b * F'(V)) identically on the curve!
    curve_eq = sp.expand(b * (V - 1) * (V - 9) * (V - 25) - a * (U - 1) * (U - 9) * (U - 25))
    dV_dU = -sp.diff(curve_eq, U) / sp.diff(curve_eq, V)
    dx_dU = sp.diff(x_min_uv, U) + sp.diff(x_min_uv, V) * dV_dU
    diff_ratio = sp.together((dx_dU / (2 * y_min_uv)) * b * (3 * V ** 2 - 70 * V + 259))
    dr_num, dr_den = sp.fraction(diff_ratio)
    _, rem_diff = sp.div(sp.expand(dr_num - 8 * dr_den), curve_eq, V)
    assert rem_diff == 0, "Exact function-field differential identity dx/(2y) = 8 dU/(b F'(V)) failed!"

    # Certify exact point at infinity P_inf = (x_inf(rho), y_inf(rho))
    rho = sp.Symbol("rho")
    x_inf = sp.simplify(sp.limit(x_min_uv.subs(V, rho * U), U, sp.oo))
    y_inf = sp.simplify(sp.limit(y_min_uv.subs(V, rho * U), U, sp.oo))
    px_inf_poly = sp.Poly(sp.cancel(x_inf * (1 - rho) ** 2), rho)
    py_inf_poly = sp.Poly(sp.cancel(y_inf * (1 - rho) ** 3), rho)
    assert all(c.is_integer for c in px_inf_poly.all_coeffs())
    assert all(c.is_integer for c in py_inf_poly.all_coeffs())
    # Exact ascending coefficients for (1 - rho)^2 * x_inf and (1 - rho)^3 * y_inf
    x_inf_coeffs = [int(px_inf_poly.nth(k)) for k in range(3)]
    y_inf_coeffs = [int(py_inf_poly.nth(k)) for k in range(4)]

    # Certify ALL reverse-map exceptional branches directly:
    # (i) b*t^3 - a = 0 has no rational root (since b*t^3 - a is irreducible over Q)
    assert sp.Poly(b * t ** 3 - a, t).is_irreducible
    # (ii) s = 0 <=> U = 9 (all integer points with U = 9 are captured by |U| <= 5000)
    # (iii) A_s = 0 gives unique finite affine rational point (U0, V0), verified NON-INTEGRAL
    z0 = (c2 - sp.Rational(c3 ** 2, 4 * d ** 2)) / (2 * d)
    Bs0 = sp.Rational(c3, d) * z0 - c1
    assert Bs0 != 0
    s0 = -(z0 ** 2 - c0) / Bs0
    Wq0 = d * s0 ** 2 + sp.Rational(c3, 2 * d) * s0 + z0
    t0 = 1 + 1 / s0
    w0 = Wq0 / (s0 ** 2)
    den_t0 = b * t0 ** 3 - a
    assert den_t0 != 0
    xc0 = (4 * w0 + 4 * (b * t0 ** 2 - a)) / den_t0
    U0, V0 = sp.Rational(xc0 + 9), sp.Rational(t0 * xc0 + 9)
    assert b * (V0 - 1) * (V0 - 9) * (V0 - 25) == a * (U0 - 1) * (U0 - 9) * (U0 - 25)
    assert U0.q > 1 and V0.q > 1, f"Unexpected integral As=0 point ({U0}, {V0})!"
    exc_cert = {
        "bt3_minus_a_irreducible_over_Q": True,
        "s_eq_0_forces_U_eq_9": True,
        "As_eq_0_Bs": str(Bs0),
        "As_eq_0_unique_affine_point": [str(U0), str(V0)],
        "As_eq_0_is_non_integral": True,
    }

    c3_f, c2_f, c1_f = Fraction(int(c3)), Fraction(int(c2)), Fraction(int(c1))
    d_f = Fraction(d); a2Z_f = Fraction(int(a2_Z)); scale_f = Fraction(k_num, k_den)

    def min_to_UV(P):
        if P is None: return None
        xm, ym = P
        Zv = (9 * xm + r_tot) / (scale_f ** 2) - a2Z_f / 3
        YZv = (27 * ym) / (scale_f ** 3)
        zv = -Zv / (8 * d_f); vw = YZv / (8 * d_f)
        As = 2 * d_f * zv + c3_f ** 2 / (4 * d_f ** 2) - c2_f
        Bs = c3_f * zv / d_f - c1_f
        if As == 0: return ("As=0", xm, ym)
        sv = (vw - Bs) / (2 * As)
        if sv == 0: return ("s=0", xm, ym)
        Wqv = d_f * sv ** 2 + (c3_f / (2 * d_f)) * sv + zv
        tv = 1 + 1 / sv; wv = Wqv / (sv ** 2)
        den_t = b * tv ** 3 - a
        if den_t == 0: return ("den_t=0", xm, ym)
        xcv = (4 * wv + 4 * (b * tv ** 2 - a)) / den_t
        return (xcv + 9, tv * xcv + 9)

    return P_x, x_inf, y_inf, x_inf_coeffs, y_inf_coeffs, exc_cert, min_to_UV


# ==============================================================================
# 7. First-Principles Elementary Height-Difference Bounds & Exact Doubling Heights
# ==============================================================================

def certify_elementary_height_bounds(a2, a4, a6, Delta, w0_str):
    """
    Certify exact archimedean and finite height-difference bounds on y^2 = x^3 + a2*x^2 + a4*x + a6
    purely from first principles (no external citation to CPS Table 1):
      - Archimedean: W_inf(x) = max(|F(x,1)|, |G(x,1)|) / max(|x|, 1)^4 > w0 for ALL x in R U {oo},
        certified by exact real-root isolation (sympy.polys.polytools.intervals).
      - Finite: Res(F(x,1), G(x,1)) == Delta^2; for odd p | Delta with v_p(Delta) == 1,
        parity of v_p(f(u)) for y^2 = f(u) excludes p | gcd(F, G); for p in {2,3,5} dividing Delta,
        exhaustive check mod p^{e_p+1} proves min(v_p(F(u,1)), v_p(G(u,1))) <= e_p for all u in Z_p.
    Returns (w0_rat, B_elem_iv, B_upper_iv, M_err_iv, W_max_int, e_p_map).
    """
    x = sp.Symbol("x")
    b2, b4, b6, b8 = 4 * a2, 2 * a4, 4 * a6, 4 * a2 * a6 - a4 * a4
    F_cubic = x ** 3 + a2 * x ** 2 + a4 * x + a6
    f_dup = x ** 4 - b4 * x ** 2 - 2 * b6 * x - b8
    g_dup = 4 * F_cubic
    assert sp.expand(g_dup - (4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6)) == 0
    assert int(sp.resultant(f_dup, g_dup, x)) == Delta ** 2

    # Archimedean certification of STRICT W_inf(x) > w0 on ALL of R U {oo}:
    # (1) At x = oo, W_inf(oo) = 1 > w0; at x = +-1, W_inf(+-1) > w0 directly.
    # (2) On both charts (|x| < 1 and |x| > 1), all four threshold polynomials are squarefree,
    #     no numerator-threshold polynomial shares a root with a denominator-threshold polynomial
    #     (non-zero pairwise resultants), and every open interval between isolated roots satisfies
    #     max(|f|, |g|) > cut, hence W_inf(x) > w0 holds strictly at EVERY point of R U {oo}.
    w_rat = sp.Rational(w0_str)
    assert w_rat < 1  # value at x = infinity is 1
    for bnd in (-1, 1):
        assert max(abs(f_dup.subs(x, bnd)), abs(g_dup.subs(x, bnd))) > w_rat
    for inner in [True, False]:
        cut = w_rat * (1 if inner else x ** 4)
        f_thrs = [f_dup - cut, f_dup + cut]
        g_thrs = [g_dup - cut, g_dup + cut]
        for p_thr in f_thrs + g_thrs:
            p_poly = sp.Poly(p_thr, x)
            assert p_poly.is_sqf and sp.gcd(p_poly, p_poly.diff()).degree() == 0, "Threshold polynomial not squarefree!"
        for pf in f_thrs:
            for pg in g_thrs:
                assert sp.resultant(pf, pg, x) != 0, "Shared root between f and g threshold polynomials!"
        polys = [x * x - 1, F_cubic] + f_thrs + g_thrs
        ivlist = sp.polys.polytools.intervals(polys, eps=sp.Rational(1, 2 ** 30))
        r = [t[0] for t in ivlist]
        assert all(u[1] < v[0] for u, v in zip(r, r[1:])), "Isolating intervals not strictly disjoint!"
        samp = [r[0][0] - 1] + [(u[1] + v[0]) / 2 for u, v in zip(r, r[1:])] + [r[-1][1] + 1]
        for t_s in samp:
            in_reg = (abs(t_s) < 1) if inner else (abs(t_s) > 1)
            if in_reg:
                assert max(abs(f_dup.subs(x, t_s)), abs(g_dup.subs(x, t_s))) > cut.subs(x, t_s)

    # Finite certification
    facD = sp.factorint(abs(Delta))
    e_p_map = {}
    for p, vpD in sorted(facD.items()):
        if p >= 7:
            # v_p(Delta) == 1 with p odd => on E(Q_p), v_p(gcd(F(X,Z), G(X,Z))) == 0
            assert vpD == 1, f"Unexpected v_{p}(Delta) = {vpD} > 1 for p >= 7"
            e_p_map[p] = 0
        else:
            # Find exact max valuation e_p over ALL u in Z_p, verified exhaustively mod p^{e_p + 1}
            k_cap = vpD + 1
            mod = p ** k_cap
            max_v = 0
            for u in range(mod):
                fv = (u ** 4 - b4 * u * u - 2 * b6 * u - b8) % mod
                gv = (4 * (u ** 3 + a2 * u * u + a4 * u + a6)) % mod
                v = 0
                aa_, bb_ = fv, gv
                while v < k_cap and aa_ % p == 0 and bb_ % p == 0:
                    aa_ //= p; bb_ //= p; v += 1
                if v > max_v:
                    max_v = v
            assert max_v < k_cap, f"Exhaustion cap reached at p={p}"
            e_p_map[p] = max_v

    mp.iv.dps = 60
    w0_iv = iv_rat(int(w_rat.p), int(w_rat.q))
    B_elem_iv = -iv_log(w0_iv) / 3
    for p, ep in e_p_map.items():
        if ep > 0:
            B_elem_iv += iv_rat(ep, 3) * iv_log(iv_rat(p))
    W_max_int = max(1 + abs(b4) + 2 * abs(b6) + abs(b8), 4 + abs(b2) + 2 * abs(b4) + abs(b6))
    B_upper_iv = iv_log(iv_rat(W_max_int)) / 3
    M_err_b = max(B_elem_iv.b, B_upper_iv.b)
    M_err_iv = mp.iv.mpf([-M_err_b, M_err_b])
    return w_rat, B_elem_iv, B_upper_iv, M_err_iv, W_max_int, e_p_map

def exact_doubling_height_iv(x_frac, its, b2, b4, b6, b8, M_err_iv):
    """
    Certified canonical height interval h_hat_CPS(P) using exact integer homogeneous doubling
    for `its` iterations and certified error bound |h(2^its P) - 4^its h_hat(P)| <= M_err.
    """
    u, d = (x_frac.numerator, x_frac.denominator) if isinstance(x_frac, Fraction) else (int(x_frac), 1)
    for _ in range(its):
        u2, d2 = u * u, d * d
        u_new = u2 * u2 - b4 * u2 * d2 - 2 * b6 * u * d2 * d - b8 * d2 * d2
        d_new = 4 * u2 * u * d + b2 * u2 * d2 + 2 * b4 * u * d2 * d + b6 * d2 * d2
        g = gcd(abs(u_new), abs(d_new))
        u, d = u_new // g, d_new // g
    assert d != 0
    return (iv_log(iv_rat(max(abs(u), abs(d)))) + M_err_iv) / (4 ** its)


# ==============================================================================
# 8. Exact Integer Bisection for Small-Box Cubic Solutions |U| <= 5000
# ==============================================================================

def exact_integer_F_roots(T):
    """
    Find ALL integer roots V in Z of F(V) = (V-1)(V-9)(V-25) = T using 100% exact
    integer arithmetic (zero floating-point cube roots).
    Note: F'(V) = 3V^2 - 70V + 259 has roots in (4.6, 18.8) subset (0, 26),
    so F(V) is strictly increasing on (-oo, 0] and strictly increasing on [26, +oo).
    """
    def F_int(v):
        return (v - 1) * (v - 9) * (v - 25)

    roots = []
    # 1. Exhaustive check on the entire non-monotone interval [0, 26]
    for v in range(0, 27):
        if F_int(v) == T:
            roots.append(v)
    # 2. Strictly increasing right branch V >= 27
    if T > F_int(26):
        lo, hi = 27, 32
        while F_int(hi) < T:
            lo = hi
            hi *= 2
        while lo <= hi:
            mid = (lo + hi) // 2
            val = F_int(mid)
            if val == T:
                roots.append(mid)
                break
            elif val < T:
                lo = mid + 1
            else:
                hi = mid - 1
    # 3. Strictly increasing left branch V <= -1
    if T < F_int(0):
        hi, lo = -1, -32
        while F_int(lo) > T:
            hi = lo
            lo *= 2
        while lo <= hi:
            mid = (lo + hi) // 2
            val = F_int(mid)
            if val == T:
                roots.append(mid)
                break
            elif val < T:
                lo = mid + 1
            else:
                hi = mid - 1
    return roots


# ==============================================================================
# 9. Main Certification Pipeline
# ==============================================================================

def certify_all():
    t_start = time.time()
    TRANSCENDENTAL_COUNTS["log"] = 0
    TRANSCENDENTAL_COUNTS["exp"] = 0
    cert = {
        "problem": "Erdos Problem 677 (k = 6)",
        "certification_revision": "Minor Revision R2 (S-class-group squeeze + strict first-principles height bounds + Decimal-certified transcendental enclosures + directed outward rounding)",
        "transcendental_backend": {
            "log_exp_engine": "Python stdlib decimal.Decimal (prec = dps + 40, exact outward dyadic conversion, 2-ulp outward padding, exact Fraction back-conversion)",
            "pi_enclosure": "[333/106, 355/113]",
            "directed_outward_rounding_applied": True,
        },
        "curves": {},
    }

    # Verify monotonicity of F(V) outside [0, 26] symbolically once:
    # F'(V) = 3V^2 - 70V + 259 > 0 for V <= 0 and V >= 26
    z_sym = sp.Symbol("z")
    Fp_z = sp.Poly(sp.diff((z_sym - 1) * (z_sym - 9) * (z_sym - 25), z_sym), z_sym)
    assert Fp_z.all_coeffs() == [3, -70, 259]
    # Roots of 3z^2 - 70z + 259 lie in (0, 26): F'(0)=259>0, F'(26)=467>0, vertex=35/3 in (0, 26), F'(12)=-149<0
    assert Fp_z.eval(0) > 0 and Fp_z.eval(26) > 0 and Fp_z.eval(12) < 0

    # Verify two-tail elementary polynomial inequalities for ALL |z| >= 1000:
    # (z - 13)^3 < F(z) < (z - 11)^3
    F_poly_z = (z_sym - 1) * (z_sym - 9) * (z_sym - 25)
    for diff_poly in [sp.Poly(sp.expand(F_poly_z - (z_sym - 13) ** 3), z_sym),
                      sp.Poly(sp.expand((z_sym - 11) ** 3 - F_poly_z), z_sym)]:
        qa, qb, qc = [int(diff_poly.nth(k)) for k in (2, 1, 0)]
        assert qa > 0 and abs(qb) < 2 * qa * 1000
        assert diff_poly.eval(1000) > 0 and diff_poly.eval(-1000) > 0

    # Stage 1: Verify exact defect table G(n, 6) in {12, 24, 60, 120} (period 20)
    def M_int(n, k):
        r = 1
        for i in range(1, k + 1): r = math.lcm(r, n + i)
        return r
    def P_int(n, k):
        r = 1
        for i in range(1, k + 1): r *= (n + i)
        return r
    for n in range(0, 120):
        g = P_int(n, 6) // M_int(n, 6)
        exp_g = 12 * (2 if (n % 4 in (2, 3)) else 1) * (5 if (n % 5 == 4) else 1)
        assert g == exp_g
        assert 64 * P_int(n, 6) == ((2 * n + 7) ** 2 - 1) * ((2 * n + 7) ** 2 - 9) * ((2 * n + 7) ** 2 - 25)
    cert["defect_values"] = [12, 24, 60, 120]
    cert["ratios"] = ["2/1", "5/1", "5/2", "10/1"]
    print("[Stage 1] Verified exact mod-20 defect classification G(n,6) in {12, 24, 60, 120} and 4 ratios.")

    # (name, a, b, a2, a4, a6, basis_int, w0_str, lam_target_str, lam_spec_str, N_init_exp)
    specs = [
        ("2/1",   2, 1, -1, -65,   261,   [(5, 6),   (-1, 18),  (-7, 18)],   "0.168",  "0.45", "0.455", 102),
        ("5/1",   5, 1, -1, -408,  6912,  [(12, 60), (-18, 90), (22, 90)],   "0.102",  "0.60", "0.604", 102),
        ("5/2",   5, 2,  1, -1633, 32963, [(23, 90), (-7, 210), (-37, 210)], "0.0517", "0.60", "0.597", 103),
        ("10/1", 10, 1,  1, -1633, 97763, [(23, 270),(-37, 330),(-7, 330)],  "0.0472", "0.60", "0.596", 103),
    ]

    all_lcm_collisions = []

    for name, a, b, a2, a4, a6, basis_int, w0_str, lam_target_str, lam_spec_str, N_init_exp in specs:
        print(f"\n==================== CERTIFYING r = {name} ====================")
        basis = [(Fraction(x), Fraction(y)) for x, y in basis_int]
        for bx, by in basis:
            assert by * by == bx ** 3 + a2 * bx ** 2 + a4 * bx + a6

        b2, b4, b6, b8 = 4 * a2, 2 * a4, 4 * a6, 4 * a2 * a6 - a4 * a4
        c4 = b2 * b2 - 24 * b4; c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
        Delta = (c4 ** 3 - c6 ** 2) // 1728
        facD = sp.factorint(abs(Delta))
        bad_p = sorted(facD.keys())

        # Certify global minimality: v_p(Delta) < 12 for every prime p
        assert all(vp < 12 for vp in facD.values()), f"Non-minimal model at {name}"
        kodaira_vals = {}
        for p in bad_p:
            def vp_int(val):
                v = 0
                val = abs(val)
                while val > 0 and val % p == 0:
                    val //= p; v += 1
                return v
            kodaira_vals[str(p)] = {
                "v_Delta": facD[p],
                "v_c4": vp_int(c4),
                "v_c6": vp_int(c6),
            }

        # --- Stage 2: Exact Maximal Order, Exact S-Class-Group 2-Rank Squeeze & 2-Selmer ---
        ok_basis, disc_f, dK = compute_maximal_order(a2, a4, a6)
        K = CubicField(a2, a4, a6, ok_basis)
        assert K.dK == dK

        # Find a non-trivial unit eps (verified algebraically: N(eps) == 1, eps != +-1)
        eps, vor_steps = K.find_unit_heuristic()
        assert K.norm_ok(eps) == 1 and eps != K.one_ok and eps != [-c for c in K.one_ok]

        # Auxiliary Smyth non-q-th-power check (informational only; 2-descent does NOT depend on it)
        mp.iv.dps = 60
        r_real_iv_60 = bracket_real_root([1, a2, a4, a6], -500, 500, 10 ** 45)
        eps_emb_iv = abs(K.real_emb_iv_elem(eps, r_real_iv_60))
        if eps_emb_iv.b < 1:
            eps_emb_iv = 1 / eps_emb_iv
        R_unit_iv = iv_log(eps_emb_iv)
        q_max = iv_floor_upper(R_unit_iv / iv_rat(28, 100)) + 1
        unit_non_q_witnesses = {}
        for q_p in sp.primerange(2, q_max + 1):
            l_p = 1
            found_w = None
            for _ in range(400):
                l_p = sp.nextprime(l_p)
                if (l_p - 1) % q_p != 0 or l_p in bad_p: continue
                for P in K.factor_prime(l_p):
                    if P["e"] == 1 and P["f"] == 1:
                        loc = OddLocalPrime(K, P)
                        pw = loc.pow_mod_p(eps, (l_p - 1) // q_p)
                        diff = [(pw[i] - K.one_ok[i]) % l_p for i in range(3)]
                        if diff != [0, 0, 0] and K.val_at_prime(diff, P) == 0:
                            found_w = int(l_p); break
                if found_w is not None: break
            assert found_w is not None, f"Failed to witness eps not a {q_p}-th power!"
            unit_non_q_witnesses[str(q_p)] = found_w
        print(f"  [2a] O_K maximal (d_K={dK}, M_K <= {outward_up(K.MK_iv, 4):.4f}); exact unit verified (log|eps| <= {outward_up(R_unit_iv, 4):.4f}, non-q-th-power witnessed up to q<={q_max}).")

        # Certified factor base: ALL primes of norm <= ceil(M_K) plus all primes above S = bad_p
        bound = iv_floor_upper(K.MK_iv) + 1
        assert iv_rat(bound) > K.MK_iv
        p_set = set(sp.primerange(2, bound + 1)) | set(bad_p)
        primes = [P for p in sorted(p_set) for P in K.factor_prime(p) if P["norm"] <= bound or p in bad_p]
        p_to_idxs = {}
        for idx, P in enumerate(primes): p_to_idxs.setdefault(P["p"], []).append(idx)
        fb_rat_p = sorted(p_to_idxs.keys())

        rels, rel_elems = [], []
        def try_el(alpha):
            if alpha == [0, 0, 0]: return
            g = gcd(gcd(abs(alpha[0]), abs(alpha[1])), abs(alpha[2]))
            if g > 1: alpha = [x // g for x in alpha]
            nrm = abs(K.norm_ok(alpha))
            if nrm <= 1: return
            rem = nrm; used = []
            for p in fb_rat_p:
                if rem % p == 0:
                    while rem % p == 0: rem //= p
                    used.append(p)
                    if rem == 1: break
            if rem != 1: return
            vec = [0] * len(primes); nc = 1
            for p in used:
                for idx in p_to_idxs[p]:
                    v = K.val_at_prime(alpha, primes[idx])
                    if v > 0: vec[idx] = v; nc *= primes[idx]["norm"] ** v
            if nc == nrm:
                rels.append(vec); rel_elems.append(alpha)

        for p in fb_rat_p:
            all_ps = K.factor_prime(p)
            if len(p_to_idxs[p]) == len(all_ps):
                vec = [0] * len(primes)
                for idx in p_to_idxs[p]: vec[idx] = primes[idx]["e"]
                rels.append(vec); rel_elems.append([p * c for c in K.one_ok])

        embs_ok = np.array([[K.emb_real[i], K.emb_cplx[i].real, K.emb_cplx[i].imag] for i in range(3)], dtype=float)
        U_ok = K._lll_3d(embs_ok)
        B_ok = [[int(U_ok[i, k]) for k in range(3)] for i in range(3)]
        Rb = 6 if len(primes) < 40 else 5
        for c0 in range(-Rb, Rb + 1):
            for c1 in range(-Rb, Rb + 1):
                for c2 in range(0, Rb + 1):
                    if c0 or c1 or c2:
                        try_el([c0 * B_ok[0][m] + c1 * B_ok[1][m] + c2 * B_ok[2][m] for m in range(3)])

        def lll_ideal(H_mat):
            cols = [[H_mat[i][j] for i in range(3)] for j in range(3)]
            embs = np.array([[K.real_emb_frac(c), K.cplx_emb_frac(c).real, K.cplx_emb_frac(c).imag] for c in cols], dtype=float)
            U = K._lll_3d(embs)
            return [[int(U[i, 0]) * cols[0][m] + int(U[i, 1]) * cols[1][m] + int(U[i, 2]) * cols[2][m] for m in range(3)] for i in range(3)]

        rp = 3 if len(primes) < 60 else 2
        for P in primes:
            BP = lll_ideal(P["H"])
            for c0 in range(-rp, rp + 1):
                for c1 in range(-rp, rp + 1):
                    for c2 in range(0, rp + 1):
                        if c0 or c1 or c2:
                            try_el([c0 * BP[0][m] + c1 * BP[1][m] + c2 * BP[2][m] for m in range(3)])

        n_fb = len(primes)
        def build_compact_hnf(rows_l, elems_l):
            H_c = [None] * n_fb
            sel_r, sel_e = [], []
            for row, el in zip(rows_l, elems_l):
                v = list(row); in_sp = True
                for j in range(n_fb):
                    if v[j] == 0: continue
                    if H_c[j] is None or v[j] % H_c[j][j] != 0: in_sp = False; break
                    q = v[j] // H_c[j][j]; v = [v[k] - q * H_c[j][k] for k in range(n_fb)]
                if not in_sp:
                    sel_r.append(row); sel_e.append(el)
                    v = list(row)
                    for j in range(n_fb):
                        if v[j] == 0: continue
                        if H_c[j] is None:
                            if v[j] < 0: v = [-x for x in v]
                            H_c[j] = v
                            for i in range(j):
                                if H_c[i] is not None and H_c[i][j] != 0:
                                    q = H_c[i][j] // H_c[j][j]
                                    if q: H_c[i] = [H_c[i][k] - q * H_c[j][k] for k in range(n_fb)]
                            break
                        else:
                            aa, bb = H_c[j][j], v[j]
                            if bb % aa == 0:
                                q = bb // aa; v = [v[k] - q * H_c[j][k] for k in range(n_fb)]
                            else:
                                or_, r_ = aa, bb; os_, s_ = 1, 0; ot_, t_ = 0, 1
                                while r_ != 0:
                                    q = or_ // r_; or_, r_ = r_, or_ - q * r_
                                    os_, s_ = s_, os_ - q * s_; ot_, t_ = t_, ot_ - q * t_
                                if or_ < 0: or_, os_, ot_ = -or_, -os_, -ot_
                                ho = H_c[j]; u1, u2 = -bb // or_, aa // or_
                                H_c[j] = [os_ * ho[k] + ot_ * v[k] for k in range(n_fb)]
                                v = [u1 * ho[k] + u2 * v[k] for k in range(n_fb)]
                                for i in range(j):
                                    if H_c[i] is not None and H_c[i][j] != 0:
                                        q = H_c[i][j] // H_c[j][j]
                                        if q: H_c[i] = [H_c[i][k] - q * H_c[j][k] for k in range(n_fb)]
            return H_c, sel_r, sel_e

        H_c, sel_r, sel_e = build_compact_hnf(rels, rel_elems)
        if any(H_c[j] is None or H_c[j][j] > 1 for j in range(n_fb)):
            t_idxs = [j for j in range(n_fb) if H_c[j] is None or H_c[j][j] > 1]
            for i1 in t_idxs:
                for i2 in range(min(n_fb, 15)):
                    BP = lll_ideal(K.ideal_mul_H(primes[i1]["H"], primes[i2]["H"]))
                    for c0 in range(-2, 3):
                        for c1 in range(-2, 3):
                            for c2 in range(0, 3):
                                if c0 or c1 or c2:
                                    try_el([c0 * BP[0][m] + c1 * BP[1][m] + c2 * BP[2][m] for m in range(3)])
            H_c, sel_r, sel_e = build_compact_hnf(rels, rel_elems)

        assert all(H_c[j] is not None for j in range(n_fb))
        # Independently re-certify EVERY selected relation: exact norm equality |N(el)| == prod N(P)^{row[idx]}
        for row, el in zip(sel_r, sel_e):
            nc = 1
            for idx, exp_v in enumerate(row):
                if exp_v:
                    assert K.val_at_prime(el, primes[idx]) == exp_v
                    nc *= primes[idx]["norm"] ** exp_v
            assert nc == abs(K.norm_ok(el)), "Relation norm mismatch!"

        h_upper = 1
        for j in range(n_fb): h_upper *= H_c[j][j]

        # Exact S-class-group 2-rank upper bound:
        # Factor base generates Cl(O_{K,S}) (by Minkowski bound); quotienting by found principal ideals
        # and all primes in S_K gives a surjection onto Cl(O_{K,S})/2, hence dim Cl(O_{K,S})[2] <= n_fb - rank_{F_2}(M_S mod 2).
        S_idxs = sorted(idx for idx, P in enumerate(primes) if P["p"] in bad_p)
        S_idx_set = set(S_idxs)
        t_S = len(S_idxs)
        M_S_mod2 = [[r[j] & 1 for j in range(n_fb)] for r in sel_r]
        for idx in S_idxs:
            M_S_mod2.append([1 if j == idx else 0 for j in range(n_fb)])
        rank_MS_mod2 = len(gf2_rref(M_S_mod2, n_fb)[0])
        dim_ClS2_ub = n_fb - rank_MS_mod2
        # By Dirichlet S-unit theorem (r1=r2=1 => unit rank = 1 + t_S) + exact sequence for K(S,2)
        # + N_{K/Q}(Q(S,2)) = Q(S,2)^3 = Q(S,2) mod squares:
        # dim H(S) = 1 + t_S - |S| + dim Cl(O_{K,S})[2] <= dim_H_S_ub.
        dim_H_S_ub = 1 + t_S - len(bad_p) + dim_ClS2_ub

        # Construct certified global elements in H(S) using EXACT integer norm signs (NO floats!)
        G_elems = [[-c for c in K.one_ok], eps] + sel_e
        G_vecs = [[0] * n_fb, [0] * n_fb] + sel_r
        m_gens = len(G_elems)
        cond_rows = []
        for idx in range(n_fb):
            if idx not in S_idx_set:
                cond_rows.append([G_vecs[g][idx] & 1 for g in range(m_gens)])
        # For signature (1,1), sgn(sigma_1(alpha)) == sgn(N_{K/Q}(alpha)) identically!
        cond_rows.append([1 if K.norm_ok(el) < 0 else 0 for el in G_elems])
        for p in fb_rat_p:
            cond_rows.append([sum(primes[idx]["f"] * G_vecs[g][idx] for idx in range(n_fb) if primes[idx]["p"] == p) & 1 for g in range(m_gens)])
        H_null = gf2_nullspace(cond_rows, m_gens)

        bad_maps = {}
        local_image_dims = {}
        for p in bad_p:
            ps = K.factor_prime(p)
            if p == 2:
                if len(ps) == 1 and ps[0]["e"] == 3:
                    loc = LocalTwoTotallyRamified(K, ps[0])
                    bad_maps[2] = (5, 1, loc.map_frac_elem)
                    local_image_dims[str(p)] = 1
                else:
                    loc = LocalTwoSplit(K)
                    bad_maps[2] = (9, 3, loc.map_frac_elem)
                    local_image_dims[str(p)] = 3
            else:
                locs = [OddLocalPrime(K, P) for P in ps]
                nr = sum(1 for P in ps if P["e"] * P["f"] == 1)
                assert nr in (0, 1, 3)
                dim_E = 0 if nr == 0 else (1 if nr == 1 else 2)
                def mk(ll):
                    return lambda num, den=1: [b_ for lc in ll for b_ in lc.map_frac_elem(num, den)]
                bad_maps[p] = (2 * len(ps), dim_E, mk(locs))
                local_image_dims[str(p)] = dim_E

        good_locs = []
        qc = max(fb_rat_p) + 1
        while len(good_locs) < 25:
            qc = sp.nextprime(qc)
            if qc in bad_p: continue
            for P in K.factor_prime(qc):
                if P["e"] == 1 and P["f"] == 1:
                    good_locs.append(OddLocalPrime(K, P)); break

        G_bad = {p: [bad_maps[p][2](el) for el in G_elems] for p in bad_p}
        G_good = [[lc.map_int_elem(el)[1] for lc in good_locs] for el in G_elems]
        def ev_bad(xv, p):
            dt = bad_maps[p][0]; r = [0] * dt
            for i, bit in enumerate(xv):
                if bit:
                    gv = G_bad[p][i]
                    for k in range(dt): r[k] ^= gv[k]
            return r
        def ev_full(xv):
            out = []
            for p in bad_p: out.extend(ev_bad(xv, p))
            gd = [0] * len(good_locs)
            for i, bit in enumerate(xv):
                if bit:
                    gg = G_good[i]
                    for k in range(len(good_locs)): gd[k] ^= gg[k]
            out.extend(gd)
            return out

        H_basis_x, bf, pf_ = [], [], []
        ncols_f = sum(bad_maps[p][0] for p in bad_p) + len(good_locs)
        for xv in H_null:
            # Explicitly certify that product of G_elems[i]^{xv[i]} lies in H(S):
            # (1) even valuation at every prime P not in S_K; (2) exact positive square norm in Q^x!
            for idx in range(n_fb):
                if idx not in S_idx_set:
                    assert sum(G_vecs[g][idx] for g, bit in enumerate(xv) if bit) % 2 == 0
            prod_norm = 1
            for g, bit in enumerate(xv):
                if bit:
                    prod_norm *= K.norm_ok(G_elems[g])
            assert prod_norm > 0 and isqrt(prod_norm) ** 2 == prod_norm

            fv = ev_full(xv)
            if not gf2_in_span(fv, bf, pf_):
                H_basis_x.append(xv); bf, pf_ = gf2_rref(bf + [fv], ncols_f)
        dim_H_seen = len(H_basis_x)

        # THE S-CLASS-GROUP 2-RANK SQUEEZE:
        # dim_H_seen = dim Phi(H(S)) <= dim H(S) <= dim_H_S_ub == dim_H_seen
        # => (a) dim H(S) == dim_H_S_ub exact, (b) H_basis_x spans ALL of H(S), (c) Phi is injective on H(S)!
        assert dim_H_seen == dim_H_S_ub, f"S-class-group squeeze failed: seen={dim_H_seen}, ub={dim_H_S_ub}"
        dim_H = dim_H_seen
        print(f"  [2b] EXACT S-class-group squeeze: t={t_S}, |S|={len(bad_p)}, Cl_S[2]_ub={dim_ClS2_ub}, dim H(S)_ub={dim_H_S_ub} == seen={dim_H_seen} => complete & Phi injective!")

        def pt_ok(u, d):
            return [u * K.one_ok[k] - (d * d) * K.theta_ok[k] for k in range(3)]
        def is_qp_sq(val, p):
            if val == 0: return False
            v, t_v = 0, val
            while t_v % p == 0: t_v //= p; v += 1
            if v & 1: return False
            return ((t_v & 7) == 1) if p == 2 else (pow(t_v % p, (p - 1) // 2, p) == 1)

        sel_conds = []
        for p in bad_p:
            dt, dE, mfn = bad_maps[p]
            Bl, pl = [], []
            if dE > 0:
                for gx, gy in basis_int:
                    vec = mfn(pt_ok(gx, 1), 1)
                    if not gf2_in_span(vec, Bl, pl): Bl, pl = gf2_rref(Bl + [vec], dt)
                for e in [0, 1, 2, 3]:
                    if len(Bl) == dE: break
                    d_v = p ** e; d2, d4, d6 = d_v * d_v, d_v ** 4, d_v ** 6
                    lim = 300 if p < 20 else 2000
                    for u in range(-lim, lim + 1):
                        if len(Bl) == dE: break
                        if is_qp_sq(u ** 3 + a2 * u * u * d2 + a4 * u * d4 + a6 * d6, p):
                            vec = mfn(pt_ok(u, d_v), 1)
                            if not gf2_in_span(vec, Bl, pl): Bl, pl = gf2_rref(Bl + [vec], dt)
                if len(Bl) < dE and p > 20:
                    xs_ = sp.Symbol("x")
                    for ge, _ in sp.factor_list(xs_ ** 3 + a2 * xs_ ** 2 + a4 * xs_ + a6, modulus=p)[1]:
                        gp = sp.Poly(ge, xs_)
                        if gp.degree() == 1:
                            r0 = (-int(gp.nth(0)) * pow(int(gp.nth(1)), -1, p)) % p
                            for k in range(-200, 201):
                                if len(Bl) == dE: break
                                u = r0 + k * p
                                if is_qp_sq(u ** 3 + a2 * u * u + a4 * u + a6, p):
                                    vec = mfn(pt_ok(u, 1), 1)
                                    if not gf2_in_span(vec, Bl, pl): Bl, pl = gf2_rref(Bl + [vec], dt)
            assert len(Bl) == dE
            ann = gf2_nullspace(Bl, dt) if Bl else [[1 if i == j else 0 for j in range(dt)] for i in range(dt)]
            Hp = [ev_bad(x, p) for x in H_basis_x]
            for w in ann:
                sel_conds.append([sum(w[k] & Hp[j][k] for k in range(dt)) & 1 for j in range(dim_H)])

        sel_ns = gf2_nullspace(sel_conds, dim_H)
        dim_sel2 = len(sel_ns)
        assert dim_sel2 == 3
        gvecs = [[b_ for p in bad_p for b_ in bad_maps[p][2](pt_ok(gx, 1), 1)] +
                 [lc.map_int_elem(pt_ok(gx, 1))[1] for lc in good_locs] for gx, gy in basis_int]
        Bg, _ = gf2_rref(gvecs, ncols_f)
        assert len(Bg) == 3
        print(f"  [2c] EXACT 2-Selmer: dim Sel^(2) = {dim_sel2}, known basis rank in E/2E = 3 => rank=3, Sha[2]=0!")

        # --- Stage 3: Torsion, First-Principles Height Bounds, Exact Doubling & Interval Sylvester ---
        g_tors = 0; tors_witness = []
        for l in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
            if l in bad_p: continue
            cnt = count_Fp(a2, a4, a6, l)
            g_tors = cnt if g_tors == 0 else gcd(g_tors, cnt)
            tors_witness.append((l, cnt))
            if g_tors == 1: break
        if g_tors == 2:
            xs_ = sp.Symbol("x")
            assert sp.Poly(xs_ ** 3 + a2 * xs_ ** 2 + a4 * xs_ + a6, xs_).is_irreducible
        else:
            assert g_tors == 1

        w0_rat, B_elem_iv, B_upper_iv, M_err_iv, W_max_int, e_p_map = certify_elementary_height_bounds(
            a2, a4, a6, Delta, w0_str
        )
        mp.iv.dps = 60
        lam_target_iv = mp.iv.mpf(lam_target_str)
        lam_spec_iv = mp.iv.mpf(lam_spec_str)

        # Certified 3x3 height pairing matrix via exact 7-fold rational doubling
        h_b_iv = [exact_doubling_height_iv(P[0], 7, b2, b4, b6, b8, M_err_iv) for P in basis]
        M_ht_iv = [[None] * 3 for _ in range(3)]
        for i in range(3):
            M_ht_iv[i][i] = h_b_iv[i]
            for j in range(i):
                Pij = ec_add(basis[i], basis[j], a2, a4)
                hij_iv = exact_doubling_height_iv(Pij[0], 7, b2, b4, b6, b8, M_err_iv)
                M_ht_iv[i][j] = M_ht_iv[j][i] = (hij_iv - h_b_iv[i] - h_b_iv[j]) / 2

        def det3_iv(M):
            a0, b0, c0 = M[0]; d0, e0, f0 = M[1]; g0, h0, i0 = M[2]
            return a0 * (e0 * i0 - f0 * h0) - b0 * (d0 * i0 - f0 * g0) + c0 * (d0 * h0 - e0 * g0)

        detR_iv = det3_iv(M_ht_iv)
        # Certify strict Siksek index bound: I^2 <= 2*R / lam_target^3 < 16 => integer index I <= 3!
        siksek_ratio_iv = mp.iv.sqrt(2 * detR_iv / (lam_target_iv ** 3))
        assert 2 * detR_iv < 16 * (lam_target_iv ** 3)
        I_max = iv_floor_upper(siksek_ratio_iv)
        assert I_max == 3

        # Certify strict spectral lower bound lambda_min(M_ht) > lam_spec via interval Sylvester minors
        M_shift = [[M_ht_iv[i][j] - (lam_spec_iv if i == j else 0) for j in range(3)] for i in range(3)]
        m1_iv = M_shift[0][0]
        m2_iv = M_shift[0][0] * M_shift[1][1] - M_shift[0][1] ** 2
        m3_iv = det3_iv(M_shift)
        assert m1_iv > 0 and m2_iv > 0 and m3_iv > 0, f"Interval Sylvester failed for {name}!"

        # Exhaustive closed-box search up to H_box > exp(B_elem + lam_target)
        box_thresh_iv = iv_exp(B_elem_iv + lam_target_iv)
        H_box = iv_floor_upper(box_thresh_iv) + 1
        assert box_thresh_iv < iv_rat(H_box)
        box_heights = []
        d_max = isqrt(H_box)
        for d_v in range(1, d_max + 1):
            d2, d4, d6 = d_v * d_v, d_v ** 4, d_v ** 6
            for u in range(-H_box, H_box + 1):
                if gcd(abs(u), d_v) != 1: continue
                rhs = u ** 3 + a2 * u * u * d2 + a4 * u * d4 + a6 * d6
                if rhs >= 0:
                    v = isqrt(rhs)
                    if v * v == rhs:
                        h_iv = exact_doubling_height_iv(Fraction(u, d2), 5, b2, b4, b6, b8, M_err_iv)
                        assert h_iv > lam_target_iv, f"Found point below lam_target in box: ({u}/{d2})"
                        box_heights.append(h_iv)
        assert len(box_heights) >= 3
        min_box_h_iv = min(box_heights, key=lambda h: h.a)
        min_h_box_lb = outward_down(min_box_h_iv, 6)

        # Certify p-saturation for all primes p <= 11 (strictly covers p <= I_max = 3)
        sat_primes = list(sp.primerange(2, max(I_max, 11) + 1))
        for p in sat_primes:
            rows_p = []
            l = 5
            while len(rows_p) < 6 and l < 20000:
                l = sp.nextprime(l)
                if l in bad_p: continue
                cnt = count_Fp(a2, a4, a6, l)
                if cnt % p == 0 and (cnt // p) % p != 0:
                    mo = cnt // p
                    imgs = [ec_mul_mod(mo, reduce_pt_mod(P, l), a2, a4, l) for P in basis]
                    gen = next((im for im in imgs if im is not None), None)
                    if gen is None: continue
                    row = []
                    for im in imgs:
                        if im is None: row.append(0)
                        else:
                            cur = gen; dl = None
                            for kd in range(1, p):
                                if cur == im: dl = kd; break
                                cur = ec_add_mod(cur, gen, a2, a4, l)
                            assert dl is not None; row.append(dl)
                    rows_p.append(row)
            DM = DomainMatrix([[GF(p)(val) for val in r] for r in rows_p], (len(rows_p), 3), GF(p))
            assert DM.rank() == 3, f"Failed {p}-saturation!"
        print(f"  [3] Torsion trivial (gcd={g_tors}), B_elem <= {outward_up(B_elem_iv, 4):.4f}, H_box={H_box} -> min h_hat >= {outward_down(min_box_h_iv, 4):.4f} > {lam_target_str};")
        print(f"      R in [{outward_down(detR_iv, 6):.6f}, {outward_up(detR_iv, 6):.6f}], sqrt(2R/lam^3) in [{outward_down(siksek_ratio_iv, 4):.4f}, {outward_up(siksek_ratio_iv, 4):.4f}] => I <= {I_max}; lam_min > {lam_spec_str}; p-sat <= {sat_primes[-1]}!")

        # --- Stage 4: 580-Digit Outward Interval David (1995) Thm 2.1 + Carlson R_F + Dual LLL ---
        P_x_poly, x_inf, y_inf, x_inf_coeffs, y_inf_coeffs, exc_cert, min_to_UV = derive_birational_maps(
            a, b, a2, a4, a6
        )

        # Certify exact monic cubic minimal polynomial of x(P_inf), irreducibility (=> L != 0),
        # and Cauchy root-modulus criterion |c0| > 1 + |c1| + |c2| => h(x(P_inf)) = log(|c0|)/3 exactly!
        rho_s, X_s = sp.symbols("rho X")
        num_xi, den_xi = sp.fraction(sp.together(x_inf))
        mpoly_xinf = sp.Poly(sp.resultant(sp.expand(X_s * den_xi - num_xi), b * rho_s ** 3 - a, rho_s), X_s).monic()
        assert mpoly_xinf.degree() == 3 and mpoly_xinf.is_irreducible
        mpoly_coeffs = [int(c) for c in mpoly_xinf.all_coeffs()]
        assert abs(mpoly_coeffs[3]) > abs(mpoly_coeffs[0]) + abs(mpoly_coeffs[1]) + abs(mpoly_coeffs[2])

        mp.iv.dps = 580
        D_bis = 10 ** 490
        rt_iv = bracket_real_root([1, a2, a4, a6], -500, 500, D_bis)
        re_iv = (-iv_rat(a2) - rt_iv) / 2
        im_iv = mp.iv.sqrt(iv_rat(a4) - 2 * rt_iv * re_iv - re_iv * re_iv)
        omega_R = 2 * carlson_rf_iv(iv_rat(0), rt_iv - re_iv, im_iv, steps=775)
        im_half = carlson_rf_iv(iv_rat(0), (-iv_rat(a2) - 3 * rt_iv) / 2, im_iv, steps=775)
        area_iv = omega_R * im_half

        rho_iv = bracket_real_root([b, 0, 0, -a], 1, 3, D_bis)
        xinf_iv = (iv_rat(x_inf_coeffs[0]) + iv_rat(x_inf_coeffs[1]) * rho_iv + iv_rat(x_inf_coeffs[2]) * (rho_iv ** 2)) / ((1 - rho_iv) ** 2)
        yinf_iv = (iv_rat(y_inf_coeffs[0]) + iv_rat(y_inf_coeffs[1]) * rho_iv + iv_rat(y_inf_coeffs[2]) * (rho_iv ** 2) + iv_rat(y_inf_coeffs[3]) * (rho_iv ** 3)) / ((1 - rho_iv) ** 3)

        u_rel = []
        for x_iv, y_iv in [(iv_rat(bx), iv_rat(by)) for bx, by in basis_int] + [(xinf_iv, yinf_iv)]:
            u0 = carlson_rf_iv(x_iv - rt_iv, x_iv - re_iv, im_iv, steps=775) / omega_R
            assert (y_iv > 0) or (y_iv < 0)
            u_rel.append(u0 if (y_iv > 0) else (1 - u0))

        # Verify group law on P1 + P2 in 580-digit interval arithmetic (sanity cross-check)
        P12 = ec_add(basis[0], basis[1], a2, a4)
        x12_iv = iv_rat(P12[0].numerator, P12[0].denominator)
        y12_iv = iv_rat(P12[1].numerator, P12[1].denominator)
        u12_0 = carlson_rf_iv(x12_iv - rt_iv, x12_iv - re_iv, im_iv, steps=775) / omega_R
        u12_rel = u12_0 if (y12_iv > 0) else (1 - u12_0)
        gl_diff = u_rel[0] + u_rel[1] - u12_rel
        gl_int = iv_nint_exact(gl_diff)
        assert abs(gl_diff - iv_rat(gl_int)) < iv_rat(1, 10 ** 450)

        # Certify two-tail inequalities and C_exp in 580-digit interval arithmetic:
        # 1. |U| >= 1000 => |V| > 1000 (since (a/b)*987^3 > 1001*1009*1025)
        assert a * (987 ** 3) > b * 1001 * 1009 * 1025
        # 2. |V - rho*U| <= 13*rho - 11 < 0.01*rho*|U| => 0.99*rho*|U| < |V| < 1.01*rho*|U| < (rho + 1/20)*|U|
        assert (13 * rho_iv - 11) / (1000 * rho_iv) < iv_rat(1, 100)
        assert iv_rat(1, 100) * rho_iv < iv_rat(1, 20)
        # 3. |V| > 0.99*rho*1000 > 1200 => F'(V) > (0.99*rho*U)^2 * (3 - 70/1200) > 2.8*rho^2*U^2
        assert iv_rat(99, 100) * rho_iv * 1000 > 1200
        assert (iv_rat(99, 100) ** 2) * (3 - iv_rat(70, 1200)) > iv_rat(28, 10)
        # 4. C_exp = (80/(28*b*rho^2)) * sqrt(K_x * W_max^{1/3})
        vr_iv = rho_iv + iv_rat(1, 20)
        kx_num_iv = sum(iv_rat(abs(int(c))) * (vr_iv ** ev) * (iv_rat(1000) ** (eu + ev - 2))
                        for (eu, ev), c in P_x_poly.terms())
        kx_den_iv = (1 + vr_iv) ** 2
        kx_iv = mp.iv.mpf([min(kx_num_iv.a, kx_den_iv.a), max(kx_num_iv.b, kx_den_iv.b)])
        # Safe upper enclosure for max(kx_num, kx_den)
        if kx_num_iv.a >= kx_den_iv.b:
            kx_iv = kx_num_iv
        elif kx_den_iv.a >= kx_num_iv.b:
            kx_iv = kx_den_iv
        C_exp_iv = (iv_rat(80, 28) / b / (rho_iv ** 2)) * mp.iv.sqrt(kx_iv * iv_exp(iv_log(iv_rat(W_max_int)) / 3))

        # Certify ALL hypotheses of David (1995) Theorem 2.1 (k=5, D=3, h=22, E=e)
        g2_f = Fraction(c4, 12); g3_f = Fraction(c6, 216)
        D_g = math.lcm(g2_f.denominator, g3_f.denominator)
        h_1g2g3_iv = iv_log(iv_rat(max(D_g, abs(g2_f.numerator * (D_g // g2_f.denominator)),
                                       abs(g3_f.numerator * (D_g // g3_f.denominator)))))
        j_f = Fraction(c4 ** 3, Delta)
        h_j_iv = iv_log(iv_rat(max(abs(j_f.numerator), j_f.denominator)))
        h_E_iv = mp.iv.mpf([max(h_1g2g3_iv.a, h_j_iv.a), max(h_1g2g3_iv.b, h_j_iv.b)])
        h_dav = iv_rat(22)
        assert h_1g2g3_iv < h_dav and h_j_iv < h_dav

        # Basis and P_inf heights in David's normalization h_Dav = (3/2) * h_CPS
        max_bx = max(abs(bx) for bx, _ in basis_int)
        B_upper_580 = iv_log(iv_rat(W_max_int)) / 3
        h_dav_basis_ub = iv_rat(3, 2) * (iv_log(iv_rat(max_bx)) + B_upper_580)
        h_dav_inf_ub = iv_rat(3, 2) * (iv_log(iv_rat(abs(mpoly_coeffs[3]))) / 3 + B_upper_580)
        assert h_dav_basis_ub < h_dav and h_dav_inf_ub < h_dav

        # Period-lattice area term: check BOTH standard (divided by D=3) < 22 AND conservative (undivided) < 55
        period_term_divD = 3 * iv_pi() * (omega_R ** 2) / (3 * area_iv)
        period_term_noD = 3 * iv_pi() * (omega_R ** 2) / area_iv
        assert period_term_divD < iv_rat(22)
        logV_dav = iv_rat(55)  # strictly dominates h=22, 3*h_CPS, and even the undivided period term!
        assert period_term_noD < logV_dav
        assert 2 * h_dav_basis_ub < logV_dav and 2 * h_dav_inf_ub < logV_dav

        # Direct David (1995) Thm 2.1 comparison at N0 = 10^N_init_exp + strict monotonicity for all N >= N0
        E_iv = iv_exp(iv_rat(1))
        D_dav = iv_rat(3)
        c_quad_iv = mp.iv.mpf(lam_spec_str) / 2
        cDavid_iv = iv_rat(29, 10) * iv_rat(10 ** 36) * iv_rat(4 ** 50) * iv_exp(iv_rat(1073, 10) * iv_log(iv_rat(6)))
        N0_int = 10 ** N_init_exp
        B_dav_iv = iv_rat(4 * N0_int)
        lnB_iv = iv_log(B_dav_iv)
        lDE_iv = iv_log(D_dav * E_iv)
        assert lnB_iv > E_iv * h_dav and lnB_iv > logV_dav
        # Certify |L| < omega_R / 2 at N >= N0 (so |m| <= 3N + 1 <= 4N = B)
        assert c_quad_iv * iv_rat(N0_int ** 2) > iv_log(2 * C_exp_iv / omega_R)
        rhs_dav_iv = cDavid_iv * (D_dav ** 12) * (lnB_iv + lDE_iv) * ((iv_log(lnB_iv) + h_dav + lDE_iv) ** 6) * (logV_dav ** 5)
        lhs_dav_iv = c_quad_iv * iv_rat(N0_int ** 2) - iv_log(C_exp_iv)
        david_ratio_iv = lhs_dav_iv / rhs_dav_iv
        assert david_ratio_iv > iv_rat(10 ** 27)
        # Strict monotonicity for ALL N >= N0 (since log(N0) > 200):
        # d/dL [2L - log(L + log4 + lDE) - 6*log(log(L + log4) + h + lDE)] > 1.99 > 0 for all L >= 200
        assert iv_log(iv_rat(N0_int)) > 200
        L_min = iv_rat(200)
        lnB_min = L_min + iv_log(iv_rat(4))
        monotone_deriv_lb = 2 - 1 / (lnB_min + lDE_iv) - 6 / (lnB_min * (iv_log(lnB_min) + h_dav + lDE_iv))
        assert monotone_deriv_lb > iv_rat(199, 100)

        # 4-round certified exact-rational dual-basis LLL reduction
        Nb = N0_int
        lll_trace = []
        for ce in [4 * N_init_exp + 30, 35, 16, 12]:
            Ci = 10 ** ce
            ir = [iv_nint_exact(u_j * Ci) for u_j in u_rel]
            A_orig = [
                [1, 0, 0, ir[0]],
                [0, 1, 0, ir[1]],
                [0, 0, 1, ir[2]],
                [0, 0, 0, Ci],
            ]
            B_red = exact_lll(A_orig)
            dist2_frac = certified_dual_dist2_lb(A_orig, B_red, [0, 0, 0, ir[3]])
            dist2_iv = iv_rat(dist2_frac.numerator, dist2_frac.denominator)
            rad2_iv = dist2_iv - iv_rat(3 * Nb * Nb)
            assert rad2_iv > 0
            lb_sL_iv = mp.iv.sqrt(rad2_iv) - iv_rat(3 * Nb + 1, 2)
            assert lb_sL_iv > 0
            ubd_iv = mp.iv.sqrt(iv_log(C_exp_iv * iv_rat(Ci) / (omega_R * lb_sL_iv)) / c_quad_iv)
            Nb = iv_floor_upper(ubd_iv)
            ir_sha = hashlib.sha256(str(ir).encode()).hexdigest()[:16]
            lll_trace.append({
                "log10_C": ce,
                "ir_sha256_16": ir_sha,
                "N_ub_upper": outward_up(ubd_iv, 6),
                "N_new": Nb,
            })
        david_ratio_lb_str = outward_sci_down(david_ratio_iv, 4)
        print(f"  [4a] Certified David N0=10^{N_init_exp} (ratio >= {david_ratio_lb_str}, logV=55);")
        print(f"       Interval dual-LLL -> {[t['N_new'] for t in lll_trace]} (ub_upper={outward_up(ubd_iv, 4):.4f}, final N <= {Nb})")

        # Exact integer bisection for ALL |U| <= 5000 (ZERO floats!)
        int_sols = set()
        for Ui in range(-5000, 5001):
            rhs = a * (Ui - 1) * (Ui - 9) * (Ui - 25)
            if rhs % b != 0: continue
            tF = rhs // b
            for Vi in exact_integer_F_roots(tF):
                assert b * (Vi - 1) * (Vi - 9) * (Vi - 25) == a * (Ui - 1) * (Ui - 9) * (Ui - 25)
                int_sols.add((Ui, Vi))

        # Filter-free exhaustive enumeration of ALL (n1, n2, n3) in [-Nb, Nb]^3
        c0_m = [ec_mul(k, basis[0], a2, a4) for k in range(-Nb, Nb + 1)]
        c1_m = [ec_mul(k, basis[1], a2, a4) for k in range(-Nb, Nb + 1)]
        c2_m = [ec_mul(k, basis[2], a2, a4) for k in range(-Nb, Nb + 1)]
        special_hits = 0
        total_triples = (2 * Nb + 1) ** 3
        for p0 in c0_m:
            for p1 in c1_m:
                p01 = ec_add(p0, p1, a2, a4)
                for p2 in c2_m:
                    P = ec_add(p01, p2, a2, a4)
                    res = min_to_UV(P)
                    if res is None:
                        continue
                    if isinstance(res[0], str):
                        special_hits += 1
                    else:
                        Uf, Vf = res
                        if Uf.denominator == 1 and Vf.denominator == 1:
                            Ui, Vi = int(Uf), int(Vf)
                            assert b * (Vi - 1) * (Vi - 9) * (Vi - 25) == a * (Ui - 1) * (Ui - 9) * (Ui - 25)
                            int_sols.add((Ui, Vi))
        sols_sorted = sorted(int_sols)
        lcm_hits = []
        for Ui, Vi in sols_sorted:
            if Ui >= 49 and Vi > Ui:
                su, sv = isqrt(Ui), isqrt(Vi)
                if su * su == Ui and sv * sv == Vi and (su & 1) and (sv & 1):
                    nn, mm = (su - 7) // 2, (sv - 7) // 2
                    if M_int(mm, 6) == M_int(nn, 6):
                        lcm_hits.append((nn, mm))
                        all_lcm_collisions.append((nn, mm, name))
        print(f"  [4b] FILTER-FREE checked ALL {total_triples} triples (special={special_hits}) + exact-bisection |U|<=5000.")
        print(f"       ALL {len(sols_sorted)} integer pts (U,V) in Z^2: {sols_sorted}")
        print(f"       Valid k=6 LCM collisions (n < m): {lcm_hits}")

        cert["curves"][name] = {
            "a": a, "b": b,
            "minimal_model": [0, a2, 0, a4, a6],
            "Delta": Delta,
            "globally_minimal_v_lt_12": True,
            "kodaira_valuations": kodaira_vals,
            "reverse_map_exceptions": exc_cert,
            "d_K": dK,
            "M_K_upper": K.MK_upper,
            "factor_base_size": n_fb,
            "S_primes_above_bad_p": t_S,
            "dim_ClS2_upper": dim_ClS2_ub,
            "dim_H_S_upper": dim_H_S_ub,
            "dim_H_S_seen": dim_H_seen,
            "S_class_group_squeeze_exact": True,
            "local_image_dims": local_image_dims,
            "h_K_upper_bound": h_upper,
            "unit_ok_coords": eps,
            "unit_log_upper": outward_up(R_unit_iv, 6),
            "unit_non_q_witnesses": unit_non_q_witnesses,
            "dim_Sel2": dim_sel2,
            "rank": 3,
            "Sha2_trivial": True,
            "torsion_trivial": True,
            "torsion_witness": tors_witness,
            "basis": basis_int,
            "archimedean_w0": w0_str,
            "archimedean_strict_verified": True,
            "finite_e_p_bounds": {str(p): v for p, v in e_p_map.items()},
            "B_elem_upper": outward_up(B_elem_iv, 6),
            "B_upper_logWmax_div3": outward_up(B_upper_iv, 6),
            "regulator_E_interval": [outward_down(detR_iv, 8), outward_up(detR_iv, 8)],
            "lambda_min_certified_lb": float(lam_spec_str),
            "H_box": H_box,
            "min_h_hat_in_box_lb": min_h_box_lb,
            "siksek_sqrt_2R_lam3_interval": [outward_down(siksek_ratio_iv, 6), outward_up(siksek_ratio_iv, 6)],
            "siksek_I_max": I_max,
            "p_saturated_up_to": sat_primes[-1],
            "x_inf_minpoly_coeffs": mpoly_coeffs,
            "h_E_upper": outward_up(h_E_iv, 6),
            "h_dav_basis_ub": outward_up(h_dav_basis_ub, 6),
            "h_dav_inf_ub": outward_up(h_dav_inf_ub, 6),
            "period_term_divD_upper": outward_up(period_term_divD, 6),
            "period_term_noD_upper": outward_up(period_term_noD, 6),
            "C_exp_upper": outward_up(C_exp_iv, 6),
            "david_h": 22,
            "david_logV": 55,
            "N_init_exp": N_init_exp,
            "david_ratio_lb": david_ratio_lb_str,
            "lll_trace": lll_trace,
            "final_N_bound": Nb,
            "triples_checked_filter_free": total_triples,
            "all_integer_solutions_UV": sols_sorted,
            "valid_lcm_collisions_nm": lcm_hits,
        }

    all_lcm_collisions.sort()
    assert [(n, m) for n, m, _ in all_lcm_collisions] == [(3, 4), (5, 6), (13, 15)]
    cert["all_lcm_collisions_k6"] = [{"n": n, "m": m, "gap": m - n, "ratio": r} for n, m, r in all_lcm_collisions]
    cert["disjoint_collisions_k6"] = [c for c in cert["all_lcm_collisions_k6"] if c["gap"] >= 6]
    assert len(cert["disjoint_collisions_k6"]) == 0
    cert["transcendental_backend"]["certified_eval_counts"] = dict(TRANSCENDENTAL_COUNTS)
    cert["elapsed_seconds"] = round(time.time() - t_start, 2)
    with open("k6-complete-certificate.json", "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
    print("\n======================================================================")
    print(f"COMPLETE k = 6 PROOF CERTIFIED IN {cert['elapsed_seconds']}s!")
    print(f"Unique k=6 collisions (0 <= n < m): {all_lcm_collisions}")
    print(f"Disjoint collisions (m >= n + 6): {cert['disjoint_collisions_k6']} -> Erdos 677 PROVED for k = 6!")
    print("Saved certificate to k6-complete-certificate.json")
    print("======================================================================")


if __name__ == "__main__":
    certify_all()
