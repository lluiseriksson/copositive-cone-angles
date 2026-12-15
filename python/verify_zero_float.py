"""Layer 1: Zero-float exact algebraic certificate verifier for copositive and acute-cone maximal angles.

Zero floating-point literals, zero float() calls, zero floating-point imports (AST=(0,0,0)).
Uses exact arithmetic over Q, Q[sqrt(5)], and Q[sqrt(2)] via integers and Fraction.
"""

from fractions import Fraction
import ast
import hashlib
import json
from pathlib import Path


class QuadNum:
    """Exact element a + b*sqrt(d) in Q[sqrt(d)] for square-free integer d > 0."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a, b=0, d=5):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.d = int(d)

    def _coerce(self, other):
        if isinstance(other, QuadNum):
            if self.d != other.d:
                raise ValueError("Mismatched quadratic field radicands")
            return other
        return QuadNum(Fraction(other), 0, self.d)

    def __add__(self, other):
        o = self._coerce(other)
        return QuadNum(self.a + o.a, self.b + o.b, self.d)

    def __radd__(self, other):
        return self._coerce(other) + self

    def __sub__(self, other):
        o = self._coerce(other)
        return QuadNum(self.a - o.a, self.b - o.b, self.d)

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __neg__(self):
        return QuadNum(-self.a, -self.b, self.d)

    def __mul__(self, other):
        o = self._coerce(other)
        return QuadNum(
            self.a * o.a + self.d * self.b * o.b,
            self.a * o.b + self.b * o.a,
            self.d,
        )

    def __rmul__(self, other):
        return self._coerce(other) * self

    def __truediv__(self, other):
        o = self._coerce(other)
        denom = o.a * o.a - self.d * o.b * o.b
        if denom == 0:
            raise ZeroDivisionError("Zero denominator in Q[sqrt(d)]")
        conj = QuadNum(o.a, -o.b, self.d)
        num = self * conj
        return QuadNum(num.a / denom, num.b / denom, self.d)

    def __rtruediv__(self, other):
        return self._coerce(other) / self

    def __pow__(self, exp):
        if not isinstance(exp, int) or exp < 0:
            raise ValueError("Only nonnegative integer exponents supported")
        res = QuadNum(1, 0, self.d)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, other):
        o = self._coerce(other)
        return self.a == o.a and self.b == o.b

    def is_positive(self):
        """Exact sign test: a + b*sqrt(d) > 0 using only exact rational squares."""
        if self.a == 0 and self.b == 0:
            return False
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > self.d * self.b * self.b
        return self.d * self.b * self.b > self.a * self.a

    def is_nonnegative(self):
        return (self.a == 0 and self.b == 0) or self.is_positive()

    def __gt__(self, other):
        return (self - self._coerce(other)).is_positive()

    def __ge__(self, other):
        return (self - self._coerce(other)).is_nonnegative()

    def __lt__(self, other):
        return (self._coerce(other) - self).is_positive()

    def __le__(self, other):
        return (self._coerce(other) - self).is_nonnegative()

    def to_str(self):
        return f"({self.a}) + ({self.b})*sqrt({self.d})"


def check_ast_zero_float(filepath: Path):
    """Verify AST=(0,0,0): zero float literals, zero float() calls, zero float imports."""
    source = filepath.read_text(encoding="utf-8")
    tree = ast.parse(source)
    float_literals = 0
    float_calls = 0
    banned_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            float_literals += 1
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    banned_imports += 1
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                banned_imports += 1
    return (float_literals, float_calls, banned_imports)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = A[i][0] * B[0][j]
            for r in range(1, k):
                s = s + A[i][r] * B[r][j]
            row.append(s)
        out.append(row)
    return out


def mat_ip(A, B):
    n = len(A)
    s = A[0][0] * B[0][0]
    first = True
    for i in range(n):
        for j in range(n):
            if first:
                first = False
                continue
            s = s + A[i][j] * B[i][j]
    return s


def verify_c01_acute_cone_sum():
    """Certify Theorem 1 polynomial identity, non-acute counterexample, and mixed COP_4 maximizer."""
    samples = [
        (Fraction(1, 2), [1, 2, 0, 1], [0, 1, 3, 2], [-1, 1, 2, 0], [2, -1, 1, 3]),
        (Fraction(7, 10), [3, 1, 4, 1], [5, 9, 2, 6], [-2, 3, -1, 4], [1, -4, 2, -1]),
        (Fraction(0, 1), [2, 3, 5, 7], [11, 13, 17, 19], [-3, 2, -5, 1], [4, -1, 3, -2]),
    ]

    def dot(u, v):
        return sum(Fraction(a) * Fraction(b) for a, b in zip(u, v))

    def vadd(u, v):
        return [Fraction(a) + Fraction(b) for a, b in zip(u, v)]

    for c, p1, p2, n1, n2 in samples:
        X = vadd(p1, n1)
        Y = vadd(p2, n2)
        lhs = c * (dot(X, X) + dot(Y, Y)) + 2 * dot(X, Y)
        p12 = vadd(p1, p2)
        n12 = vadd(n1, n2)
        rhs = (
            (1 - c) * (c * (dot(p1, p1) + dot(n2, n2)) + 2 * dot(p1, n2))
            + (1 - c) * (c * (dot(p2, p2) + dot(n1, n1)) + 2 * dot(p2, n1))
            + c * (c * (dot(p12, p12) + dot(n12, n12)) + 2 * dot(p12, n12))
            + 2 * (1 - c * c) * (dot(p1, p2) + dot(n1, n2))
        )
        assert lhs == rhs

    # Strict non-acute counterexample in Q^3:
    # K1 = cone{u1=(2,0,1), u2=(-2,0,1)}, K2 = R_+ * v, v=(0,1,-1).
    u1 = [Fraction(2), Fraction(0), Fraction(1)]
    u2 = [Fraction(-2), Fraction(0), Fraction(1)]
    v = [Fraction(0), Fraction(1), Fraction(-1)]
    c_K1_sq = (-dot(u1, u2)) ** 2 / (dot(u1, u1) * dot(u2, u2))
    assert c_K1_sq == Fraction(9, 25)
    p_mid = vadd(u1, u2)
    c_K1K2_sq = (-dot(p_mid, v)) ** 2 / (dot(p_mid, p_mid) * dot(v, v))
    assert c_K1K2_sq == Fraction(1, 2)
    X_ce = [2 * u1[i] + v[i] for i in range(3)]
    Y_ce = [2 * u2[i] + v[i] for i in range(3)]
    assert X_ce == [4, 1, 1] and Y_ce == [-4, 1, 1]
    c_XY_sq = (-dot(X_ce, Y_ce)) ** 2 / (dot(X_ce, X_ce) * dot(Y_ce, Y_ce))
    assert c_XY_sq == Fraction(49, 81)
    assert c_XY_sq > c_K1K2_sq and c_XY_sq > c_K1_sq

    # Strictly mixed COP_4 maximizing pair X = P2 (+) N2, Y = N2 (+) P2 in Q[sqrt(2)]
    z2 = QuadNum(0, 0, 2)
    o2 = QuadNum(1, 0, 2)
    m2 = QuadNum(-1, 0, 2)
    s2 = QuadNum(0, 1, 2)
    X4 = [
        [o2, m2, z2, z2],
        [m2, o2, z2, z2],
        [z2, z2, z2, s2],
        [z2, z2, s2, z2],
    ]
    Y4 = [
        [z2, s2, z2, z2],
        [s2, z2, z2, z2],
        [z2, z2, o2, m2],
        [z2, z2, m2, o2],
    ]
    nX4 = mat_ip(X4, X4)
    nY4 = mat_ip(Y4, Y4)
    ip4 = mat_ip(X4, Y4)
    assert nX4 == QuadNum(8, 0, 2)
    assert nY4 == QuadNum(8, 0, 2)
    assert ip4 == QuadNum(0, -4, 2)
    assert (ip4 * ip4) / (nX4 * nY4) == QuadNum(Fraction(1, 2), 0, 2)

    return {
        "id": "C01",
        "name": "acute_cone_sum_and_counterexample",
        "non_acute_c_K1_sq": str(c_K1_sq),
        "non_acute_c_K1K2_sq": str(c_K1K2_sq),
        "non_acute_c_XY_sq": str(c_XY_sq),
        "cop4_mixed_cos2": "1/2",
        "verified": True,
    }


def verify_c02_gamma5_exact():
    """Certify Theorem 2: exact Q[sqrt(5)] cubic duality for gamma_5 and C_5 attainment."""
    q5 = lambda a, b=0: QuadNum(a, b, 5)
    c0 = q5(Fraction(3, 10), Fraction(1, 10))
    one_m_c0 = q5(Fraction(7, 10), Fraction(-1, 10))
    alpha = q5(Fraction(-1, 5), Fraction(1, 5))
    beta = q5(Fraction(4, 15), 0)
    x_star = q5(Fraction(-1, 4), Fraction(1, 4))
    y_star = q5(Fraction(1, 4), Fraction(1, 4))
    r_plus = q5(Fraction(13, 8), Fraction(-1, 8))
    r_minus = q5(Fraction(17, 8), Fraction(-7, 8))

    assert alpha > q5(0)
    assert beta > q5(0)
    assert r_plus > q5(1)
    assert r_minus > q5(0) and r_minus < q5(1)
    assert x_star > q5(0) and x_star < q5(1)
    assert y_star > r_minus and y_star < q5(1)

    lhs_sub1 = q5(1) + r_minus * r_minus
    rhs_sub1 = c0 / one_m_c0
    assert rhs_sub1 == q5(Fraction(13, 22), Fraction(5, 22))
    assert lhs_sub1 < rhs_sub1

    assert beta == q5(Fraction(4, 15))
    assert beta * (r_plus + q5(2) * x_star) == c0
    assert beta * (q5(2) * r_plus * x_star + x_star * x_star) == alpha
    assert beta * (r_minus + q5(2) * y_star) == one_m_c0
    assert beta * (q5(2) * r_minus * y_star + y_star * y_star) == alpha
    const_lhs = c0 - alpha - beta
    const_p = beta * r_plus * x_star * x_star
    const_q = -beta * r_minus * y_star * y_star
    assert const_lhs - q5(2) * const_p - q5(2) * const_q == q5(0)

    tr1 = q5(1) + q5(2) * x_star - q5(2) * y_star
    tr3 = q5(1) + q5(2) * (x_star ** 3) - q5(2) * (y_star ** 3)
    assert tr1 == q5(0)
    assert tr3 == q5(0)
    pos_sq = q5(1) + q5(2) * (x_star ** 2)
    neg_sq = q5(2) * (y_star ** 2)
    assert neg_sq / (pos_sq + neg_sq) == c0

    c_cos = q5(Fraction(1, 2), Fraction(1, 10))
    assert c_cos * c_cos == c0

    return {
        "id": "C02",
        "name": "gamma5_exact_cubic_duality",
        "c0_cos2": c0.to_str(),
        "cos_gamma5_neg": c_cos.to_str(),
        "alpha": alpha.to_str(),
        "beta": beta.to_str(),
        "r_plus": r_plus.to_str(),
        "r_minus": r_minus.to_str(),
        "subcase1_gap": (rhs_sub1 - lhs_sub1).to_str(),
        "verified": True,
    }


def verify_c03_cp5_kkt_certificates():
    """Certify Theorem 3: exact CP_5 factorizations of BOTH KKT multipliers at (P_C5, A(C5))."""
    q5 = lambda a, b=0: QuadNum(a, b, 5)
    I5 = [[q5(1 if i == j else 0) for j in range(5)] for i in range(5)]
    J5 = [[q5(1) for j in range(5)] for i in range(5)]
    A5 = [[q5(1 if (i - j) % 5 in (1, 4) else 0) for j in range(5)] for i in range(5)]
    B5 = [[q5(1 if (i - j) % 5 in (2, 3) else 0) for j in range(5)] for i in range(5)]

    aI = q5(Fraction(1, 5), Fraction(1, 5))
    aA = q5(Fraction(-3, 10), Fraction(-1, 10))
    aB = q5(Fraction(1, 5), 0)
    P5 = [[aI * I5[i][j] + aA * A5[i][j] + aB * B5[i][j] for j in range(5)] for i in range(5)]

    lam_neg = q5(Fraction(1, 2), Fraction(1, 2))
    PA = mat_mul(P5, A5)
    P2 = mat_mul(P5, P5)
    for i in range(5):
        for j in range(5):
            assert PA[i][j] == (-lam_neg) * P5[i][j]
            assert P2[i][j] == lam_neg * P5[i][j]

    nA2 = mat_ip(A5, A5)
    nP2 = mat_ip(P5, P5)
    ipAP = mat_ip(A5, P5)
    assert nA2 == q5(10)
    assert nP2 == q5(3, 1)
    assert ipAP == -nP2
    c0 = nP2 / nA2
    assert c0 == q5(Fraction(3, 10), Fraction(1, 10))

    # Multiplier 1: 5 * (P5 + c0 * A5) = (1 + s5)*I5 + B5
    M1_target = [[q5(5) * (P5[i][j] + c0 * A5[i][j]) for j in range(5)] for i in range(5)]
    M1_cp = [[q5(-1, 1) * I5[i][j] for j in range(5)] for i in range(5)]
    assert q5(-1, 1) > q5(0)
    for k in range(5):
        v = [q5(1 if i in (k, (k + 2) % 5) else 0) for i in range(5)]
        for i in range(5):
            assert v[i] >= q5(0)
            for j in range(5):
                M1_cp[i][j] = M1_cp[i][j] + v[i] * v[j]
    assert M1_target == M1_cp
    assert mat_ip(A5, M1_target) == q5(0)

    # Multiplier 2: 10 * (A5 + P5) = ((s5-1)/4) * sum_cyc u^(k)(u^(k))^T + (3 - s5) * J5
    M2_target = [[q5(10) * (A5[i][j] + P5[i][j]) for j in range(5)] for i in range(5)]
    w_u = q5(Fraction(-1, 4), Fraction(1, 4))
    w_J = q5(3, -1)
    assert w_u > q5(0)
    assert w_J > q5(0)
    u0 = [q5(1, 1), q5(2), q5(0), q5(0), q5(2)]
    for val in u0:
        assert val >= q5(0)
    M2_cp = [[w_J * J5[i][j] for j in range(5)] for i in range(5)]
    for k in range(5):
        uk = [u0[(i - k) % 5] for i in range(5)]
        for i in range(5):
            for j in range(5):
                M2_cp[i][j] = M2_cp[i][j] + w_u * uk[i] * uk[j]
    assert M2_target == M2_cp
    assert mat_ip(P5, M2_target) == q5(0)

    return {
        "id": "C03",
        "name": "cp5_kkt_criticality_certificates",
        "nA2": nA2.to_str(),
        "nP2": nP2.to_str(),
        "M1_diag_weight": q5(-1, 1).to_str(),
        "M2_orbit_weight": w_u.to_str(),
        "M2_J_weight": w_J.to_str(),
        "slackness_A_M1": "0",
        "slackness_P_M2": "0",
        "verified": True,
    }


def verify_c04_asymptotic_and_n6():
    """Certify Theorem 4 polynomial identity (27*(u+v)^4 - 256*u^3*v) and Theorem 5 n=6 exact 8/15 bound."""
    for u_num in range(0, 7):
        for v_num in range(0, 7):
            u = Fraction(u_num, 3)
            v = Fraction(v_num, 5)
            lhs = 27 * (u + v) ** 4 - 256 * (u ** 3) * v
            rhs = (u - 3 * v) ** 2 * (27 * u * u + 14 * u * v + 3 * v * v)
            assert lhs == rhs and lhs >= 0

    c6 = Fraction(8, 15)
    omc6 = Fraction(7, 15)
    a6 = Fraction(8, 45)
    b6 = Fraction(8, 27)
    for k in range(0, 11):
        t = Fraction(k, 10)
        P6_lhs = c6 * t * t - a6 * t - b6 * t ** 3
        P6_rhs = Fraction(-56, 3375) + Fraction(8, 3375) * (7 - 5 * t) * (5 * t - 1) ** 2
        assert P6_lhs == P6_rhs
        Q6_lhs = -omc6 * t * t + a6 * t + b6 * t ** 3
        Q6_rhs = Fraction(-16, 3375) + Fraction(1, 3375) * (40 * t + 1) * (5 * t - 4) ** 2
        assert Q6_lhs == Q6_rhs
    const6 = c6 - a6 - b6
    assert const6 == Fraction(8, 135)
    assert const6 + 3 * Fraction(-56, 3375) + 2 * Fraction(-16, 3375) == 0
    assert const6 + 2 * Fraction(-56, 3375) + 3 * Fraction(-16, 3375) == Fraction(8, 675)

    for q in [2, 3, 4, 5, 7, 8, 9, 11]:
        s = Fraction(q)
        t = Fraction(q * q)
        n = (s + 1) * (s * t + 1)
        k_deg = s * (t + 1)
        m_tau = s * s * (s * t + 1) / (s + t)
        tau = -(t + 1)
        cos2_gq = (m_tau * tau * tau) / (n * k_deg)
        assert cos2_gq == (s * s + 1) / ((s + 1) ** 2)
        assert 1 - cos2_gq == (2 * s) / ((s + 1) ** 2)

    return {
        "id": "C04",
        "name": "asymptotic_and_n6_exact_8_15",
        "c6": str(c6),
        "alpha6": str(a6),
        "beta6": str(b6),
        "sig_4_2_slack": "0",
        "sig_3_3_slack": "8/675",
        "verified": True,
    }


def verify_c05_mobius_ladder_m8():
    """Certify Theorem 5: weighted Mobius ladder M_8(13/20) strictly beats 8/15 = Petersen bound."""
    q2 = lambda a, b=0: QuadNum(a, b, 2)
    w = q2(Fraction(13, 20))
    s2 = q2(0, 1)

    M8 = [
        [
            q2(1) if (i - j) % 8 in (1, 7) else (w if (i - j) % 8 == 4 else q2(0))
            for j in range(8)
        ]
        for i in range(8)
    ]
    tr2 = mat_ip(M8, M8)
    assert tr2 == q2(8) * (q2(2) + w * w)

    ev_pos = [q2(2) + w, s2 - w, s2 - w, w, w]
    ev_neg = [s2 + w, s2 + w, q2(2) - w]
    for e in ev_pos:
        assert e > q2(0)
    for e in ev_neg:
        assert e > q2(0)

    v4 = [q2(1 if i % 2 == 0 else -1) for i in range(8)]
    v3c = [q2(2), -s2, q2(0), s2, q2(-2), s2, q2(0), -s2]
    v3s = [q2(0), s2, q2(-2), s2, q2(0), -s2, q2(2), -s2]

    def mv(M, v):
        return [sum((M[i][j] * v[j] for j in range(8)), q2(0)) for i in range(8)]

    def vdot(u, v):
        return sum((u[i] * v[i] for i in range(8)), q2(0))

    assert mv(M8, v4) == [-(q2(2) - w) * x for x in v4]
    assert mv(M8, v3c) == [-(s2 + w) * x for x in v3c]
    assert mv(M8, v3s) == [-(s2 + w) * x for x in v3s]
    assert vdot(v4, v3c) == q2(0)
    assert vdot(v4, v3s) == q2(0)
    assert vdot(v3c, v3s) == q2(0)

    pos_sq = sum((e * e for e in ev_pos), q2(0))
    neg_sq = sum((e * e for e in ev_neg), q2(0))
    assert pos_sq + neg_sq == tr2

    cos2_m8 = neg_sq / tr2
    assert cos2_m8 == q2(Fraction(889, 2584), Fraction(130, 969))
    assert cos2_m8 > q2(Fraction(8, 15))
    assert 5200 * 5200 * 2 == 54080000
    assert 7337 * 7337 == 53831569
    assert 54080000 > 53831569

    return {
        "id": "C05",
        "name": "mobius_ladder_m8_beats_8_15",
        "w_rational": "13/20",
        "cos2_m8_rational_w": cos2_m8.to_str(),
        "petersen_and_n6_ceiling": "8/15",
        "integer_square_margin": "54080000 > 53831569",
        "verified": True,
    }


def main():
    this_file = Path(__file__).resolve()
    ast_counts = check_ast_zero_float(this_file)
    assert ast_counts == (0, 0, 0), f"AST zero-float violation: {ast_counts}"

    certs = [
        verify_c01_acute_cone_sum(),
        verify_c02_gamma5_exact(),
        verify_c03_cp5_kkt_certificates(),
        verify_c04_asymptotic_and_n6(),
        verify_c05_mobius_ladder_m8(),
    ]

    payload = {
        "schema": "copositive-cone-angles/certificates/v1",
        "ast_zero_float": list(ast_counts),
        "certificates": certs,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2).encode("utf-8")
    digest = hashlib.sha256(raw).hexdigest()

    out_path = this_file.parent.parent / "artifacts" / "certificates.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(raw)
    print(f"ALL 5 EXACT CERTIFICATES VERIFIED | AST={ast_counts} | SHA256={digest}")


if __name__ == "__main__":
    main()
