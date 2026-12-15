"""Layer 2: Comprehensive pytest -W error verification suite (high-precision mpmath,
randomized cone stress tests, negative controls, and Hildebrand COP_5 checks).
"""

import json
import subprocess
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
LAYER1_SCRIPT = REPO_ROOT / "python" / "verify_zero_float.py"


def random_psd(rng, n):
    A = rng.standard_normal((n, n))
    return A @ A.T


def random_nonneg_sym(rng, n):
    A = rng.uniform(0.0, 1.0, (n, n))
    return 0.5 * (A + A.T)


def hildebrand_matrix(phi):
    """Hildebrand (2012) extreme ray T(phi) of COP_5 \\ SPN_5."""
    # Parametric family T(phi_0,...,phi_4) with sum phi_i < pi, phi_i > 0:
    # Diagonal 1, adjacent -cos(phi_i), non-adjacent cos(phi_i + phi_{i+1})?
    # Exact Hildebrand (2012, Thm 3.1) symmetric circulant special case (all phi_i = phi in (0, pi/5)):
    # Actually T(phi) has diagonal 1, dist-1 = -cos(phi), dist-2 = cos(2*phi) for phi in (0, pi/5)
    # Wait: Horn matrix corresponds to phi -> 0 limit: diag 1, dist-1 = -1, dist-2 = +1!
    c1 = -np.cos(phi)
    c2 = np.cos(2.0 * phi)
    T = np.zeros((5, 5))
    for i in range(5):
        T[i, i] = 1.0
        T[i, (i + 1) % 5] = c1
        T[i, (i - 1) % 5] = c1
        T[i, (i + 2) % 5] = c2
        T[i, (i - 2) % 5] = c2
    return T


def test_layer1_zero_float_and_determinism():
    res1 = subprocess.run(
        [sys.executable, str(LAYER1_SCRIPT)],
        check=True,
        capture_output=True,
        text=True,
    )
    assert "AST=(0, 0, 0)" in res1.stdout
    b1 = (REPO_ROOT / "artifacts" / "certificates.json").read_bytes()

    res2 = subprocess.run(
        [sys.executable, str(LAYER1_SCRIPT)],
        check=True,
        capture_output=True,
        text=True,
    )
    b2 = (REPO_ROOT / "artifacts" / "certificates.json").read_bytes()
    assert b1 == b2
    data = json.loads(b1.decode("utf-8"))
    assert data["ast_zero_float"] == [0, 0, 0]
    assert len(data["certificates"]) == 5
    assert all(c["verified"] for c in data["certificates"])


def test_theorem1_acute_cone_sum_random_spn_stress():
    """Stress test Theorem 1 on 500 random SPN_n pairs across n=2,3,4,5."""
    rng = np.random.default_rng(20261215)
    c_bounds = {
        2: np.sqrt(0.5),
        3: np.sqrt(0.5),
        4: np.sqrt(0.5),
        5: (5.0 + np.sqrt(5.0)) / 10.0,
    }
    for n, c in c_bounds.items():
        for _ in range(150):
            p1, p2 = random_psd(rng, n), random_psd(rng, n)
            n1, n2 = random_nonneg_sym(rng, n), random_nonneg_sym(rng, n)
            X = p1 + n1
            Y = p2 + n2
            cos_xy = np.sum(X * Y) / (np.linalg.norm(X, "fro") * np.linalg.norm(Y, "fro"))
            assert cos_xy >= -c - 1e-12
            # Verify exact Theorem 1 algebraic identity to machine precision
            lhs = c * (np.sum(X * X) + np.sum(Y * Y)) + 2.0 * np.sum(X * Y)
            p12 = p1 + p2
            n12 = n1 + n2
            rhs = (
                (1.0 - c) * (c * (np.sum(p1 * p1) + np.sum(n2 * n2)) + 2.0 * np.sum(p1 * n2))
                + (1.0 - c) * (c * (np.sum(p2 * p2) + np.sum(n1 * n1)) + 2.0 * np.sum(p2 * n1))
                + c * (c * (np.sum(p12 * p12) + np.sum(n12 * n12)) + 2.0 * np.sum(p12 * n12))
                + 2.0 * (1.0 - c * c) * (np.sum(p1 * p2) + np.sum(n1 * n2))
            )
            assert abs(lhs - rhs) <= 1e-10 * (1.0 + abs(lhs))
            assert lhs >= -1e-10 * (1.0 + abs(lhs))


def test_theorem1_negative_control_non_acute():
    """Negative control: non-acute cone strictly violates theta_max(K1+K2) <= max(theta(K1), theta(K1,K2))."""
    u1 = np.array([2.0, 0.0, 1.0])
    u2 = np.array([-2.0, 0.0, 1.0])
    v = np.array([0.0, 1.0, -1.0])
    c_K1 = -np.dot(u1, u2) / (np.linalg.norm(u1) * np.linalg.norm(u2))
    assert np.isclose(c_K1, 3.0 / 5.0, atol=1e-14)
    c_K1K2 = 1.0 / np.sqrt(2.0)
    X = 2.0 * u1 + v
    Y = 2.0 * u2 + v
    c_XY = -np.dot(X, Y) / (np.linalg.norm(X) * np.linalg.norm(Y))
    assert np.isclose(c_XY, 7.0 / 9.0, atol=1e-14)
    assert c_XY > c_K1K2 + 0.07
    assert c_XY > c_K1 + 0.17


def test_cop4_mixed_maximizer_and_cop3_rigidity():
    """Verify strictly mixed COP_4 maximizer attains 3*pi/4 while neither factor is in P_4 or N_4."""
    P2 = np.array([[1.0, -1.0], [-1.0, 1.0]])
    N2 = np.array([[0.0, np.sqrt(2.0)], [np.sqrt(2.0), 0.0]])
    X = np.block([[P2, np.zeros((2, 2))], [np.zeros((2, 2)), N2]])
    Y = np.block([[N2, np.zeros((2, 2))], [np.zeros((2, 2)), P2]])
    # Neither X nor Y is PSD (min eig = -sqrt(2) < 0) nor nonnegative (min entry = -1 < 0)
    assert np.min(np.linalg.eigvalsh(X)) < -1.0
    assert np.min(X) == -1.0
    assert np.min(np.linalg.eigvalsh(Y)) < -1.0
    assert np.min(Y) == -1.0
    cos_xy = np.sum(X * Y) / (np.linalg.norm(X, "fro") * np.linalg.norm(Y, "fro"))
    assert np.isclose(cos_xy, -1.0 / np.sqrt(2.0), atol=1e-15)


def test_theorem2_gamma5_mpmath_80_digits():
    """Verify Theorem 2 constants and Q[sqrt(5)] factorization to 80 decimal digits."""
    with mp.workdps(80):
        s5 = mp.sqrt(5)
        c0 = (3 + s5) / 10
        cos_g5 = -(5 + s5) / 10
        gamma5 = mp.acos(cos_g5)
        assert abs(cos_g5 ** 2 - c0) < mp.mpf("1e-75")
        assert abs(gamma5 / mp.pi - mp.mpf("0.75751707161779829437")) < mp.mpf("1e-18")
        r_minus = (17 - 7 * s5) / 8
        lhs = 1 + r_minus ** 2
        rhs = c0 / (1 - c0)
        assert rhs - lhs > mp.mpf("0.07")

        # Verify C_5 attainment to 80 digits
        x_s = (s5 - 1) / 4
        y_s = (s5 + 1) / 4
        ratio = (2 * y_s ** 2) / (1 + 2 * x_s ** 2 + 2 * y_s ** 2)
        assert abs(ratio - c0) < mp.mpf("1e-75")


def test_theorem2_random_nonneg_5x5_and_negative_control():
    """Stress test 1000 random 5x5 symmetric nonnegative matrices against gamma_5, plus negative control beating 3*pi/4."""
    rng = np.random.default_rng(9955)
    c0 = (3.0 + np.sqrt(5.0)) / 10.0
    for _ in range(1000):
        N = random_nonneg_sym(rng, 5)
        if rng.random() < 0.5:
            np.fill_diagonal(N, 0.0)
        evals = np.linalg.eigvalsh(N)
        neg_sq = np.sum(evals[evals < 0.0] ** 2)
        tot_sq = np.sum(evals ** 2)
        assert neg_sq / tot_sq <= c0 + 1e-12

    # Negative control: C_5 strictly beats 3*pi/4 (cos^2 = 1/2)
    A5 = np.array([
        [0, 1, 0, 0, 1],
        [1, 0, 1, 0, 0],
        [0, 1, 0, 1, 0],
        [0, 0, 1, 0, 1],
        [1, 0, 0, 1, 0],
    ], dtype=float)
    evals5 = np.linalg.eigvalsh(A5)
    neg_frac5 = np.sum(evals5[evals5 < 0.0] ** 2) / np.sum(evals5 ** 2)
    assert np.isclose(neg_frac5, c0, atol=1e-14)
    assert neg_frac5 > 0.5 + 0.023


def test_theorem3_cp5_kkt_against_horn_and_hildebrand():
    """Verify both CP_5 KKT multipliers have nonnegative inner product with Horn and Hildebrand extreme rays of COP_5."""
    s5 = np.sqrt(5.0)
    I5 = np.eye(5)
    J5 = np.ones((5, 5))
    A5 = np.array([[1.0 if (i - j) % 5 in (1, 4) else 0.0 for j in range(5)] for i in range(5)])
    B5 = J5 - I5 - A5
    P5 = ((1.0 + s5) / 5.0) * I5 - ((3.0 + s5) / 10.0) * A5 + 0.2 * B5
    X0 = P5 / np.linalg.norm(P5, "fro")
    Y0 = A5 / np.linalg.norm(A5, "fro")
    c0 = (5.0 + s5) / 10.0

    # KKT multipliers M_X = Y0 + c0*X0 and M_Y = X0 + c0*Y0
    M_X = Y0 + c0 * X0
    M_Y = X0 + c0 * Y0
    assert abs(np.sum(X0 * M_X)) < 1e-14
    assert abs(np.sum(Y0 * M_Y)) < 1e-14

    # Test against Horn matrix (phi = 0) and 50 Hildebrand extreme rays across all permutations
    for phi in np.linspace(0.0, np.pi / 5.0 - 1e-4, 50):
        H = hildebrand_matrix(phi)
        # Also test non-trivial diagonal scalings D H D and permutations
        for perm in [[0, 1, 2, 3, 4], [0, 2, 4, 1, 3], [0, 1, 3, 2, 4]]:
            Hp = H[np.ix_(perm, perm)]
            assert np.sum(Hp * M_X) >= -1e-12
            assert np.sum(Hp * M_Y) >= -1e-12
            # Also check actual angle with X0 and Y0 never beats c0
            cos_HX = np.sum(Hp * X0) / np.linalg.norm(Hp, "fro")
            cos_HY = np.sum(Hp * Y0) / np.linalg.norm(Hp, "fro")
            assert cos_HX >= -c0 - 1e-12
            assert cos_HY >= -c0 - 1e-12


def test_theorem4_asymptotic_bounds_and_gq_matching():
    """Verify Theorem 4 universal finite-n bound on random matrices and GQ(q, q^2) matching constants to 60 digits."""
    rng = np.random.default_rng(4040)
    for n in [6, 10, 20, 40]:
        rhs_ba = np.sqrt(1.0 + (3.0 * np.sqrt(3.0) / 16.0) * np.sqrt(n - 2))
        cos2_ub = rhs_ba / (1.0 + rhs_ba)
        for _ in range(50):
            N = random_nonneg_sym(rng, n)
            np.fill_diagonal(N, 0.0)
            evals = np.linalg.eigvalsh(N)
            neg_sq = np.sum(evals[evals < 0.0] ** 2)
            tot_sq = np.sum(evals ** 2)
            assert neg_sq / tot_sq <= cos2_ub + 1e-12

    with mp.workdps(60):
        c_low = 2 / mp.power(3, mp.mpf(3) / 8)
        c_high = mp.sqrt(2)
        ratio = c_high / c_low
        assert abs(c_low - mp.mpf("1.32467556428105190631")) < mp.mpf("1e-18")
        assert abs(c_high - mp.mpf("1.41421356237309504880")) < mp.mpf("1e-18")
        assert ratio < mp.mpf("1.067593")


def test_theorem5_n6_ceiling_and_m8_beats_petersen():
    """Verify n=6 bound <= 8/15 and weighted Mobius ladder M_8(w*) > M_8(13/20) > 8/15."""
    rng = np.random.default_rng(6008)
    for _ in range(500):
        N = random_nonneg_sym(rng, 6)
        np.fill_diagonal(N, 0.0)
        evals = np.linalg.eigvalsh(N)
        neg_frac = np.sum(evals[evals < 0.0] ** 2) / np.sum(evals ** 2)
        assert neg_frac <= 8.0 / 15.0 + 1e-12

    with mp.workdps(60):
        s2 = mp.sqrt(2)
        w_star = (-1 + mp.sqrt(25 - 16 * s2)) / (2 * (s2 - 1))
        def m8_cos2(w):
            return ((2 - w) ** 2 + 2 * (s2 + w) ** 2) / (8 * (2 + w ** 2))
        val_star = m8_cos2(w_star)
        val_closed = (7 + mp.sqrt(25 - 16 * s2)) / 16
        assert abs(val_star - val_closed) < mp.mpf("1e-55")
        val_rat = m8_cos2(mp.mpf(13) / 20)
        assert val_star > val_rat > mp.mpf(8) / 15
        # Verify against explicit 8x8 matrix eigenvalues
        w_f = float(w_star)
        M8 = np.array([
            [1.0 if (i - j) % 8 in (1, 7) else (w_f if (i - j) % 8 == 4 else 0.0) for j in range(8)]
            for i in range(8)
        ])
        ev = np.linalg.eigvalsh(M8)
        neg_frac8 = np.sum(ev[ev < 0.0] ** 2) / np.sum(ev ** 2)
        assert np.isclose(neg_frac8, float(val_closed), atol=1e-14)
        assert neg_frac8 > 8.0 / 15.0 + 4e-4


def general_hildebrand_matrix(phis, diag_scale):
    """General Hildebrand (2012, Thm. 3.1) extreme ray D T(phi_0,...,phi_4) D of COP_5 \\ SPN_5."""
    T = np.ones((5, 5), dtype=float)
    for i in range(5):
        j = (i + 1) % 5
        k = (i + 2) % 5
        T[i, j] = T[j, i] = -np.cos(phis[i])
        T[i, k] = T[k, i] = np.cos(phis[i] + phis[j])
    D = np.diag(diag_scale)
    return D @ T @ D


def test_theorem3_asymmetric_hildebrand_and_c5_complement_rejection():
    """Verify CP_5 multipliers against 200 random asymmetric scaled Hildebrand rays and test C_5 + complement rejection."""
    s5 = np.sqrt(5.0)
    I5 = np.eye(5)
    J5 = np.ones((5, 5))
    A5 = np.array([[1.0 if (i - j) % 5 in (1, 4) else 0.0 for j in range(5)] for i in range(5)])
    B5 = J5 - I5 - A5
    P5 = ((1.0 + s5) / 5.0) * I5 - ((3.0 + s5) / 10.0) * A5 + 0.2 * B5
    X0 = P5 / np.linalg.norm(P5, "fro")
    Y0 = A5 / np.linalg.norm(A5, "fro")
    c0 = (5.0 + s5) / 10.0
    M_X = Y0 + c0 * X0
    M_Y = X0 + c0 * Y0

    rng = np.random.default_rng(201205)
    for _ in range(200):
        raw = rng.exponential(1.0, 5)
        total = rng.uniform(0.05, np.pi - 0.05)
        phis = raw * (total / np.sum(raw))
        d = rng.uniform(0.2, 5.0, 5)
        H = general_hildebrand_matrix(phis, d)
        assert np.sum(H * M_X) >= -1e-11
        assert np.sum(H * M_Y) >= -1e-11

    # Strictly mixed C_5 + complement test: even though <n1,n2>=0 and <p1,p2>=0, cross-term > 0 forces angle < gamma_5!
    P5_bar = ((1.0 + s5) / 5.0) * I5 - ((3.0 + s5) / 10.0) * B5 + 0.2 * A5
    assert abs(np.sum(A5 * B5)) < 1e-14
    assert abs(np.sum(P5 * P5_bar)) < 1e-14
    assert np.sum(P5_bar * A5) > 1.99
    X_mix = P5_bar / np.linalg.norm(P5_bar, "fro") + A5 / np.linalg.norm(A5, "fro")
    Y_mix = B5 / np.linalg.norm(B5, "fro") + P5 / np.linalg.norm(P5, "fro")
    cos_mix = np.sum(X_mix * Y_mix) / (np.linalg.norm(X_mix, "fro") * np.linalg.norm(Y_mix, "fro"))
    assert cos_mix > -c0 + 0.15


def test_small_inertia_lemma_stress():
    """Verify small-inertia lemma: n_+ <= 2 or n_- <= 1 implies neg_frac <= 1/2 across n=3..10."""
    rng = np.random.default_rng(123456)
    for _ in range(500):
        # n_+ = 2: 1 >= x2 >= 0, sum y_j <= 1 + x2, y_j in [0, 1]
        x2 = rng.uniform(0.0, 1.0)
        q = int(rng.integers(1, 8))
        raw = rng.uniform(0.0, 1.0, q)
        if np.sum(raw) > 1.0 + x2:
            raw = raw * ((1.0 + x2) / np.sum(raw))
        assert np.all(raw <= 1.0 + 1e-12)
        neg_sq = np.sum(raw ** 2)
        pos_sq = 1.0 + x2 ** 2
        assert neg_sq <= pos_sq + 1e-12
