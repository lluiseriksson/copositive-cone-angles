# Maximal Angles of Acute Cone Sums, Exact Values for $\mathcal{COP}_4$ and $\mathcal{P}_5+\mathcal{N}_5$, and the Exact $n^{-1/8}$ Asymptotic Order

[![CI](https://github.com/lluiseriksson/copositive-cone-angles/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/copositive-cone-angles/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete self-contained proof, zero-float algebraic certificates, high-precision test suite, and standalone Pure-Init Lean 4.36.0 formalization resolving open problems of Hiriart-Urruty and Seeger (2010), Goldberg and Shaked-Monderer (2014), and Berman, Duer, and Shaked-Monderer (2015) on maximal angles of acute cone sums, $\mathcal{SPN}_n = \mathcal{P}_n + \mathcal{N}_n$, and $\mathcal{COP}_n$.

## Main Results

1. **Universal Acute-Cone Sum Angle Theorem (Theorem 2.1, Corollary 2.3):** For any two nonzero acute convex cones $K_1, K_2$ in any real inner-product space with maximal cross-cone cosine $c \in [0, 1)$ (supremal cross-cone angle at least $\pi/2$), $\theta_{\max}(K_1 + K_2) = \arccos(-c)$, proved by a single exact quadratic identity with a complete equality characterization and a sharp 3D non-acute counterexample.
   - Resolves the second question in Section 7 of Goldberg and Shaked-Monderer (2014) (and Section 3.3 of Berman, Duer, and Shaked-Monderer (2015)) for all $n \ge 2$: $\theta_{\max}(\mathcal{P}_n + \mathcal{N}_n) = \gamma_n$.
   - Determines $\theta_{\max}(\mathcal{COP}_4) = \frac{3\pi}{4}$, recovers Gourion's $\theta_{\max}(\mathcal{COP}_3) = \frac{3\pi}{4}$ with pure-pair rigidity in a few lines, and identifies $n = 4$ as the smallest dimension in which strictly mixed antipodal pairs $(P_2 \oplus \widetilde{N}_2, \widetilde{N}_2 \oplus P_2)$ (with $\norm{P_2} = \norm{\widetilde{N}_2} = 2$) appear.
2. **Exact Value and Matrix Rigidity at $n = 5$ (Theorem 3.2, Corollary 3.3):** Via a $\mathbb{Q}[\sqrt{5}]$ cubic trace-duality certificate bypassing SNIEP non-convexity,
   $$\gamma_5 = \theta_{\max}(\mathcal{P}_5 + \mathcal{N}_5) = \arccos\!\left(-\frac{5 + \sqrt{5}}{10}\right) \approx 0.75751707\,\pi,$$
   attained uniquely up to scaling, permutation, and swapping by $(P_{C_5}, A(C_5))$, with no strictly mixed maximizers in $\mathcal{P}_5 + \mathcal{N}_5$.
3. **$\mathcal{CP}_5$-Certified Global Nash Equilibrium in $\mathcal{COP}_5$ (Theorem 4.1):** Explicit algebraic nonnegative rank-one factorizations of both KKT multipliers prove $X_0 + c_0^{\mathrm{cos}} Y_0 \in \mathcal{CP}_5$ and $Y_0 + c_0^{\mathrm{cos}} X_0 \in \mathcal{CP}_5$, establishing $\angle(A(C_5), \mathcal{COP}_5) = \angle(P_{C_5}, \mathcal{COP}_5) = \gamma_5$ with unique best responses in $\mathcal{COP}_5$.
4. **Exact $n^{-1/8}$ Asymptotic Convergence Rate (Theorem 5.1):** Universal finite-$n$ bound $1 - \cos^2 \gamma_n \ge \bigl(1 + \sqrt{1 + \frac{3\sqrt{3}}{16}\sqrt{n-2}}\bigr)^{-1}$ matching generalized quadrangles $GQ(q, q^2)$ in exponent:
   $$\frac{2}{3^{3/8}} \le \liminf_{n \to \infty} n^{1/8}(\pi - \gamma_n) \le \limsup_{n \to \infty} n^{1/8}(\pi - \gamma_n) \le \sqrt{2}$$
   (constant ratio $3^{3/8}/\sqrt{2} \approx 1.0676$).
5. **Exact $n = 6$ Ceiling and Weighted Mobius Ladder $M_8$ (Theorem 6.1):** Case-free rational cubic duality proves $\cos^2 \gamma_6 \le 8/15$, while the weighted Mobius ladder $M_8(w_*) = A(C_8) + w_* R_8$ achieves $\cos^2 \gamma_8 \ge (7 + \sqrt{25 - 16\sqrt{2}})/16 \approx 0.533770 > 8/15$ (already beaten at $w = 13/20$), strictly separating $\gamma_4 < \gamma_5 \le \gamma_6 < \gamma_8$.

## Verification Stack

- **Layer 1 (`python/verify_zero_float.py`):** Zero-float (`AST=(0,0,0)`) exact verifier over $\mathbb{Q}$, $\mathbb{Q}[\sqrt{5}]$, and $\mathbb{Q}[\sqrt{2}]$ emitting deterministic `artifacts/certificates.json`.
- **Layer 2 (`tests/test_copositive_angles.py`):** 11 `pytest -W error` tests with 60- to 80-digit `mpmath`, randomized $\mathcal{SPN}_n$ and asymmetric Hildebrand $\mathcal{COP}_5$ ray stress tests, and negative controls.
- **Layer 3 (`lean/CopositiveAngles/`):** Standalone Pure-Init Lean 4.36.0 formalization (`-DwarningAsError=true`, `0 sorry`, `0 native_decide`, 26 audited main theorems in `lean/AuditAxioms.lean`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Layer 4 (`paper/main.tex`, `paper/main.pdf`):** Complete self-contained LaTeX manuscript (0 warnings, 0 overfull boxes).

## Reproducing All Checks

```bash
python3 python/verify_zero_float.py
pytest -v -W error tests/test_copositive_angles.py
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License. See [LICENSE](LICENSE).
