import CopositiveAngles.OrdFieldCore

/-!
# Theorems 4 & 5: Universal Finite-n n^(-1/8) Cubic Spectral Bound, Generalized Quadrangle
# Matching Identity, Exact Rational n=6 Bound cos^2 <= 8/15, and Weighted Mobius Ladder M_8
# Strictly Separating gamma_6 < gamma_8 (Pure Init, Lean 4.36.0)
-/

namespace CopositiveAngles

section Theorems4And5
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]

/-- Sum of `x_i - x_i^2` over a list. -/
def listSumXMinusX2 : List α → α
  | [] => 0
  | x :: xs => (x - x ^ 2) + listSumXMinusX2 xs

/-- Sum of `x_i^2 * (1 - x_i)` over a list (= `S_2 - S_3`). -/
def listSumR : List α → α
  | [] => 0
  | x :: xs => x ^ 2 * (1 - x) + listSumR xs

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
theorem listSumXMinusX2_eq (xs : List α) :
    listSumXMinusX2 xs = listSum xs - listSumSq xs := by
  induction xs with
  | nil => simp [listSumXMinusX2, listSum, listSumSq]; grind
  | cons a t ih => simp [listSumXMinusX2, listSum, listSumSq, ih]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
theorem listSumR_eq (xs : List α) :
    listSumR xs = listSumSq xs - listSumCube xs := by
  induction xs with
  | nil => simp [listSumR, listSumSq, listSumCube]; grind
  | cons a t ih => simp [listSumR, listSumSq, listSumCube, ih]; grind

theorem listSumR_nonneg {xs : List α} (h0 : ∀ x ∈ xs, (0 : α) ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    (0 : α) ≤ listSumR xs := by
  induction xs with
  | nil => simp [listSumR]
  | cons a t ih =>
    have ha0 : (0 : α) ≤ a := h0 a (by simp)
    have ha1 : a ≤ 1 := h1 a (by simp)
    have ha2 : (0 : α) ≤ a ^ 2 := sq_nonneg a
    have hterm := mul_nonneg_of_nonneg ha2 (by grind : (0 : α) ≤ 1 - a)
    have ht := ih (fun x hx => h0 x (by simp [hx])) (fun x hx => h1 x (by simp [hx]))
    simp [listSumR]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
theorem listSum_map_x_minus_x2 (xs : List α) :
    listSum (xs.map (fun x => x - x ^ 2)) = listSumXMinusX2 xs := by
  induction xs with
  | nil => simp [listSum, listSumXMinusX2]
  | cons a t ih => simp [listSum, listSumXMinusX2, ih]

theorem listSumSq_map_x_minus_x2_le {xs : List α}
    (h0 : ∀ x ∈ xs, (0 : α) ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    listSumSq (xs.map (fun x => x - x ^ 2)) ≤ listSumR xs := by
  induction xs with
  | nil => simp [listSumSq, listSumR]
  | cons a t ih =>
    have ha0 : (0 : α) ≤ a := h0 a (by simp)
    have ha1 : a ≤ 1 := h1 a (by simp)
    have hpt : (a - a ^ 2) ^ 2 ≤ a ^ 2 * (1 - a) := by
      have ha3 : (0 : α) ≤ a ^ 3 := by
        have := mul_nonneg_of_nonneg ha0 (sq_nonneg a); grind
      have hp := mul_nonneg_of_nonneg ha3 (by grind : (0 : α) ≤ 1 - a)
      grind
    have ht := ih (fun x hx => h0 x (by simp [hx])) (fun x hx => h1 x (by simp [hx]))
    simp [listSumSq, listSumR]; grind

/-- Key square-free Cauchy-Schwarz bound for Theorem 4:
    For ANY finite list `xs` in `[0, 1]` of length `p`,
    `(S_1 - S_2)^2 <= p * (S_2 - S_3)`. -/
theorem list_S1_minus_S2_sq_bound {xs : List α}
    (h0 : ∀ x ∈ xs, (0 : α) ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    (listSum xs - listSumSq xs) ^ 2 ≤ listNatCast xs.length * (listSumSq xs - listSumCube xs) := by
  rw [← listSumXMinusX2_eq, ← listSumR_eq]
  have hcs := list_cauchy_schwarz_ones (xs.map (fun x => x - x ^ 2))
  have hlen : (xs.map (fun x => x - x ^ 2)).length = xs.length := by simp
  rw [hlen, listSum_map_x_minus_x2] at hcs
  have hsq_le := listSumSq_map_x_minus_x2_le h0 h1
  have hm := mul_le_mul_nonneg_left hsq_le (listNatCast_nonneg xs.length)
  grind

/-- Main Theorem 4 (Zero-Square-Root Universal Finite-n Polynomial Inequality):
    For ALL finite lists `xs` (length `p = n_+ - 1`), `ys` (length `n_-`) in `[0, 1]`
    satisfying `Tr_1 = 1 + S_1 - Q_1 >= 0` and `Tr_3 = 1 + S_3 - Q_3 >= 0`,
    let `A = 1 + S_2` and `B = Q_2`. Whenever `B >= A`,
      `256 * (B^2 - A^2)^2 <= 27 * p * A^4`.
    Taking square roots immediately gives `B/A <= sqrt(1 + (3*sqrt(3)/16)*sqrt(n - 2))`
    and `liminf_{n -> infty} n^(1/8) * (pi - gamma_n) >= 2 / 3^(3/8) = 1.32467556...`! -/
theorem universal_finite_n_cubic_bound {xs ys : List α}
    (hx0 : ∀ x ∈ xs, (0 : α) ≤ x) (hx1 : ∀ x ∈ xs, x ≤ 1)
    (hy0 : ∀ y ∈ ys, (0 : α) ≤ y)
    (htr1 : listSum ys ≤ 1 + listSum xs)
    (htr3 : listSumCube ys ≤ 1 + listSumCube xs)
    (hBA : 1 + listSumSq xs ≤ listSumSq ys) :
    let A := 1 + listSumSq xs
    let B := listSumSq ys
    256 * (B ^ 2 - A ^ 2) ^ 2 ≤ 27 * listNatCast xs.length * A ^ 4 := by
  let S1 := listSum xs
  let S2 := listSumSq xs
  let S3 := listSumCube xs
  let Q1 := listSum ys
  let Q2 := listSumSq ys
  let Q3 := listSumCube ys
  let A := 1 + S2
  let B := Q2
  let U := 1 + S3
  let R := S2 - S3
  have hQ1_nn : (0 : α) ≤ Q1 := listSum_nonneg hy0
  have hQ3_nn : (0 : α) ≤ Q3 := listSumCube_nonneg hy0
  have hS1_nn : (0 : α) ≤ S1 := listSum_nonneg hx0
  have hS2_nn : (0 : α) ≤ S2 := listSumSq_nonneg xs
  have hS3_nn : (0 : α) ≤ S3 := listSumCube_nonneg hx0
  have hS3_le_S2 : S3 ≤ S2 := listSumCube_le_listSumSq hx0 hx1
  have hR_nn : (0 : α) ≤ R := by grind
  have hU_ge1 : (1 : α) ≤ U := by grind
  have hA_pos : (0 : α) < A := by grind
  -- 1) Cauchy-Schwarz on ys: B^2 <= Q1 * Q3 <= (1 + S1) * (1 + S3)
  have hcs_y : B ^ 2 ≤ Q1 * Q3 := list_cauchy_schwarz_1_2_3 hy0
  have hQ1Q3 : Q1 * Q3 ≤ (1 + S1) * U := by
    have h1 := mul_le_mul_nonneg_right htr1 hQ3_nn
    have h2 := mul_le_mul_nonneg_left htr3 (by grind : (0 : α) ≤ 1 + S1)
    grind
  -- 2) Split 1 + S1 = A + (S1 - S2):
  --    B^2 - A^2 <= (1 + S1)*U - A^2 = A*(U - A) + (S1 - S2)*U <= (S1 - S2)*U (since U <= A!)
  have hB2_sub : B ^ 2 - A ^ 2 ≤ (S1 - S2) * U := by
    have hU_le_A : U ≤ A := by grind
    have hAU : A * (U - A) ≤ 0 := by
      have hm := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ A) (by grind : (0 : α) ≤ A - U)
      grind
    grind
  -- 3) Since B >= A > 0, B^2 - A^2 >= 0, so squaring gives (B^2 - A^2)^2 <= (S1 - S2)^2 * U^2
  have hB2_nn : (0 : α) ≤ B ^ 2 - A ^ 2 := by
    have hm := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ B - A) (by grind : (0 : α) ≤ B + A)
    grind
  have hsq_step : (B ^ 2 - A ^ 2) ^ 2 ≤ (S1 - S2) ^ 2 * U ^ 2 := by
    have h1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (S1 - S2) * U - (B ^ 2 - A ^ 2))
      (by grind : (0 : α) ≤ (S1 - S2) * U + (B ^ 2 - A ^ 2))
    grind
  -- 4) Use (S1 - S2)^2 <= p * R and U^2 <= U^3 (since U >= 1!):
  have hS12_sq : (S1 - S2) ^ 2 ≤ listNatCast xs.length * R :=
    list_S1_minus_S2_sq_bound hx0 hx1
  have hU2_le_U3 : U ^ 2 ≤ U ^ 3 := by
    have hm := mul_nonneg_of_nonneg (sq_nonneg U) (by grind : (0 : α) ≤ U - 1)
    grind
  have hstep4 : (S1 - S2) ^ 2 * U ^ 2 ≤ listNatCast xs.length * R * U ^ 3 := by
    have h1 := mul_le_mul_nonneg_right hS12_sq (sq_nonneg U)
    have h2 := mul_le_mul_nonneg_left hU2_le_U3 (mul_nonneg_of_nonneg (listNatCast_nonneg xs.length) hR_nn)
    grind
  -- 5) Weighted AM-GM (3/4, 1/4): 256 * U^3 * R <= 27 * (U + R)^4 = 27 * A^4!
  have hamgm : 256 * U ^ 3 * R ≤ 27 * (U + R) ^ 4 :=
    weighted_am_gm_3_1 (by grind : (0 : α) ≤ U) hR_nn
  have hUR : U + R = A := by grind
  rw [hUR] at hamgm
  have hfinal := mul_le_mul_nonneg_left hamgm (listNatCast_nonneg xs.length)
  grind

/-- Exact algebraic parameter identity for Goldberg-Shaked-Monderer's GQ(q, q^2) construction. -/
theorem gq_q_q2_identity {q : α} (hq : (0 : α) < q) :
    let n := (q + 1) * (q ^ 3 + 1)
    let k := q * (q ^ 2 + 1)
    let m_tau := q ^ 2 * (q ^ 3 + 1) / (q + q ^ 2)
    let tau := -(q ^ 2 + 1)
    m_tau * tau ^ 2 / (n * k) = (q ^ 2 + 1) / (q + 1) ^ 2 ∧
    1 - (q ^ 2 + 1) / (q + 1) ^ 2 = (2 * q) / (q + 1) ^ 2 := by
  have hq1_pos : (0 : α) < q + 1 := by grind
  have hq2p_pos : (0 : α) < q ^ 2 + 1 := by have := sq_nonneg q; grind
  have hq3_pos : (0 : α) < q ^ 3 + 1 := by
    have hq2 := mul_pos_of_pos hq hq
    have hq3p := mul_pos_of_pos hq2 hq
    grind
  have hqq2_pos : (0 : α) < q + q ^ 2 := by have := mul_pos_of_pos hq hq; grind
  have hnk_pos : (0 : α) < ((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1)) :=
    mul_pos_of_pos (mul_pos_of_pos hq1_pos hq3_pos) (mul_pos_of_pos hq hq2p_pos)
  have hq1sq_pos : (0 : α) < (q + 1) ^ 2 := sq_pos_of_ne_zero (by grind)
  let A := q ^ 2 * (q ^ 3 + 1) / (q + q ^ 2)
  let B := A * (-(q ^ 2 + 1)) ^ 2 / (((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1)))
  let C := (q ^ 2 + 1) / (q + 1) ^ 2
  let D := (2 * q) / (q + 1) ^ 2
  have hA : A * (q + q ^ 2) = q ^ 2 * (q ^ 3 + 1) := div_mul_cancel_of_ne_zero (by grind)
  have hB : B * (((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1))) = A * (-(q ^ 2 + 1)) ^ 2 :=
    div_mul_cancel_of_ne_zero (by grind)
  have hC : C * (q + 1) ^ 2 = q ^ 2 + 1 := div_mul_cancel_of_ne_zero (by grind)
  have hD : D * (q + 1) ^ 2 = 2 * q := div_mul_cancel_of_ne_zero (by grind)
  constructor
  · have hP : (0 : α) < (((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1))) * (q + 1) ^ 2 * (q + q ^ 2) :=
      mul_pos_of_pos (mul_pos_of_pos hnk_pos hq1sq_pos) hqq2_pos
    have hz : ((((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1))) * (q + 1) ^ 2 * (q + q ^ 2)) * (B - C) = 0 := by
      have h1 : ((((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1))) * (q + 1) ^ 2 * (q + q ^ 2)) * B =
          (B * (((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1)))) * (q + q ^ 2) * (q + 1) ^ 2 := by grind
      rw [hB] at h1
      have h2 : (A * (-(q ^ 2 + 1)) ^ 2) * (q + q ^ 2) * (q + 1) ^ 2 =
          (A * (q + q ^ 2)) * (-(q ^ 2 + 1)) ^ 2 * (q + 1) ^ 2 := by grind
      rw [hA] at h2
      have h3 : ((((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1))) * (q + 1) ^ 2 * (q + q ^ 2)) * C =
          (C * (q + 1) ^ 2) * (((q + 1) * (q ^ 3 + 1)) * (q * (q ^ 2 + 1))) * (q + q ^ 2) := by grind
      rw [hC] at h3
      grind
    have hBC := eq_zero_of_mul_eq_zero_left hP hz
    grind
  · have hz : (q + 1) ^ 2 * (1 - C - D) = 0 := by
      have h1 : (q + 1) ^ 2 * (1 - C - D) = (q + 1) ^ 2 - C * (q + 1) ^ 2 - D * (q + 1) ^ 2 := by grind
      rw [hC, hD] at h1
      grind
    have hCD := eq_zero_of_mul_eq_zero_left hq1sq_pos hz
    grind

/-- Theorem 5a (n = 6, signature (4, 2)): exact rational cubic duality proving `cos^2 <= 8/15`
    with ZERO case splits! -/
theorem gamma6_exact_8_15_sig_4_2 {x2 x3 x4 y1 y2 : α}
    (hx2_1 : x2 ≤ 1) (hx3_1 : x3 ≤ 1) (hx4_1 : x4 ≤ 1)
    (hy1_0 : (0 : α) ≤ y1) (hy2_0 : (0 : α) ≤ y2)
    (htr1 : (0 : α) ≤ 1 + x2 + x3 + x4 - y1 - y2)
    (htr3 : (0 : α) ≤ 1 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 - y1 ^ 3 - y2 ^ 3) :
    ((7 : α) / 15) * (y1 ^ 2 + y2 ^ 2) ≤ ((8 : α) / 15) * (1 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
  have hid : ((8 : α) / 15) * (1 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) - ((7 : α) / 15) * (y1 ^ 2 + y2 ^ 2) =
      ((8 : α) / 45) * (1 + x2 + x3 + x4 - y1 - y2) +
      ((8 : α) / 27) * (1 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 - y1 ^ 3 - y2 ^ 3) +
      ((8 : α) / 3375) * (7 - 5 * x2) * (5 * x2 - 1) ^ 2 +
      ((8 : α) / 3375) * (7 - 5 * x3) * (5 * x3 - 1) ^ 2 +
      ((8 : α) / 3375) * (7 - 5 * x4) * (5 * x4 - 1) ^ 2 +
      ((1 : α) / 3375) * (40 * y1 + 1) * (5 * y1 - 4) ^ 2 +
      ((1 : α) / 3375) * (40 * y2 + 1) * (5 * y2 - 4) ^ 2 := by
    grind
  have t1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 45) htr1
  have t2 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 27) htr3
  have t3 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 3375) (by grind : (0 : α) ≤ 7 - 5 * x2)) (sq_nonneg (5 * x2 - 1))
  have t4 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 3375) (by grind : (0 : α) ≤ 7 - 5 * x3)) (sq_nonneg (5 * x3 - 1))
  have t5 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 3375) (by grind : (0 : α) ≤ 7 - 5 * x4)) (sq_nonneg (5 * x4 - 1))
  have t6 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (1 : α) / 3375) (by grind : (0 : α) ≤ 40 * y1 + 1)) (sq_nonneg (5 * y1 - 4))
  have t7 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (1 : α) / 3375) (by grind : (0 : α) ≤ 40 * y2 + 1)) (sq_nonneg (5 * y2 - 4))
  grind

/-- Theorem 5a (n = 6, signature (3, 3)): exact rational cubic duality proving `cos^2 < 8/15`
    with strict slack `8/675` and ZERO case splits! -/
theorem gamma6_exact_8_15_sig_3_3 {x2 x3 y1 y2 y3 : α}
    (hx2_1 : x2 ≤ 1) (hx3_1 : x3 ≤ 1)
    (hy1_0 : (0 : α) ≤ y1) (hy2_0 : (0 : α) ≤ y2) (hy3_0 : (0 : α) ≤ y3)
    (htr1 : (0 : α) ≤ 1 + x2 + x3 - y1 - y2 - y3)
    (htr3 : (0 : α) ≤ 1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3 - y3 ^ 3) :
    ((7 : α) / 15) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) + (8 : α) / 675 ≤
      ((8 : α) / 15) * (1 + x2 ^ 2 + x3 ^ 2) := by
  have hid : ((8 : α) / 15) * (1 + x2 ^ 2 + x3 ^ 2) - ((7 : α) / 15) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (8 : α) / 675 =
      ((8 : α) / 45) * (1 + x2 + x3 - y1 - y2 - y3) +
      ((8 : α) / 27) * (1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3 - y3 ^ 3) +
      ((8 : α) / 3375) * (7 - 5 * x2) * (5 * x2 - 1) ^ 2 +
      ((8 : α) / 3375) * (7 - 5 * x3) * (5 * x3 - 1) ^ 2 +
      ((1 : α) / 3375) * (40 * y1 + 1) * (5 * y1 - 4) ^ 2 +
      ((1 : α) / 3375) * (40 * y2 + 1) * (5 * y2 - 4) ^ 2 +
      ((1 : α) / 3375) * (40 * y3 + 1) * (5 * y3 - 4) ^ 2 := by
    grind
  have t1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 45) htr1
  have t2 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 27) htr3
  have t3 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 3375) (by grind : (0 : α) ≤ 7 - 5 * x2)) (sq_nonneg (5 * x2 - 1))
  have t4 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (8 : α) / 3375) (by grind : (0 : α) ≤ 7 - 5 * x3)) (sq_nonneg (5 * x3 - 1))
  have t5 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (1 : α) / 3375) (by grind : (0 : α) ≤ 40 * y1 + 1)) (sq_nonneg (5 * y1 - 4))
  have t6 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (1 : α) / 3375) (by grind : (0 : α) ≤ 40 * y2 + 1)) (sq_nonneg (5 * y2 - 4))
  have t7 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (1 : α) / 3375) (by grind : (0 : α) ≤ 40 * y3 + 1)) (sq_nonneg (5 * y3 - 4))
  grind

/-- Theorem 5b: Weighted Mobius ladder `M_8(w) = A(C_8) + w * M_4` at rational weight `w = 13/20`
    explicitly verified via 3 pairwise-orthogonal negative eigenvectors in `Q[sqrt(2)]^8`,
    proving `cos^2(gamma_8) >= 889/2584 + 130*sqrt(2)/969 > 8/15 >= cos^2(gamma_6)`! -/
def sum8 (f : Fin 8 → α) : α :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩

def M8_mat (w : α) : Fin 8 → Fin 8 → α := fun i j =>
  let d := (i.val + 8 - j.val) % 8
  if d = 1 ∨ d = 7 then 1
  else if d = 4 then w
  else 0

def v4_m8 : Fin 8 → α := fun i => if i.val % 2 = 0 then 1 else -1
def v3c_m8 (s2 : α) : Fin 8 → α := fun i =>
  match i.val with
  | 0 => 2 | 1 => -s2 | 2 => 0 | 3 => s2 | 4 => -2 | 5 => s2 | 6 => 0 | _ => -s2
def v3s_m8 (s2 : α) : Fin 8 → α := fun i =>
  match i.val with
  | 0 => 0 | 1 => s2 | 2 => -2 | 3 => s2 | 4 => 0 | 5 => -s2 | 6 => 2 | _ => -s2

theorem mobius_ladder_m8_eigenvectors_and_separation {s2 : α} (hs2_pos : (0 : α) < s2) (hs2 : s2 ^ 2 = 2) :
    let w : α := (13 : α) / 20
    (∀ i : Fin 8, sum8 (fun j => M8_mat w i j * v4_m8 j) = -(2 - w) * v4_m8 i) ∧
    (∀ i : Fin 8, sum8 (fun j => M8_mat w i j * v3c_m8 s2 j) = -(s2 + w) * v3c_m8 s2 i) ∧
    (∀ i : Fin 8, sum8 (fun j => M8_mat w i j * v3s_m8 s2 j) = -(s2 + w) * v3s_m8 s2 i) ∧
    sum8 (fun i => v4_m8 i * v3c_m8 s2 i) = 0 ∧
    sum8 (fun i => v4_m8 i * v3s_m8 s2 i) = 0 ∧
    sum8 (fun i => v3c_m8 s2 i * v3s_m8 s2 i) = 0 ∧
    sum8 (fun i => sum8 (fun j => (M8_mat w i j) ^ 2)) = 8 * (2 + w ^ 2) ∧
    ((8 : α) / 15) * (8 * (2 + w ^ 2)) < (2 - w) ^ 2 + 2 * (s2 + w) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply forall_fin8 <;> (simp [sum8, M8_mat, v4_m8]; grind)
  · apply forall_fin8 <;> (simp [sum8, M8_mat, v3c_m8]; grind)
  · apply forall_fin8 <;> (simp [sum8, M8_mat, v3s_m8]; grind)
  · simp [sum8, v4_m8, v3c_m8]; grind
  · simp [sum8, v4_m8, v3s_m8]; grind
  · simp [sum8, v3c_m8, v3s_m8]; grind
  · simp [sum8, M8_mat]; grind
  · -- Prove (8/15)*(8*(2 + (13/20)^2)) < (2 - 13/20)^2 + 2*(s2 + 13/20)^2
    -- Reduces to 7337 < 5200 * s2 (since 7337^2 = 53831569 < 54080000 = 2 * 5200^2)!
    have h5200 : (7337 : α) < 5200 * s2 := by
      cases Std.IsLinearOrder.le_total (5200 * s2) 7337 with
      | inl h =>
        have hm := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ 5200 * s2)
        have hm2 := mul_le_mul_nonneg_left h (by grind : (0 : α) ≤ (7337 : α))
        grind
      | inr h =>
        by_cases heq : 5200 * s2 = 7337
        · grind
        · grind
    grind

end Theorems4And5
end CopositiveAngles
