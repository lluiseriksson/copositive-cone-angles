import CopositiveAngles.OrdFieldCore

/-!
# Theorem 2: Small-Inertia Lemma (All n >= 2), Exact Q[sqrt(5)] Cubic Trace Duality
# for gamma_5 = theta_max(SPN_5) = arccos(-(5+sqrt(5))/10), and C_5 Rigidity (Pure Init, Lean 4.36.0)
-/

namespace CopositiveAngles

section Theorem2
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]

/-- Small-inertia bound (Case A: n_- = 1): for any positive eigenvalues `1` and `xs` and
    a single negative eigenvalue `-y1` with `0 <= y1 <= 1`, `y1^2 <= 1 + sum x_i^2`,
    hence `cos^2 <= 1/2`. -/
theorem small_inertia_n_minus_one (xs : List α) {y1 : α} (hy0 : (0 : α) ≤ y1) (hy1 : y1 ≤ 1) :
    y1 ^ 2 ≤ 1 + listSumSq xs := by
  have hxs := listSumSq_nonneg xs
  have hy_le : y1 ^ 2 ≤ 1 := by
    have h1 := mul_nonneg_of_nonneg hy0 (by grind : (0 : α) ≤ 1 - y1)
    grind
  grind

/-- Helper: if every `y in ys` satisfies `0 <= y <= M`, then `listSumSq ys <= M * listSum ys`. -/
theorem listSumSq_le_max_mul_listSum {ys : List α} {M : α}
    (h0 : ∀ y ∈ ys, (0 : α) ≤ y) (hM : ∀ y ∈ ys, y ≤ M) :
    listSumSq ys ≤ M * listSum ys := by
  induction ys with
  | nil => simp [listSumSq, listSum]; grind
  | cons a t ih =>
    have ha0 : (0 : α) ≤ a := h0 a (by simp)
    have haM : a ≤ M := hM a (by simp)
    have ha_step : a ^ 2 ≤ M * a := by
      have hm := mul_nonneg_of_nonneg ha0 (by grind : (0 : α) ≤ M - a)
      grind
    have ht := ih (fun y hy => h0 y (by simp [hy])) (fun y hy => hM y (by simp [hy]))
    simp [listSumSq, listSum]; grind

/-- Small-inertia bound (Case B: n_+ <= 2): for any `x2 in [0, 1]` and arbitrary negative
    eigenvalue list `y1 :: ys` with `0 <= y_j <= y1 <= 1` and `y1 + sum ys <= 1 + x2`,
    we have `y1^2 + sum ys^2 <= 1 + x2^2`, hence `cos^2 <= 1/2`.
    Immediately recovers `gamma_2 = gamma_3 = gamma_4 = 3*pi/4`. -/
theorem small_inertia_n_plus_two {x2 y1 : α} (ys : List α)
    (hx0 : (0 : α) ≤ x2) (hx1 : x2 ≤ 1)
    (hy1_0 : (0 : α) ≤ y1) (hy1_1 : y1 ≤ 1)
    (hys0 : ∀ y ∈ ys, (0 : α) ≤ y) (hys_le : ∀ y ∈ ys, y ≤ y1)
    (htr : y1 + listSum ys ≤ 1 + x2) :
    y1 ^ 2 + listSumSq ys ≤ 1 + x2 ^ 2 := by
  cases Std.IsLinearOrder.le_total y1 x2 with
  | inl hle =>
    -- Subcase y1 <= x2: every negative eigenvalue is <= x2, so sum y_j^2 <= x2 * sum y_j <= x2*(1+x2) <= 1 + x2^2
    have hsum_sq : listSumSq (y1 :: ys) ≤ x2 * listSum (y1 :: ys) := by
      apply listSumSq_le_max_mul_listSum
      · intro y hy; simp at hy; rcases hy with rfl | hy
        · exact hy1_0
        · exact hys0 y hy
      · intro y hy; simp at hy; rcases hy with rfl | hy
        · exact hle
        · have := hys_le y hy; grind
    simp [listSumSq, listSum] at hsum_sq
    have hmul := mul_le_mul_nonneg_left htr hx0
    grind
  | inr hge =>
    -- Subcase x2 <= y1 <= 1: sum ys^2 <= (sum ys)^2 <= (1 + x2 - y1)^2, and
    -- (1 + x2^2) - (y1^2 + (1 + x2 - y1)^2) = 2*(1 - y1)*(y1 - x2) >= 0!
    have hS_nn : (0 : α) ≤ listSum ys := listSum_nonneg hys0
    have hS_le : listSum ys ≤ 1 + x2 - y1 := by grind
    have hS_sq1 : listSumSq ys ≤ (listSum ys) ^ 2 := listSumSq_le_sq_listSum hys0
    have hS_sq2 : (listSum ys) ^ 2 ≤ (1 + x2 - y1) ^ 2 := by
      have h1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (1 + x2 - y1) - listSum ys)
        (by grind : (0 : α) ≤ (1 + x2 - y1) + listSum ys)
      grind
    have hgap : (0 : α) ≤ (1 - y1) * (y1 - x2) :=
      mul_nonneg_of_nonneg (by grind) (by grind)
    grind

/-- Exact Q[sqrt(5)] cubic duality identity for n = 5, signature (3, 2). -/
theorem gamma5_cubic_duality_identity {s5 : α} (hs5 : s5 ^ 2 = 5)
    (x2 x3 y1 y2 : α) :
    let c0 := (3 + s5) / 10
    let alpha := (s5 - 1) / 5
    let beta := (4 : α) / 15
    let x_star := (s5 - 1) / 4
    let y_star := (s5 + 1) / 4
    let r_plus := (13 - s5) / 8
    let r_minus := (17 - 7 * s5) / 8
    c0 * (1 + x2 ^ 2 + x3 ^ 2) - (1 - c0) * (y1 ^ 2 + y2 ^ 2) =
    alpha * (1 + x2 + x3 - y1 - y2) +
    beta * (1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3) +
    beta * (r_plus - x2) * (x2 - x_star) ^ 2 +
    beta * (r_plus - x3) * (x3 - x_star) ^ 2 +
    beta * (y1 - r_minus) * (y1 - y_star) ^ 2 +
    beta * (y2 - r_minus) * (y2 - y_star) ^ 2 := by
  grind

/-- Helper bounds on `s5 > 0` with `s5^2 = 5`: `2 < s5 < 5/2` and `s5 < 17/7`? Wait: `17^2 = 289`, `7^2 * 5 = 245`, so `7*s5 < 17`. -/
theorem sqrt5_bounds {s5 : α} (hs5_pos : (0 : α) < s5) (hs5 : s5 ^ 2 = 5) :
    (2 : α) < s5 ∧ s5 < (5 : α) / 2 ∧ 7 * s5 < 17 := by
  refine ⟨?_, ?_, ?_⟩
  · cases Std.IsLinearOrder.le_total s5 2 with
    | inl h =>
      have hm := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ s5)
      have hm2 := mul_le_mul_nonneg_left h (by grind : (0 : α) ≤ (2 : α))
      grind
    | inr h =>
      by_cases heq : s5 = 2
      · grind
      · grind
  · cases Std.IsLinearOrder.le_total ((5 : α) / 2) s5 with
    | inl h =>
      have hm := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ s5)
      have hm2 := mul_le_mul_nonneg_left h (by grind : (0 : α) ≤ (5 : α) / 2)
      grind
    | inr h =>
      by_cases heq : s5 = (5 : α) / 2
      · grind
      · grind
  · cases Std.IsLinearOrder.le_total 17 (7 * s5) with
    | inl h =>
      have hm := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ 7 * s5)
      have hm2 := mul_le_mul_nonneg_left h (by grind : (0 : α) ≤ (17 : α))
      grind
    | inr h =>
      by_cases heq : 7 * s5 = 17
      · grind
      · grind

/-- Subcase 1 strict inequality: `(1 - c0) * (1 + r_minus^2) < c0`. -/
theorem gamma5_subcase1_strict_gap {s5 : α} (hs5_pos : (0 : α) < s5) (hs5 : s5 ^ 2 = 5) :
    let c0 := (3 + s5) / 10
    let r_minus := (17 - 7 * s5) / 8
    (1 - c0) * (1 + r_minus ^ 2) < c0 := by
  have h5184 : (5184 : α) < 2328 * s5 :=
    lt_of_sq_lt_sq_nonneg (by grind) (by grind) (by grind : (5184 : α) ^ 2 < (2328 * s5) ^ 2)
  have hdiff : ((3 + s5) / 10) - (1 - (3 + s5) / 10) * (1 + ((17 - 7 * s5) / 8) ^ 2) =
      (2328 * s5 - 5184) / 640 := by
    grind
  grind

/-- Complete Theorem 2 upper bound for n = 5, signature (3, 2):
    For ALL `x2, x3, y1, y2 in [0, 1]` with `y2 <= y1`, `Tr_1 >= 0`, `Tr_3 >= 0`,
    `(1 - c0) * (y1^2 + y2^2) <= c0 * (1 + x2^2 + x3^2)`. -/
theorem gamma5_exact_upper_bound {s5 : α} (hs5_pos : (0 : α) < s5) (hs5 : s5 ^ 2 = 5)
    {x2 x3 y1 y2 : α}
    (hx2_1 : x2 ≤ 1)
    (hx3_1 : x3 ≤ 1)
    (hy2_0 : (0 : α) ≤ y2) (hy2_le_y1 : y2 ≤ y1) (hy1_1 : y1 ≤ 1)
    (htr1 : (0 : α) ≤ 1 + x2 + x3 - y1 - y2)
    (htr3 : (0 : α) ≤ 1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3) :
    let c0 := (3 + s5) / 10
    (1 - c0) * (y1 ^ 2 + y2 ^ 2) ≤ c0 * (1 + x2 ^ 2 + x3 ^ 2) := by
  have ⟨hs5_gt2, hs5_lt52, h7s5⟩ := sqrt5_bounds hs5_pos hs5
  let c0 := (3 + s5) / 10
  let r_minus := (17 - 7 * s5) / 8
  have hc0_pos : (0 : α) < c0 := by grind
  have h1mc0_pos : (0 : α) < 1 - c0 := by grind
  cases Std.IsLinearOrder.le_total y2 r_minus with
  | inl hy2_small =>
    -- Subcase 1: y2 <= r_minus -> y1^2 + y2^2 <= 1 + r_minus^2 < c0/(1-c0) <= c0/(1-c0) * (1 + x2^2 + x3^2)
    have hgap := gamma5_subcase1_strict_gap hs5_pos hs5
    have hy1_sq : y1 ^ 2 ≤ 1 := by
      have h := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ y1) (by grind : (0 : α) ≤ 1 - y1)
      grind
    have hy2_sq : y2 ^ 2 ≤ r_minus ^ 2 := by
      have h := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ r_minus - y2) (by grind : (0 : α) ≤ r_minus + y2)
      grind
    have hmul := mul_le_mul_nonneg_left (by grind : y1 ^ 2 + y2 ^ 2 ≤ 1 + r_minus ^ 2) (by grind : (0 : α) ≤ 1 - c0)
    have hx2_sq := sq_nonneg x2
    have hx3_sq := sq_nonneg x3
    have hmulx := mul_le_mul_nonneg_left (by grind : (1 : α) ≤ 1 + x2 ^ 2 + x3 ^ 2) (by grind : (0 : α) ≤ c0)
    grind
  | inr hy2_large =>
    -- Subcase 2: r_minus <= y2 <= y1 <= 1 -> apply exact cubic duality identity!
    have hid := gamma5_cubic_duality_identity hs5 x2 x3 y1 y2
    have halpha : (0 : α) ≤ (s5 - 1) / 5 := by grind
    have hbeta : (0 : α) ≤ (4 : α) / 15 := by grind
    have ht1 := mul_nonneg_of_nonneg halpha htr1
    have ht2 := mul_nonneg_of_nonneg hbeta htr3
    have hrp2 : (0 : α) ≤ (13 - s5) / 8 - x2 := by grind
    have hrp3 : (0 : α) ≤ (13 - s5) / 8 - x3 := by grind
    have ht3 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hbeta hrp2) (sq_nonneg (x2 - (s5 - 1) / 4))
    have ht4 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hbeta hrp3) (sq_nonneg (x3 - (s5 - 1) / 4))
    have hrm1 : (0 : α) ≤ y1 - r_minus := by grind
    have hrm2 : (0 : α) ≤ y2 - r_minus := by grind
    have ht5 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hbeta hrm1) (sq_nonneg (y1 - (s5 + 1) / 4))
    have ht6 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hbeta hrm2) (sq_nonneg (y2 - (s5 + 1) / 4))
    grind

/-- Spectral rigidity at equality for n = 5: equality holds ONLY IF
    `Tr_1 = 0`, `Tr_3 = 0`, `x2 = x3 = (s5-1)/4`, and `y1 = y2 = (s5+1)/4`. -/
theorem gamma5_equality_rigidity {s5 : α} (hs5_pos : (0 : α) < s5) (hs5 : s5 ^ 2 = 5)
    {x2 x3 y1 y2 : α}
    (hx2_1 : x2 ≤ 1)
    (hx3_1 : x3 ≤ 1)
    (hy2_0 : (0 : α) ≤ y2) (hy2_le_y1 : y2 ≤ y1) (hy1_1 : y1 ≤ 1)
    (htr1 : (0 : α) ≤ 1 + x2 + x3 - y1 - y2)
    (htr3 : (0 : α) ≤ 1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3)
    (heq : let c0 := (3 + s5) / 10; (1 - c0) * (y1 ^ 2 + y2 ^ 2) = c0 * (1 + x2 ^ 2 + x3 ^ 2)) :
    1 + x2 + x3 - y1 - y2 = 0 ∧
    1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3 = 0 ∧
    x2 = (s5 - 1) / 4 ∧ x3 = (s5 - 1) / 4 ∧
    y1 = (s5 + 1) / 4 ∧ y2 = (s5 + 1) / 4 := by
  have ⟨hs5_gt2, hs5_lt52, h7s5⟩ := sqrt5_bounds hs5_pos hs5
  let c0 := (3 + s5) / 10
  let r_minus := (17 - 7 * s5) / 8
  have hy2_gt : r_minus < y2 := by
    cases Std.IsLinearOrder.le_total y2 r_minus with
    | inl hy2_le =>
      exfalso
      have hgap := gamma5_subcase1_strict_gap hs5_pos hs5
      have hy1_sq : y1 ^ 2 ≤ 1 := by
        have h := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ y1) (by grind : (0 : α) ≤ 1 - y1)
        grind
      have hy2_sq : y2 ^ 2 ≤ r_minus ^ 2 := by
        have h := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ r_minus - y2) (by grind : (0 : α) ≤ r_minus + y2)
        grind
      have hmul := mul_le_mul_nonneg_left (by grind : y1 ^ 2 + y2 ^ 2 ≤ 1 + r_minus ^ 2) (by grind : (0 : α) ≤ 1 - c0)
      have hx2_sq := sq_nonneg x2
      have hx3_sq := sq_nonneg x3
      have hmulx := mul_le_mul_nonneg_left (by grind : (1 : α) ≤ 1 + x2 ^ 2 + x3 ^ 2) (by grind : (0 : α) ≤ c0)
      grind
    | inr hy2_ge =>
      by_cases hre : y2 = r_minus
      · exfalso
        have hgap := gamma5_subcase1_strict_gap hs5_pos hs5
        have hy1_sq : y1 ^ 2 ≤ 1 := by
          have h := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ y1) (by grind : (0 : α) ≤ 1 - y1)
          grind
        have hsum_y : y1 ^ 2 + y2 ^ 2 ≤ 1 + r_minus ^ 2 := by rw [hre]; grind
        have hmul := mul_le_mul_nonneg_left hsum_y (by grind : (0 : α) ≤ 1 - c0)
        have hx2_sq := sq_nonneg x2
        have hx3_sq := sq_nonneg x3
        have hmulx := mul_le_mul_nonneg_left (by grind : (1 : α) ≤ 1 + x2 ^ 2 + x3 ^ 2) (by grind : (0 : α) ≤ c0)
        have h1 : (1 - c0) * (y1 ^ 2 + y2 ^ 2) < c0 := by
          have hgap' : (1 - c0) * (1 + r_minus ^ 2) < c0 := hgap
          grind
        have heq' : (1 - c0) * (y1 ^ 2 + y2 ^ 2) = c0 * (1 + x2 ^ 2 + x3 ^ 2) := heq
        grind
      · exact Std.lt_of_le_of_ne hy2_ge (fun h => hre h.symm)
  have halpha_pos : (0 : α) < (s5 - 1) / 5 := by grind
  have hbeta_pos : (0 : α) < (4 : α) / 15 := by grind
  have hrp2_pos : (0 : α) < (13 - s5) / 8 - x2 := by grind
  have hrp3_pos : (0 : α) < (13 - s5) / 8 - x3 := by grind
  have hrm1_pos : (0 : α) < y1 - r_minus := by grind
  have hrm2_pos : (0 : α) < y2 - r_minus := by grind
  let t1 := ((s5 - 1) / 5) * (1 + x2 + x3 - y1 - y2)
  let t2 := ((4 : α) / 15) * (1 + x2 ^ 3 + x3 ^ 3 - y1 ^ 3 - y2 ^ 3)
  let t3 := ((4 : α) / 15) * ((13 - s5) / 8 - x2) * (x2 - (s5 - 1) / 4) ^ 2
  let t4 := ((4 : α) / 15) * ((13 - s5) / 8 - x3) * (x3 - (s5 - 1) / 4) ^ 2
  let t5 := ((4 : α) / 15) * (y1 - r_minus) * (y1 - (s5 + 1) / 4) ^ 2
  let t6 := ((4 : α) / 15) * (y2 - r_minus) * (y2 - (s5 + 1) / 4) ^ 2
  have ht1 : (0 : α) ≤ t1 := mul_nonneg_of_nonneg (by grind) htr1
  have ht2 : (0 : α) ≤ t2 := mul_nonneg_of_nonneg (by grind) htr3
  have ht3 : (0 : α) ≤ t3 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind) (by grind)) (sq_nonneg _)
  have ht4 : (0 : α) ≤ t4 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind) (by grind)) (sq_nonneg _)
  have ht5 : (0 : α) ≤ t5 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind) (by grind)) (sq_nonneg _)
  have ht6 : (0 : α) ≤ t6 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind) (by grind)) (sq_nonneg _)
  have hid' : c0 * (1 + x2 ^ 2 + x3 ^ 2) - (1 - c0) * (y1 ^ 2 + y2 ^ 2) = t1 + t2 + t3 + t4 + t5 + t6 :=
    gamma5_cubic_duality_identity hs5 x2 x3 y1 y2
  have hsum0 : t1 + t2 + t3 + t4 + t5 + t6 = 0 := by
    have heq' : (1 - c0) * (y1 ^ 2 + y2 ^ 2) = c0 * (1 + x2 ^ 2 + x3 ^ 2) := heq
    rw [← hid', heq']
    grind
  have ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := six_sum_eq_zero ht1 ht2 ht3 ht4 ht5 ht6 hsum0
  have htr1_eq := eq_zero_of_mul_eq_zero_left halpha_pos hz1
  have htr3_eq := eq_zero_of_mul_eq_zero_left hbeta_pos hz2
  have hx2_eq := eq_of_sq_sub_eq_zero (eq_zero_of_mul_eq_zero_left (mul_pos_of_pos hbeta_pos hrp2_pos) hz3)
  have hx3_eq := eq_of_sq_sub_eq_zero (eq_zero_of_mul_eq_zero_left (mul_pos_of_pos hbeta_pos hrp3_pos) hz4)
  have hy1_eq := eq_of_sq_sub_eq_zero (eq_zero_of_mul_eq_zero_left (mul_pos_of_pos hbeta_pos hrm1_pos) hz5)
  have hy2_eq := eq_of_sq_sub_eq_zero (eq_zero_of_mul_eq_zero_left (mul_pos_of_pos hbeta_pos hrm2_pos) hz6)
  exact ⟨htr1_eq, htr3_eq, hx2_eq, hx3_eq, hy1_eq, hy2_eq⟩

/-- Exact attainment by the 5-cycle `A(C_5)` and exact cosine identity `((5+s5)/10)^2 = (3+s5)/10`. -/
theorem c5_attainment_exact {s5 : α} (hs5 : s5 ^ 2 = 5) :
    let x_star := (s5 - 1) / 4
    let y_star := (s5 + 1) / 4
    let c0 := (3 + s5) / 10
    1 + 2 * x_star - 2 * y_star = 0 ∧
    1 + 2 * x_star ^ 3 - 2 * y_star ^ 3 = 0 ∧
    (1 - c0) * (2 * y_star ^ 2) = c0 * (1 + 2 * x_star ^ 2) ∧
    ((5 + s5) / 10) ^ 2 = c0 := by
  grind

/-- Helper: 2-variable AM-GM equality `4*u*v <= (u+v)^2`, and strict version when `u != v`. -/
theorem four_mul_le_sq_add (u v : α) : 4 * (u * v) ≤ (u + v) ^ 2 := by
  have := sq_nonneg (u - v); grind

theorem four_mul_lt_sq_add {u v : α} (hne : u ≠ v) : 4 * (u * v) < (u + v) ^ 2 := by
  have := sq_pos_of_ne_zero (by grind : u - v ≠ 0); grind

/-- 4-variable AM-GM: `256 * u1 * u2 * u3 * u4 <= (u1 + u2 + u3 + u4)^4`, with equality iff all equal. -/
theorem am_gm_4_le {u1 u2 u3 u4 : α}
    (h1 : (0 : α) < u1) (h2 : (0 : α) < u2) (h3 : (0 : α) < u3) (h4 : (0 : α) < u4) :
    256 * (u1 * u2 * u3 * u4) ≤ (u1 + u2 + u3 + u4) ^ 4 := by
  let p := u1 + u2
  let q := u3 + u4
  have s1 : 4 * (u1 * u2) ≤ p ^ 2 := four_mul_le_sq_add u1 u2
  have s2 : 4 * (u3 * u4) ≤ q ^ 2 := four_mul_le_sq_add u3 u4
  have s3 : 4 * (p * q) ≤ (p + q) ^ 2 := four_mul_le_sq_add p q
  have h12 : (0 : α) ≤ 4 * (u1 * u2) := by have := mul_pos_of_pos h1 h2; grind
  have h34 : (0 : α) ≤ 4 * (u3 * u4) := by have := mul_pos_of_pos h3 h4; grind
  have hp1 : (4 * (u1 * u2)) * (4 * (u3 * u4)) ≤ p ^ 2 * q ^ 2 := by
    have ha := mul_le_mul_nonneg_right s1 h34
    have hb := mul_le_mul_nonneg_left s2 (sq_nonneg p)
    grind
  have hp2 : (4 * (p * q)) ^ 2 ≤ ((p + q) ^ 2) ^ 2 :=
    sq_le_sq_of_le_nonneg (by have := mul_pos_of_pos (by grind : (0 : α) < p) (by grind : (0 : α) < q); grind) s3
  have hp3 : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) ≤ 16 * (p ^ 2 * q ^ 2) :=
    mul_le_mul_nonneg_left hp1 (by grind)
  have heqL : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) = 256 * (u1 * u2 * u3 * u4) := by grind
  have heqM : 16 * (p ^ 2 * q ^ 2) = (4 * (p * q)) ^ 2 := by grind
  have heqR : ((p + q) ^ 2) ^ 2 = (u1 + u2 + u3 + u4) ^ 4 := by grind
  grind

theorem am_gm_4_eq_iff {u1 u2 u3 u4 : α}
    (h1 : (0 : α) < u1) (h2 : (0 : α) < u2) (h3 : (0 : α) < u3) (h4 : (0 : α) < u4)
    (heq : 256 * (u1 * u2 * u3 * u4) = (u1 + u2 + u3 + u4) ^ 4) :
    u1 = u2 ∧ u2 = u3 ∧ u3 = u4 := by
  let p := u1 + u2
  let q := u3 + u4
  have hp_pos : (0 : α) < p := by grind
  have hq_pos : (0 : α) < q := by grind
  have s1 : 4 * (u1 * u2) ≤ p ^ 2 := four_mul_le_sq_add u1 u2
  have s2 : 4 * (u3 * u4) ≤ q ^ 2 := four_mul_le_sq_add u3 u4
  have s3 : 4 * (p * q) ≤ (p + q) ^ 2 := four_mul_le_sq_add p q
  have h12 : (0 : α) < 4 * (u1 * u2) := by have := mul_pos_of_pos h1 h2; grind
  have h34 : (0 : α) < 4 * (u3 * u4) := by have := mul_pos_of_pos h3 h4; grind
  have hpq_nn : (0 : α) ≤ 4 * (p * q) := by have := mul_pos_of_pos hp_pos hq_pos; grind
  have hp2 : 16 * (p ^ 2 * q ^ 2) ≤ (u1 + u2 + u3 + u4) ^ 4 := by
    have hsq := sq_le_sq_of_le_nonneg hpq_nn s3
    have hL : (4 * (p * q)) ^ 2 = 16 * (p ^ 2 * q ^ 2) := by grind
    have hR : ((p + q) ^ 2) ^ 2 = (u1 + u2 + u3 + u4) ^ 4 := by grind
    grind
  have hu12 : u1 = u2 := by
    by_cases hne : u1 = u2
    · exact hne
    · exfalso
      have hlt : 4 * (u1 * u2) < p ^ 2 := four_mul_lt_sq_add hne
      have ha : (4 * (u1 * u2)) * (4 * (u3 * u4)) < p ^ 2 * (4 * (u3 * u4)) := mul_lt_mul_pos_right hlt h34
      have hb : p ^ 2 * (4 * (u3 * u4)) ≤ p ^ 2 * q ^ 2 := mul_le_mul_nonneg_left s2 (sq_nonneg p)
      have hc : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) < 16 * (p ^ 2 * q ^ 2) :=
        mul_lt_mul_pos_left (by grind) (by grind : (0 : α) < 16)
      have hL : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) = 256 * (u1 * u2 * u3 * u4) := by grind
      rw [hL] at hc
      have hlt_all : 256 * (u1 * u2 * u3 * u4) < (u1 + u2 + u3 + u4) ^ 4 := by
        exact Std.lt_of_lt_of_le hc hp2
      rw [heq] at hlt_all
      exact Std.lt_irrefl hlt_all
  have hu34 : u3 = u4 := by
    by_cases hne : u3 = u4
    · exact hne
    · exfalso
      have hlt : 4 * (u3 * u4) < q ^ 2 := four_mul_lt_sq_add hne
      have ha : (4 * (u1 * u2)) * (4 * (u3 * u4)) ≤ p ^ 2 * (4 * (u3 * u4)) := mul_le_mul_nonneg_right s1 (by grind)
      have hb : p ^ 2 * (4 * (u3 * u4)) < p ^ 2 * q ^ 2 := mul_lt_mul_pos_left hlt (sq_pos_of_ne_zero (by grind : p ≠ 0))
      have hc : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) < 16 * (p ^ 2 * q ^ 2) :=
        mul_lt_mul_pos_left (by grind) (by grind : (0 : α) < 16)
      have hL : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) = 256 * (u1 * u2 * u3 * u4) := by grind
      rw [hL] at hc
      have hlt_all : 256 * (u1 * u2 * u3 * u4) < (u1 + u2 + u3 + u4) ^ 4 :=
        Std.lt_of_lt_of_le hc hp2
      rw [heq] at hlt_all
      exact Std.lt_irrefl hlt_all
  have hmid : p = q := by
    by_cases hne : p = q
    · exact hne
    · exfalso
      have hlt : 4 * (p * q) < (p + q) ^ 2 := four_mul_lt_sq_add hne
      have hsq : (4 * (p * q)) ^ 2 < ((p + q) ^ 2) ^ 2 := sq_lt_sq_of_lt_nonneg hpq_nn hlt
      have hL : (4 * (p * q)) ^ 2 = 16 * (p ^ 2 * q ^ 2) := by grind
      have hR : ((p + q) ^ 2) ^ 2 = (u1 + u2 + u3 + u4) ^ 4 := by grind
      rw [hL, hR] at hsq
      have hp1 : 256 * (u1 * u2 * u3 * u4) ≤ 16 * (p ^ 2 * q ^ 2) := by
        have ha := mul_le_mul_nonneg_right s1 (by grind : (0 : α) ≤ 4 * (u3 * u4))
        have hb := mul_le_mul_nonneg_left s2 (sq_nonneg p)
        have hc := mul_le_mul_nonneg_left (by grind : (4 * (u1 * u2)) * (4 * (u3 * u4)) ≤ p ^ 2 * q ^ 2) (by grind : (0 : α) ≤ 16)
        have hLL : 16 * ((4 * (u1 * u2)) * (4 * (u3 * u4))) = 256 * (u1 * u2 * u3 * u4) := by grind
        rw [hLL] at hc; exact hc
      have hlt_all : 256 * (u1 * u2 * u3 * u4) < (u1 + u2 + u3 + u4) ^ 4 :=
        Std.lt_of_le_of_lt hp1 hsq
      rw [heq] at hlt_all
      exact Std.lt_irrefl hlt_all
  grind

/-- 5-variable AM-GM equality rigidity via Cauchy's 8-variable reduction (zero roots!):
    Used for matrix-level uniqueness of `A(C_5)` among weighted 5-cycles (`a_i = w_i^2`). -/
theorem am_gm_5_unit_rigidity {a1 a2 a3 a4 a5 : α}
    (h1 : (0 : α) < a1) (h2 : (0 : α) < a2) (h3 : (0 : α) < a3) (h4 : (0 : α) < a4) (h5 : (0 : α) < a5)
    (hsum : a1 + a2 + a3 + a4 + a5 = 5)
    (hprod : a1 * a2 * a3 * a4 * a5 = 1) :
    a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1 := by
  let S1 := a1 + a2 + a3 + a4
  let S2 := a5 + 1 + 1 + 1
  have hS1_pos : (0 : α) < S1 := by grind
  have hS2_pos : (0 : α) < S2 := by grind
  have hS_sum : S1 + S2 = 8 := by grind
  have hb1 : 256 * (a1 * a2 * a3 * a4) ≤ S1 ^ 4 := am_gm_4_le h1 h2 h3 h4
  have hb2 : 256 * (a5 * 1 * 1 * 1) ≤ S2 ^ 4 := am_gm_4_le h5 (by grind) (by grind) (by grind)
  have hL2_nn : (0 : α) ≤ 256 * (a5 * 1 * 1 * 1) := by grind
  have hS1_4_nn : (0 : α) ≤ S1 ^ 4 := by
    have h := sq_nonneg (S1 ^ 2)
    have h4 : (S1 ^ 2) ^ 2 = S1 ^ 4 := by grind
    grind
  have hprod4 : 65536 ≤ S1 ^ 4 * S2 ^ 4 := by
    have ha := mul_le_mul_nonneg_right hb1 hL2_nn
    have hb := mul_le_mul_nonneg_left hb2 hS1_4_nn
    have h65 : (256 * (a1 * a2 * a3 * a4)) * (256 * (a5 * 1 * 1 * 1)) = 65536 := by
      have hfac : (256 * (a1 * a2 * a3 * a4)) * (256 * (a5 * 1 * 1 * 1)) = 65536 * (a1 * a2 * a3 * a4 * a5) := by grind
      rw [hprod] at hfac; grind
    grind
  have hS_eq : S1 = S2 := by
    by_cases hne : S1 = S2
    · exact hne
    · exfalso
      have hlt : 4 * (S1 * S2) < (S1 + S2) ^ 2 := four_mul_lt_sq_add hne
      have hP_lt : S1 * S2 < 16 := by rw [hS_sum] at hlt; grind
      have hP_nn : (0 : α) ≤ S1 * S2 := by have := mul_pos_of_pos hS1_pos hS2_pos; grind
      have hP2 : (S1 * S2) ^ 2 < 256 := by
        have h := sq_lt_sq_of_lt_nonneg hP_nn hP_lt
        have h16 : (16 : α) ^ 2 = 256 := by grind
        grind
      have hP4 : ((S1 * S2) ^ 2) ^ 2 < 65536 := by
        have h := sq_lt_sq_of_lt_nonneg (sq_nonneg (S1 * S2)) hP2
        have h256 : (256 : α) ^ 2 = 65536 := by grind
        grind
      have hP4_eq : ((S1 * S2) ^ 2) ^ 2 = S1 ^ 4 * S2 ^ 4 := by grind
      grind
  have ha5 : a5 = 1 := by grind
  have hS1_4 : S1 = 4 := by grind
  have h1234_eq : 256 * (a1 * a2 * a3 * a4) = (a1 + a2 + a3 + a4) ^ 4 := by
    have h1234 : a1 * a2 * a3 * a4 = 1 := by rw [ha5] at hprod; grind
    have h44 : (a1 + a2 + a3 + a4) ^ 4 = 256 := by
      have : a1 + a2 + a3 + a4 = 4 := hS1_4
      rw [this]; grind
    rw [h1234, h44]; grind
  have ⟨e12, e23, e34⟩ := am_gm_4_eq_iff h1 h2 h3 h4 h1234_eq
  grind

end Theorem2
end CopositiveAngles
