import CopositiveAngles.OrdFieldCore

/-!
# Theorem 1: Universal Acute-Cone Sum Angle Theorem, Equality Classification,
# Non-Acute Counterexample, and Mixed COP_4 Maximizer (Pure Init, Lean 4.36.0)
-/

namespace CopositiveAngles

/-- Abstract inner-product space over an ordered field `α` (captures every real Hilbert space). -/
structure InnerSpace (α : Type) [Lean.Grind.Field α] [LE α] [LT α]
    [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (V : Type) where
  add : V → V → V
  smul : α → V → V
  ip : V → V → α
  ip_symm : ∀ u v, ip u v = ip v u
  ip_add_left : ∀ u v w, ip (add u v) w = ip u w + ip v w
  ip_smul_left : ∀ t u v, ip (smul t u) v = t * ip u v
  ip_nonneg : ∀ u, (0 : α) ≤ ip u u

section Theorem1
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
variable {V : Type} (H : InnerSpace α V)

def normSq (H : InnerSpace α V) (u : V) : α := H.ip u u

theorem ip_add_right (u v w : V) : H.ip u (H.add v w) = H.ip u v + H.ip u w := by
  rw [H.ip_symm, H.ip_add_left, H.ip_symm v u, H.ip_symm w u]

theorem ip_smul_right (t : α) (u v : V) : H.ip u (H.smul t v) = t * H.ip u v := by
  rw [H.ip_symm, H.ip_smul_left, H.ip_symm v u]

theorem normSq_add (u v : V) :
    normSq H (H.add u v) = normSq H u + 2 * H.ip u v + normSq H v := by
  unfold normSq
  rw [H.ip_add_left, ip_add_right H u u v, ip_add_right H v u v, H.ip_symm v u]
  grind

theorem normSq_smul (t : α) (u : V) :
    normSq H (H.smul t u) = t ^ 2 * normSq H u := by
  unfold normSq
  rw [H.ip_smul_left, ip_smul_right]
  grind

/-- Exact one-line algebraic identity underlying Theorem 1 in any real Hilbert space. -/
theorem acute_cone_sum_identity (c : α) (p1 p2 n1 n2 : V) :
    c * (normSq H (H.add p1 n1) + normSq H (H.add p2 n2)) + 2 * H.ip (H.add p1 n1) (H.add p2 n2) =
    (1 - c) * (c * (normSq H p1 + normSq H n2) + 2 * H.ip p1 n2) +
    (1 - c) * (c * (normSq H p2 + normSq H n1) + 2 * H.ip p2 n1) +
    c * (c * (normSq H (H.add p1 p2) + normSq H (H.add n1 n2)) + 2 * H.ip (H.add p1 p2) (H.add n1 n2)) +
    2 * (1 - c ^ 2) * (H.ip p1 p2 + H.ip n1 n2) := by
  rw [normSq_add H p1 n1, normSq_add H p2 n2, normSq_add H p1 p2, normSq_add H n1 n2]
  rw [H.ip_add_left p1 n1 (H.add p2 n2), ip_add_right H p1 p2 n2, ip_add_right H n1 p2 n2]
  rw [H.ip_add_left p1 p2 (H.add n1 n2), ip_add_right H p1 n1 n2, ip_add_right H p2 n1 n2]
  rw [H.ip_symm n1 p2]
  grind

/-- A convex cone `K` in `V` is acute if `<u, v> >= 0` for all `u, v in K`. -/
structure AcuteCone (H : InnerSpace α V) where
  mem : V → Prop
  add_mem : ∀ {u v}, mem u → mem v → mem (H.add u v)
  smul_mem : ∀ {t : α} {u}, (0 : α) ≤ t → mem u → mem (H.smul t u)
  acute : ∀ {u v}, mem u → mem v → (0 : α) ≤ H.ip u v

/-- Quadratic form bound on `K1 + K2`: if `c in [0, 1]` bounds the cross-cone angle on `K1 x K2`,
    then the exact same `c` bounds the self-angle on `(K1 + K2) x (K1 + K2)`. -/
theorem acute_cone_sum_quadratic_bound
    (K1 K2 : AcuteCone H) {c : α} (hc0 : (0 : α) ≤ c) (hc1 : c ≤ 1)
    (hcross : ∀ p n, K1.mem p → K2.mem n → (0 : α) ≤ c * (normSq H p + normSq H n) + 2 * H.ip p n)
    {p1 p2 n1 n2 : V} (hp1 : K1.mem p1) (hp2 : K1.mem p2) (hn1 : K2.mem n1) (hn2 : K2.mem n2) :
    (0 : α) ≤ c * (normSq H (H.add p1 n1) + normSq H (H.add p2 n2)) +
      2 * H.ip (H.add p1 n1) (H.add p2 n2) := by
  rw [acute_cone_sum_identity H c p1 p2 n1 n2]
  have h1 := hcross p1 n2 hp1 hn2
  have h2 := hcross p2 n1 hp2 hn1
  have h3 := hcross (H.add p1 p2) (H.add n1 n2) (K1.add_mem hp1 hp2) (K2.add_mem hn1 hn2)
  have h4 := K1.acute hp1 hp2
  have h5 := K2.acute hn1 hn2
  have ht1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 1 - c) h1
  have ht2 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 1 - c) h2
  have ht3 := mul_nonneg_of_nonneg hc0 h3
  have hc2 : (0 : α) ≤ 1 - c ^ 2 := by
    have hmul := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 1 - c) (by grind : (0 : α) ≤ 1 + c)
    grind
  have ht4 := mul_nonneg_of_nonneg hc2 (by grind : (0 : α) ≤ H.ip p1 p2 + H.ip n1 n2)
  grind

/-- Scale-invariant cosine-squared bound (zero square roots!):
    for all `X = p1 + n1`, `Y = p2 + n2` in `K1 + K2` with `<X, Y> <= 0`,
    `<X, Y>^2 <= c^2 * ||X||^2 * ||Y||^2`. -/
theorem acute_cone_sum_cosine_sq_bound
    (K1 K2 : AcuteCone H) {c : α} (hc0 : (0 : α) < c) (hc1 : c ≤ 1)
    (hcross : ∀ p n, K1.mem p → K2.mem n → (0 : α) ≤ c * (normSq H p + normSq H n) + 2 * H.ip p n)
    {p1 p2 n1 n2 : V} (hp1 : K1.mem p1) (hp2 : K1.mem p2) (hn1 : K2.mem n1) (hn2 : K2.mem n2)
    (hXpos : (0 : α) < normSq H (H.add p1 n1))
    (hip : H.ip (H.add p1 n1) (H.add p2 n2) ≤ 0) :
    (H.ip (H.add p1 n1) (H.add p2 n2)) ^ 2 ≤
      c ^ 2 * normSq H (H.add p1 n1) * normSq H (H.add p2 n2) := by
  let X := H.add p1 n1
  let Y := H.add p2 n2
  by_cases hzero : H.ip X Y = 0
  · have hYnn : (0 : α) ≤ normSq H Y := H.ip_nonneg Y
    have hc2 : (0 : α) ≤ c ^ 2 := sq_nonneg c
    have hprod := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hc2 (by grind : (0 : α) ≤ normSq H X)) hYnn
    change (H.ip X Y) ^ 2 ≤ c ^ 2 * normSq H X * normSq H Y
    grind
  · have hneg : (0 : α) < -(H.ip X Y) := by grind
    have hden : (0 : α) < c * normSq H X := mul_pos_of_pos hc0 hXpos
    let t : α := (-(H.ip X Y)) / (c * normSq H X)
    have ht_pos : (0 : α) < t := div_pos_of_pos hneg hden
    have ht_nn : (0 : α) ≤ t := by grind
    have htp1 : K1.mem (H.smul t p1) := K1.smul_mem ht_nn hp1
    have htn1 : K2.mem (H.smul t n1) := K2.smul_mem ht_nn hn1
    have hq := acute_cone_sum_quadratic_bound H K1 K2 (by grind) hc1 hcross htp1 hp2 htn1 hn2
    -- Note H.add (H.smul t p1) (H.smul t n1) has the same inner products as H.smul t X
    have hnorm_tX : normSq H (H.add (H.smul t p1) (H.smul t n1)) = t ^ 2 * normSq H X := by
      rw [normSq_add H (H.smul t p1) (H.smul t n1), normSq_smul, normSq_smul]
      rw [H.ip_smul_left, ip_smul_right]
      show t ^ 2 * normSq H p1 + 2 * (t * (t * H.ip p1 n1)) + t ^ 2 * normSq H n1 =
        t ^ 2 * normSq H (H.add p1 n1)
      rw [normSq_add H p1 n1]
      grind
    have hip_tXY : H.ip (H.add (H.smul t p1) (H.smul t n1)) Y = t * H.ip X Y := by
      rw [H.ip_add_left, H.ip_smul_left, H.ip_smul_left]
      show t * H.ip p1 Y + t * H.ip n1 Y = t * H.ip (H.add p1 n1) Y
      rw [H.ip_add_left]
      grind
    rw [hnorm_tX] at hq
    change (0 : α) ≤ c * (t ^ 2 * normSq H X + normSq H Y) + 2 * H.ip (H.add (H.smul t p1) (H.smul t n1)) Y at hq
    rw [hip_tXY] at hq
    have hmul := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ c * normSq H X) hq
    have hden_ne : c * normSq H X ≠ 0 := by grind
    have ht_eq : t * (c * normSq H X) = -(H.ip X Y) :=
      div_mul_cancel_of_ne_zero hden_ne
    have hsimp : c * normSq H X * (c * (t ^ 2 * normSq H X + normSq H Y) + 2 * (t * H.ip X Y)) =
        (t * (c * normSq H X)) ^ 2 + 2 * (t * (c * normSq H X)) * H.ip X Y +
        c ^ 2 * normSq H X * normSq H Y := by
      grind
    rw [ht_eq] at hsimp
    rw [hsimp] at hmul
    change (H.ip X Y) ^ 2 ≤ c ^ 2 * normSq H X * normSq H Y
    grind

/-- Exact equality characterization for Theorem 1 when `c in (0, 1)`. -/
theorem acute_cone_sum_equality_iff
    (K1 K2 : AcuteCone H) {c : α} (hc0 : (0 : α) < c) (hc1 : c < 1)
    (hcross : ∀ p n, K1.mem p → K2.mem n → (0 : α) ≤ c * (normSq H p + normSq H n) + 2 * H.ip p n)
    {p1 p2 n1 n2 : V} (hp1 : K1.mem p1) (hp2 : K1.mem p2) (hn1 : K2.mem n1) (hn2 : K2.mem n2) :
    (c * (normSq H (H.add p1 n1) + normSq H (H.add p2 n2)) + 2 * H.ip (H.add p1 n1) (H.add p2 n2) = 0) ↔
    (H.ip p1 p2 = 0 ∧ H.ip n1 n2 = 0 ∧
     c * (normSq H p1 + normSq H n2) + 2 * H.ip p1 n2 = 0 ∧
     c * (normSq H p2 + normSq H n1) + 2 * H.ip p2 n1 = 0 ∧
     H.ip p1 n1 + H.ip p2 n2 = 0) := by
  have hid := acute_cone_sum_identity H c p1 p2 n1 n2
  have h1 := hcross p1 n2 hp1 hn2
  have h2 := hcross p2 n1 hp2 hn1
  have h3 := hcross (H.add p1 p2) (H.add n1 n2) (K1.add_mem hp1 hp2) (K2.add_mem hn1 hn2)
  have h4 := K1.acute hp1 hp2
  have h5 := K2.acute hn1 hn2
  have h1mc : (0 : α) < 1 - c := by grind
  have h1mc2 : (0 : α) < 1 - c ^ 2 := by
    have hm := mul_pos_of_pos h1mc (by grind : (0 : α) < 1 + c)
    grind
  have hexp3 : c * (normSq H (H.add p1 p2) + normSq H (H.add n1 n2)) + 2 * H.ip (H.add p1 p2) (H.add n1 n2) =
      (c * (normSq H p1 + normSq H n2) + 2 * H.ip p1 n2) +
      (c * (normSq H p2 + normSq H n1) + 2 * H.ip p2 n1) +
      2 * c * (H.ip p1 p2 + H.ip n1 n2) +
      2 * (H.ip p1 n1 + H.ip p2 n2) := by
    rw [normSq_add H p1 p2, normSq_add H n1 n2]
    rw [H.ip_add_left p1 p2 (H.add n1 n2), ip_add_right H p1 n1 n2, ip_add_right H p2 n1 n2]
    grind
  constructor
  · intro heq
    have ht1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 1 - c) h1
    have ht2 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 1 - c) h2
    have ht3 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ c) h3
    have ht4 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 1 - c ^ 2) (by grind : (0 : α) ≤ H.ip p1 p2 + H.ip n1 n2)
    have hz1 : (1 - c) * (c * (normSq H p1 + normSq H n2) + 2 * H.ip p1 n2) = 0 := by grind
    have hz2 : (1 - c) * (c * (normSq H p2 + normSq H n1) + 2 * H.ip p2 n1) = 0 := by grind
    have hz3 : c * (c * (normSq H (H.add p1 p2) + normSq H (H.add n1 n2)) + 2 * H.ip (H.add p1 p2) (H.add n1 n2)) = 0 := by grind
    have hz4 : 2 * (1 - c ^ 2) * (H.ip p1 p2 + H.ip n1 n2) = 0 := by grind
    have hq1 : c * (normSq H p1 + normSq H n2) + 2 * H.ip p1 n2 = 0 :=
      eq_zero_of_mul_eq_zero_left h1mc hz1
    have hq2 : c * (normSq H p2 + normSq H n1) + 2 * H.ip p2 n1 = 0 :=
      eq_zero_of_mul_eq_zero_left h1mc hz2
    have hq3 : c * (normSq H (H.add p1 p2) + normSq H (H.add n1 n2)) + 2 * H.ip (H.add p1 p2) (H.add n1 n2) = 0 :=
      eq_zero_of_mul_eq_zero_left hc0 hz3
    have hq4 : H.ip p1 p2 + H.ip n1 n2 = 0 :=
      eq_zero_of_mul_eq_zero_left (by grind : (0 : α) < 2 * (1 - c ^ 2)) hz4
    refine ⟨by grind, by grind, hq1, hq2, by grind⟩
  · rintro ⟨hp12, hn12, hq1, hq2, hcross_sum⟩
    have hq3 : c * (normSq H (H.add p1 p2) + normSq H (H.add n1 n2)) + 2 * H.ip (H.add p1 p2) (H.add n1 n2) = 0 := by
      grind
    grind

/-- Sharpness of acuteness: explicit 3D counterexample where `K1` is slightly obtuse (`cos^2 = 9/25`),
    `K2` is a single ray (`cos^2(K1, K2) = 1/2`), yet `X = (4,1,1), Y = (-4,1,1) in K1 + K2`
    achieve `cos^2 = 49/81 > max(9/25, 1/2)`. -/
theorem non_acute_counterexample :
    let u1 := ((2 : α), (0 : α), (1 : α))
    let u2 := ((-2 : α), (0 : α), (1 : α))
    let v  := ((0 : α), (1 : α), (-1 : α))
    let dot := fun (a b : α × α × α) => a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
    let X := ((4 : α), (1 : α), (1 : α))
    let Y := ((-4 : α), (1 : α), (1 : α))
    (dot u1 u2) ^ 2 * 25 = 9 * dot u1 u1 * dot u2 u2 ∧
    (∀ a b : α, (0 : α) ≤ a → (0 : α) ≤ b →
      let p := (2 * (a - b), (0 : α), a + b)
      2 * (dot p v) ^ 2 ≤ dot p p * dot v v) ∧
    (dot X Y) ^ 2 * 81 = 49 * dot X X * dot Y Y ∧
    (1 : α) / 2 < (49 : α) / 81 := by
  refine ⟨by grind, ?_, by grind, by grind⟩
  intro a b _ _
  have hsq : (0 : α) ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  grind

/-- Parametric family of strictly mixed COP_4 maximizing pairs
    `X = a * P_2 (+) b * N_2`, `Y = a * N_2 (+) b * P_2` (with `s2^2 = 2`):
    for ALL scalars `a, b`, attains exact `cos^2 = 1/2`. -/
theorem cop4_mixed_maximizer {s2 : α} (hs2 : s2 ^ 2 = 2) (a b : α) :
    let normSqX := a ^ 2 * ((1 : α) ^ 2 + (-1 : α) ^ 2 + (-1 : α) ^ 2 + (1 : α) ^ 2) + b ^ 2 * (s2 ^ 2 + s2 ^ 2)
    let normSqY := a ^ 2 * (s2 ^ 2 + s2 ^ 2) + b ^ 2 * ((1 : α) ^ 2 + (-1 : α) ^ 2 + (-1 : α) ^ 2 + (1 : α) ^ 2)
    let ipXY := a ^ 2 * ((-1 : α) * s2 + (-1 : α) * s2) + b ^ 2 * (s2 * (-1 : α) + s2 * (-1 : α))
    normSqX = 4 * (a ^ 2 + b ^ 2) ∧ normSqY = 4 * (a ^ 2 + b ^ 2) ∧
    ipXY = -2 * s2 * (a ^ 2 + b ^ 2) ∧ 2 * ipXY ^ 2 = normSqX * normSqY := by
  grind

end Theorem1
end CopositiveAngles
