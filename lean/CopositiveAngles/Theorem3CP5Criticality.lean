import CopositiveAngles.OrdFieldCore

/-!
# Theorem 3: Explicit CP_5-Certified KKT Criticality of (P_{C_5}, A(C_5)) in COP_5
# (Pure Init, Lean 4.36.0)

Directly proves entry-by-entry over any ordered field `α` containing `s5 > 0` with `s5^2 = 5`:
1. Exact spectral projector identities for `P_5 = (-A(C_5))_+`
2. Explicit rank-1 nonnegative (`CP_5`) factorizations of BOTH KKT multipliers `M_1 = 5(P_5 + c0 A_5)`
   and `M_2 = 10(A_5 + P_5)`
3. Exact complementary slackness `<A_5, M_1> = 0`, `<P_5, M_2> = 0`
4. Direct L3 proof that `<H, M_1> >= 0` and `<H, M_2> >= 0` for EVERY copositive matrix `H in COP_5`!
-/

namespace CopositiveAngles

section Theorem3
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]

abbrev Mat5 (α : Type) := Fin 5 → Fin 5 → α
abbrev Vec5 (α : Type) := Fin 5 → α

def sum5 (f : Fin 5 → α) : α :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩

def matIp5 (A B : Mat5 α) : α :=
  sum5 fun i => sum5 fun j => A i j * B i j

def matMul5 (A B : Mat5 α) : Mat5 α :=
  fun i j => sum5 fun k => A i k * B k j

def quadForm5 (H : Mat5 α) (v : Vec5 α) : α :=
  sum5 fun i => sum5 fun j => H i j * v i * v j

/-- Definition of a 5x5 copositive matrix `H in COP_5`: `v^T H v >= 0` for all `v >= 0`. -/
def IsCopositive5 (H : Mat5 α) : Prop :=
  ∀ v : Vec5 α, (∀ i : Fin 5, (0 : α) ≤ v i) → (0 : α) ≤ quadForm5 H v

/-- Rank-1 outer product `v v^T`. -/
def outer5 (v : Vec5 α) : Mat5 α := fun i j => v i * v j

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
/-- Fundamental duality lemma: `<H, v v^T> = v^T H v`. -/
theorem matIp5_outer5 (H : Mat5 α) (v : Vec5 α) :
    matIp5 H (outer5 v) = quadForm5 H v := by
  unfold matIp5 outer5 quadForm5 sum5
  grind

def I5 : Mat5 α := fun i j => if i = j then 1 else 0
def J5 : Mat5 α := fun _ _ => 1
def A5 : Mat5 α := fun i j =>
  let d := (i.val + 5 - j.val) % 5
  if d = 1 ∨ d = 4 then 1 else 0
def B5 : Mat5 α := fun i j =>
  let d := (i.val + 5 - j.val) % 5
  if d = 2 ∨ d = 3 then 1 else 0

def P5 (s5 : α) : Mat5 α := fun i j =>
  ((1 + s5) / 5) * I5 i j - ((3 + s5) / 10) * A5 i j + ((1 : α) / 5) * B5 i j

/-- Exact spectral projector identities: `P_5 A_5 = -((s5+1)/2) P_5` and `P_5^2 = ((s5+1)/2) P_5`. -/
theorem c5_spectral_projector_identities {s5 : α} (hs5 : s5 ^ 2 = 5) :
    (∀ i j : Fin 5, matMul5 (P5 s5) A5 i j = -((s5 + 1) / 2) * P5 s5 i j) ∧
    (∀ i j : Fin 5, matMul5 (P5 s5) (P5 s5) i j = ((s5 + 1) / 2) * P5 s5 i j) ∧
    matIp5 A5 (A5 : Mat5 α) = 10 ∧
    matIp5 (P5 s5) (P5 s5) = 3 + s5 ∧
    matIp5 A5 (P5 s5) = -(3 + s5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply forall_fin5 <;> (apply forall_fin5 <;> (simp [matMul5, sum5, P5, I5, A5, B5]; grind))
  · apply forall_fin5 <;> (apply forall_fin5 <;> (simp [matMul5, sum5, P5, I5, A5, B5]; grind))
  · simp [matIp5, sum5, A5]; grind
  · simp [matIp5, sum5, P5, I5, A5, B5]; grind
  · simp [matIp5, sum5, P5, I5, A5, B5]; grind

/-- Nonnegative vectors for CP_5 factorization of `M_1 = 5*(P_5 + c0*A_5)`. -/
def eVec5 (k : Fin 5) : Vec5 α := fun i => if i = k then 1 else 0
def edgeBVec5 (k : Fin 5) : Vec5 α := fun i =>
  if i.val = k.val ∨ i.val = (k.val + 2) % 5 then 1 else 0

def M1_target (s5 : α) : Mat5 α := fun i j =>
  5 * (P5 s5 i j + ((3 + s5) / 10) * A5 i j)

def M1_cp (s5 : α) : Mat5 α := fun i j =>
  (s5 - 1) * (sum5 fun k => outer5 (eVec5 k) i j) +
  (sum5 fun k => outer5 (edgeBVec5 k) i j)

/-- Exact CP_5 factorization and complementary slackness for KKT multiplier 1. -/
theorem cp5_multiplier_Y_factorization {s5 : α} :
    (∀ i j : Fin 5, M1_target s5 i j = M1_cp s5 i j) ∧
    matIp5 A5 (M1_target s5) = 0 := by
  constructor
  · apply forall_fin5 <;> (apply forall_fin5 <;> (simp [M1_target, M1_cp, P5, I5, A5, B5, sum5, outer5, eVec5, edgeBVec5]; grind))
  · simp [matIp5, sum5, A5, M1_target, P5, I5, B5]; grind

/-- Nonnegative vectors for CP_5 factorization of `M_2 = 10*(A_5 + P_5) = 10*A_+`. -/
def uOrbit5 (s5 : α) (k : Fin 5) : Vec5 α := fun i =>
  let d := (i.val + 5 - k.val) % 5
  if d = 0 then 1 + s5
  else if d = 1 ∨ d = 4 then 2
  else 0

def ones5 : Vec5 α := fun _ => 1

def M2_target (s5 : α) : Mat5 α := fun i j =>
  10 * (A5 i j + P5 s5 i j)

def M2_cp (s5 : α) : Mat5 α := fun i j =>
  ((s5 - 1) / 4) * (sum5 fun k => outer5 (uOrbit5 s5 k) i j) +
  (3 - s5) * outer5 ones5 i j

/-- Exact CP_5 factorization and complementary slackness for KKT multiplier 2. -/
theorem cp5_multiplier_X_factorization {s5 : α} (hs5 : s5 ^ 2 = 5) :
    (∀ i j : Fin 5, M2_target s5 i j = M2_cp s5 i j) ∧
    matIp5 (P5 s5) (M2_target s5) = 0 := by
  constructor
  · apply forall_fin5 <;> (apply forall_fin5 <;> (simp [M2_target, M2_cp, P5, I5, A5, B5, sum5, outer5, uOrbit5, ones5]; grind))
  · simp [matIp5, sum5, P5, I5, A5, B5, M2_target]; grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
/-- Helper: linearity of `matIp5` in the second argument for a 5-term sum of outer products. -/
theorem matIp5_sum5_outer (H : Mat5 α) (vs : Fin 5 → Vec5 α) :
    matIp5 H (fun i j => sum5 fun k => outer5 (vs k) i j) =
    sum5 fun k => quadForm5 H (vs k) := by
  unfold matIp5 outer5 quadForm5 sum5
  grind

/-- Main L3 KKT Criticality Theorem in COP_5:
    For EVERY copositive matrix `H in COP_5`, BOTH `<H, M_1> >= 0` and `<H, M_2> >= 0`,
    while `<A_5, M_1> = 0` and `<P_5, M_2> = 0`. -/
theorem cp5_kkt_criticality_in_cop5 {s5 : α} (hs5_pos : (0 : α) < s5) (hs5 : s5 ^ 2 = 5)
    (H : Mat5 α) (hH : IsCopositive5 H) :
    (0 : α) ≤ matIp5 H (M1_target s5) ∧ (0 : α) ≤ matIp5 H (M2_target s5) := by
  -- Bounds 2 < s5 < 3 (since 2^2 = 4 < 5 < 9 = 3^2)
  have hs5_gt2 : (2 : α) < s5 := by
    cases Std.IsLinearOrder.le_total s5 2 with
    | inl h =>
      have hm := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ s5)
      have hm2 := mul_le_mul_nonneg_left h (by grind : (0 : α) ≤ (2 : α))
      grind
    | inr h =>
      by_cases heq : s5 = 2
      · grind
      · grind
  have hs5_lt3 : s5 < 3 := by
    cases Std.IsLinearOrder.le_total 3 s5 with
    | inl h =>
      have hm := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ s5)
      have hm2 := mul_le_mul_nonneg_left h (by grind : (0 : α) ≤ (3 : α))
      grind
    | inr h =>
      by_cases heq : s5 = 3
      · grind
      · grind
  have ⟨hM1_eq, _⟩ := cp5_multiplier_Y_factorization (s5 := s5)
  have ⟨hM2_eq, _⟩ := cp5_multiplier_X_factorization hs5
  have hM1_ip : matIp5 H (M1_target s5) =
      (s5 - 1) * (sum5 fun k => quadForm5 H (eVec5 k)) +
      (sum5 fun k => quadForm5 H (edgeBVec5 k)) := by
    have hfun : M1_target s5 = M1_cp s5 := funext fun i => funext fun j => hM1_eq i j
    rw [hfun]
    unfold M1_cp matIp5 outer5 quadForm5 sum5
    grind
  have hM2_ip : matIp5 H (M2_target s5) =
      ((s5 - 1) / 4) * (sum5 fun k => quadForm5 H (uOrbit5 s5 k)) +
      (3 - s5) * quadForm5 H ones5 := by
    have hfun : M2_target s5 = M2_cp s5 := funext fun i => funext fun j => hM2_eq i j
    rw [hfun]
    unfold M2_cp matIp5 outer5 quadForm5 sum5
    grind
  have he_nn : ∀ k : Fin 5, (0 : α) ≤ quadForm5 H (eVec5 k) := by
    intro k; apply hH; intro i; unfold eVec5; split <;> grind
  have hb_nn : ∀ k : Fin 5, (0 : α) ≤ quadForm5 H (edgeBVec5 k) := by
    intro k; apply hH; intro i; unfold edgeBVec5; split <;> grind
  have hu_nn : ∀ k : Fin 5, (0 : α) ≤ quadForm5 H (uOrbit5 s5 k) := by
    intro k; apply hH; intro i; unfold uOrbit5
    dsimp only
    split
    · grind
    · split <;> grind
  have ho_nn : (0 : α) ≤ quadForm5 H ones5 := by
    apply hH; intro i; unfold ones5; grind
  constructor
  · rw [hM1_ip]
    have hs1 : (0 : α) ≤ sum5 fun k => quadForm5 H (eVec5 k) := by
      unfold sum5
      have := he_nn ⟨0, by decide⟩; have := he_nn ⟨1, by decide⟩
      have := he_nn ⟨2, by decide⟩; have := he_nn ⟨3, by decide⟩; have := he_nn ⟨4, by decide⟩
      grind
    have hs2 : (0 : α) ≤ sum5 fun k => quadForm5 H (edgeBVec5 k) := by
      unfold sum5
      have := hb_nn ⟨0, by decide⟩; have := hb_nn ⟨1, by decide⟩
      have := hb_nn ⟨2, by decide⟩; have := hb_nn ⟨3, by decide⟩; have := hb_nn ⟨4, by decide⟩
      grind
    have hm := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ s5 - 1) hs1
    grind
  · rw [hM2_ip]
    have hs3 : (0 : α) ≤ sum5 fun k => quadForm5 H (uOrbit5 s5 k) := by
      unfold sum5
      have := hu_nn ⟨0, by decide⟩; have := hu_nn ⟨1, by decide⟩
      have := hu_nn ⟨2, by decide⟩; have := hu_nn ⟨3, by decide⟩; have := hu_nn ⟨4, by decide⟩
      grind
    have hm1 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ (s5 - 1) / 4) hs3
    have hm2 := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ 3 - s5) ho_nn
    grind

/-- Frobenius Cauchy-Schwarz on 5x5 matrices (zero roots!): `(matIp5 X Y)^2 <= matIp5 X X * matIp5 Y Y`. -/
theorem matIp5_cauchy_schwarz (X Y : Mat5 α) :
    (matIp5 X Y) ^ 2 ≤ matIp5 X X * matIp5 Y Y := by
  -- Use nonnegativity of `matIp5 (t*X - Y) (t*X - Y) >= 0` for `t = matIp5 X Y / matIp5 X X`, or direct sum of squares!
  have hnorm_nn : ∀ Z : Mat5 α, (0 : α) ≤ matIp5 Z Z := by
    intro Z
    unfold matIp5 sum5
    have hsq : ∀ i j : Fin 5, (0 : α) ≤ Z i j * Z i j := fun i j => by have := sq_nonneg (Z i j); grind
    have hrow : ∀ i : Fin 5, (0 : α) ≤
        Z i ⟨0, by decide⟩ * Z i ⟨0, by decide⟩ + Z i ⟨1, by decide⟩ * Z i ⟨1, by decide⟩ +
        Z i ⟨2, by decide⟩ * Z i ⟨2, by decide⟩ + Z i ⟨3, by decide⟩ * Z i ⟨3, by decide⟩ +
        Z i ⟨4, by decide⟩ * Z i ⟨4, by decide⟩ := by
      intro i
      have := hsq i ⟨0, by decide⟩; have := hsq i ⟨1, by decide⟩
      have := hsq i ⟨2, by decide⟩; have := hsq i ⟨3, by decide⟩; have := hsq i ⟨4, by decide⟩
      grind
    have := hrow ⟨0, by decide⟩; have := hrow ⟨1, by decide⟩
    have := hrow ⟨2, by decide⟩; have := hrow ⟨3, by decide⟩; have := hrow ⟨4, by decide⟩
    grind
  by_cases hX0 : matIp5 X X = 0
  · -- If matIp5 X X = 0, then every entry X i j = 0, so matIp5 X Y = 0!
    have hentry0 : ∀ i j : Fin 5, X i j = 0 := by
      have hsq : ∀ i j : Fin 5, (0 : α) ≤ X i j * X i j := fun i j => by have := sq_nonneg (X i j); grind
      have hsum : (sum5 fun i => sum5 fun j => X i j * X i j) = 0 := hX0
      have hrow_nn : ∀ i : Fin 5, (0 : α) ≤ sum5 fun j => X i j * X i j := by
        intro i; unfold sum5
        have := hsq i ⟨0, by decide⟩; have := hsq i ⟨1, by decide⟩
        have := hsq i ⟨2, by decide⟩; have := hsq i ⟨3, by decide⟩; have := hsq i ⟨4, by decide⟩
        grind
      have hrow0 : ∀ i : Fin 5, (sum5 fun j => X i j * X i j) = 0 := by
        have hsum5 : (sum5 fun j => X ⟨0, by decide⟩ j * X ⟨0, by decide⟩ j) +
            (sum5 fun j => X ⟨1, by decide⟩ j * X ⟨1, by decide⟩ j) +
            (sum5 fun j => X ⟨2, by decide⟩ j * X ⟨2, by decide⟩ j) +
            (sum5 fun j => X ⟨3, by decide⟩ j * X ⟨3, by decide⟩ j) +
            (sum5 fun j => X ⟨4, by decide⟩ j * X ⟨4, by decide⟩ j) = 0 := hsum
        have r0 := hrow_nn ⟨0, by decide⟩; have r1 := hrow_nn ⟨1, by decide⟩
        have r2 := hrow_nn ⟨2, by decide⟩; have r3 := hrow_nn ⟨3, by decide⟩; have r4 := hrow_nn ⟨4, by decide⟩
        apply forall_fin5 <;> grind
      intro i j
      have hr := hrow0 i
      unfold sum5 at hr
      have c0 := hsq i ⟨0, by decide⟩; have c1 := hsq i ⟨1, by decide⟩
      have c2 := hsq i ⟨2, by decide⟩; have c3 := hsq i ⟨3, by decide⟩; have c4 := hsq i ⟨4, by decide⟩
      have hsq0 : X i j * X i j = 0 := by
        revert j; apply forall_fin5 <;> grind
      by_cases hne : X i j = 0
      · exact hne
      · exfalso; have := sq_pos_of_ne_zero hne; grind
    have hip0 : matIp5 X Y = 0 := by
      unfold matIp5 sum5
      simp [hentry0]
      grind
    rw [hip0, hX0]; grind
  · have hXpos : (0 : α) < matIp5 X X := by have := hnorm_nn X; grind
    let t := matIp5 X Y / matIp5 X X
    let Z : Mat5 α := fun i j => t * X i j - Y i j
    have hZ : (0 : α) ≤ matIp5 Z Z := hnorm_nn Z
    have hexp : matIp5 Z Z = t ^ 2 * matIp5 X X - 2 * t * matIp5 X Y + matIp5 Y Y := by
      unfold Z matIp5 sum5; grind
    rw [hexp] at hZ
    have hmul := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ matIp5 X X) hZ
    have ht_eq : t * matIp5 X X = matIp5 X Y := div_mul_cancel_of_ne_zero hX0
    have hsimp : matIp5 X X * (t ^ 2 * matIp5 X X - 2 * t * matIp5 X Y + matIp5 Y Y) =
        (t * matIp5 X X) ^ 2 - 2 * (t * matIp5 X X) * matIp5 X Y + matIp5 X X * matIp5 Y Y := by
      grind
    rw [ht_eq] at hsimp
    rw [hsimp] at hmul
    grind

/-- L3 Global Nash Equilibrium Theorem in COP_5 (zero roots!):
    For EVERY copositive matrix `H in COP_5`:
    (1) If `<H, A_5> <= 0`, then `<H, A_5>^2 <= ((3+s5)/10) * ||H||^2 * ||A_5||^2`;
    (2) If `<H, P_5> <= 0`, then `<H, P_5>^2 <= ((3+s5)/10) * ||H||^2 * ||P_5||^2`. -/
theorem cp5_global_nash_bounds {s5 : α} (hs5_pos : (0 : α) < s5) (hs5 : s5 ^ 2 = 5)
    (H : Mat5 α) (hH : IsCopositive5 H) :
    let c0 := (3 + s5) / 10
    (matIp5 H A5 ≤ 0 → (matIp5 H A5) ^ 2 ≤ c0 * matIp5 H H * matIp5 A5 (A5 : Mat5 α)) ∧
    (matIp5 H (P5 s5) ≤ 0 → (matIp5 H (P5 s5)) ^ 2 ≤ c0 * matIp5 H H * matIp5 (P5 s5) (P5 s5)) := by
  have ⟨hM1, hM2⟩ := cp5_kkt_criticality_in_cop5 hs5_pos hs5 H hH
  have ⟨_, _, hA2, hP2, _⟩ := c5_spectral_projector_identities (α := α) hs5
  let c0 := (3 + s5) / 10
  have hM1_lin : matIp5 H (M1_target s5) = 5 * (matIp5 H (P5 s5) + c0 * matIp5 H A5) := by
    unfold M1_target matIp5 sum5; grind
  have hM2_lin : matIp5 H (M2_target s5) = 10 * (matIp5 H A5 + matIp5 H (P5 s5)) := by
    unfold M2_target matIp5 sum5; grind
  constructor
  · intro hHA_le
    have hle : -(matIp5 H A5) ≤ matIp5 H (P5 s5) := by grind
    have hsq1 : (matIp5 H A5) ^ 2 ≤ (matIp5 H (P5 s5)) ^ 2 := by
      have h := sq_le_sq_of_le_nonneg (by grind : (0 : α) ≤ -(matIp5 H A5)) hle
      grind
    have hcs := matIp5_cauchy_schwarz H (P5 s5)
    rw [hP2] at hcs
    rw [hA2]
    grind
  · intro hHP_le
    have hle : -(matIp5 H (P5 s5)) ≤ c0 * matIp5 H A5 := by grind
    have hsq1 : (matIp5 H (P5 s5)) ^ 2 ≤ (c0 * matIp5 H A5) ^ 2 := by
      have h := sq_le_sq_of_le_nonneg (by grind : (0 : α) ≤ -(matIp5 H (P5 s5))) hle
      grind
    have hcs := matIp5_cauchy_schwarz H A5
    rw [hA2] at hcs
    have hc0_sq : (0 : α) ≤ c0 ^ 2 := sq_nonneg c0
    have hmul := mul_le_mul_nonneg_left hcs hc0_sq
    rw [hP2]
    grind

end Theorem3
end CopositiveAngles
