/-!
# Ordered Field Core and Finite-List Algebraic Inequalities (Pure Init, Lean 4.36.0)

Zero external dependencies (no Mathlib). Built directly on Lean 4.36.0's core
`Lean.Grind.Field` and `Lean.Grind.OrderedRing` interfaces.
-/

namespace CopositiveAngles

section OrderedFieldLemmas
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]

theorem mul_nonneg_of_nonneg {a b : α} (ha : (0 : α) ≤ a) (hb : (0 : α) ≤ b) : (0 : α) ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT α] in
theorem mul_pos_of_pos {a b : α} (ha : (0 : α) < a) (hb : (0 : α) < b) : (0 : α) < a * b :=
  Lean.Grind.OrderedRing.mul_pos ha hb

theorem sq_nonneg (a : α) : (0 : α) ≤ a ^ 2 := by
  have hsq : a ^ 2 = a * a := by grind
  rw [hsq]
  cases Std.IsLinearOrder.le_total (0 : α) a with
  | inl h => exact mul_nonneg_of_nonneg h h
  | inr h =>
    have hn : (0 : α) ≤ -a := by grind
    have hmul := mul_nonneg_of_nonneg hn hn
    grind

theorem sq_pos_of_ne_zero {a : α} (ha : a ≠ 0) : (0 : α) < a ^ 2 := by
  have hsq : a ^ 2 = a * a := by grind
  rw [hsq]
  cases Std.IsLinearOrder.le_total (0 : α) a with
  | inl h =>
    have hlt : (0 : α) < a := by grind
    exact mul_pos_of_pos hlt hlt
  | inr h =>
    have hn : (0 : α) < -a := by grind
    have hmul := mul_pos_of_pos hn hn
    grind

theorem mul_le_mul_nonneg_left {a b c : α} (h : a ≤ b) (hc : (0 : α) ≤ c) : c * a ≤ c * b := by
  have hd : (0 : α) ≤ b - a := by grind
  have hm := mul_nonneg_of_nonneg hc hd
  grind

theorem mul_le_mul_nonneg_right {a b c : α} (h : a ≤ b) (hc : (0 : α) ≤ c) : a * c ≤ b * c := by
  have h1 := mul_le_mul_nonneg_left h hc
  grind

theorem mul_lt_mul_pos_left {a b c : α} (h : a < b) (hc : (0 : α) < c) : c * a < c * b := by
  have hd : (0 : α) < b - a := by grind
  have hm := mul_pos_of_pos hc hd
  grind

theorem mul_lt_mul_pos_right {a b c : α} (h : a < b) (hc : (0 : α) < c) : a * c < b * c := by
  have h1 := mul_lt_mul_pos_left h hc
  grind

theorem inv_pos_of_pos {a : α} (ha : (0 : α) < a) : (0 : α) < a⁻¹ := by
  cases Std.IsLinearOrder.le_total (0 : α) a⁻¹ with
  | inl hle =>
    by_cases heq : a⁻¹ = 0
    · exfalso; have h1 : a⁻¹ * a = 1 := by grind
      grind
    · grind
  | inr hle =>
    exfalso
    have h0 := mul_le_mul_nonneg_right hle (by grind : (0 : α) ≤ a)
    have h1 : a⁻¹ * a = 1 := by grind
    grind

theorem div_pos_of_pos {a b : α} (ha : (0 : α) < a) (hb : (0 : α) < b) : (0 : α) < a / b := by
  have h : a / b = a * b⁻¹ := by grind
  rw [h]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem div_nonneg_of_nonneg_pos {a b : α} (ha : (0 : α) ≤ a) (hb : (0 : α) < b) : (0 : α) ≤ a / b := by
  have h : a / b = a * b⁻¹ := by grind
  rw [h]
  exact mul_nonneg_of_nonneg ha (by have := inv_pos_of_pos hb; grind)

theorem div_le_iff_le_mul {a b c : α} (hc : (0 : α) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_nonneg_right h (by grind : (0 : α) ≤ c)
    have h2 : (a / c) * c = a := by grind
    grind
  · intro h
    have hinv : (0 : α) ≤ c⁻¹ := by have := inv_pos_of_pos hc; grind
    have h1 := mul_le_mul_nonneg_right h hinv
    have h2 : a * c⁻¹ = a / c := by grind
    have h3 : (b * c) * c⁻¹ = b := by grind
    grind

theorem div_lt_iff_lt_mul {a b c : α} (hc : (0 : α) < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_pos_right h hc
    have h2 : (a / c) * c = a := by grind
    grind
  · intro h
    have hinv : (0 : α) < c⁻¹ := inv_pos_of_pos hc
    have h1 := mul_lt_mul_pos_right h hinv
    have h2 : a * c⁻¹ = a / c := by grind
    have h3 : (b * c) * c⁻¹ = b := by grind
    grind

theorem div_mul_cancel_of_ne_zero {a b : α} (hb : b ≠ 0) : (a / b) * b = a := by
  have h1 : a / b = a * b⁻¹ := by grind
  have h2 : b⁻¹ * b = 1 := by grind
  grind

theorem sq_le_sq_of_le_nonneg {a b : α} (ha : (0 : α) ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hm := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ b - a) (by grind : (0 : α) ≤ b + a)
  grind

theorem sq_lt_sq_of_lt_nonneg {a b : α} (ha : (0 : α) ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  have hm := mul_pos_of_pos (by grind : (0 : α) < b - a) (by grind : (0 : α) < b + a)
  grind

theorem eq_zero_of_mul_eq_zero_left {a b : α} (ha : (0 : α) < a) (h : a * b = 0) : b = 0 := by
  have ha_ne : a ≠ 0 := by grind
  have hinv : a⁻¹ * a = 1 := by grind
  have h1 : a⁻¹ * (a * b) = 0 := by grind
  grind

theorem eq_of_sq_sub_eq_zero {a b : α} (h : (a - b) ^ 2 = 0) : a = b := by
  by_cases heq : a = b
  · exact heq
  · exfalso
    have hpos := sq_pos_of_ne_zero (by grind : a - b ≠ 0)
    grind

theorem six_sum_eq_zero {a b c d e f : α}
    (ha : (0 : α) ≤ a) (hb : (0 : α) ≤ b) (hc : (0 : α) ≤ c)
    (hd : (0 : α) ≤ d) (he : (0 : α) ≤ e) (hf : (0 : α) ≤ f)
    (h : a + b + c + d + e + f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  grind

theorem lt_of_sq_lt_sq_nonneg {a b : α} (ha : (0 : α) ≤ a) (hb : (0 : α) ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  cases Std.IsLinearOrder.le_total b a with
  | inl hle =>
    exfalso
    have hm := mul_nonneg_of_nonneg (by grind : (0 : α) ≤ a - b) (by grind : (0 : α) ≤ a + b)
    grind
  | inr hle =>
    by_cases heq : a = b
    · grind
    · grind

theorem am_gm_2 (a b : α) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h := sq_nonneg (a - b)
  grind

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
/-- Exact polynomial identity for (3/4, 1/4) weighted AM-GM: 27*(u + v)^4 >= 256 * u^3 * v. -/
theorem weighted_am_gm_3_1_identity (u v : α) :
    27 * (u + v) ^ 4 - 256 * u ^ 3 * v =
    (u - 3 * v) ^ 2 * (27 * u ^ 2 + 14 * u * v + 3 * v ^ 2) := by
  grind

theorem weighted_am_gm_3_1 {u v : α} (hu : (0 : α) ≤ u) (hv : (0 : α) ≤ v) :
    256 * u ^ 3 * v ≤ 27 * (u + v) ^ 4 := by
  have hid := weighted_am_gm_3_1_identity u v
  have h1 : (0 : α) ≤ (u - 3 * v) ^ 2 := sq_nonneg (u - 3 * v)
  have h2 : (0 : α) ≤ u ^ 2 := sq_nonneg u
  have h3 : (0 : α) ≤ v ^ 2 := sq_nonneg v
  have h4 : (0 : α) ≤ u * v := mul_nonneg_of_nonneg hu hv
  have h5 : (0 : α) ≤ 27 * u ^ 2 + 14 * u * v + 3 * v ^ 2 := by grind
  have h6 := mul_nonneg_of_nonneg h1 h5
  grind

/-- Finite list sums for arbitrary dimension n. -/
def listSum : List α → α
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List α → α
  | [] => 0
  | x :: xs => x ^ 2 + listSumSq xs

def listSumCube : List α → α
  | [] => 0
  | x :: xs => x ^ 3 + listSumCube xs

def listNatCast : Nat → α
  | 0 => 0
  | n + 1 => listNatCast n + 1

theorem listNatCast_nonneg (n : Nat) : (0 : α) ≤ listNatCast n := by
  induction n with
  | zero => simp [listNatCast]
  | succ k ih => simp [listNatCast]; grind

theorem listSum_nonneg {xs : List α} (h : ∀ x ∈ xs, (0 : α) ≤ x) : (0 : α) ≤ listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons a t ih =>
    have ha : (0 : α) ≤ a := h a (by simp)
    have ht : (0 : α) ≤ listSum t := ih (fun x hx => h x (by simp [hx]))
    simp [listSum]; grind

theorem listSumSq_nonneg (xs : List α) : (0 : α) ≤ listSumSq xs := by
  induction xs with
  | nil => simp [listSumSq]
  | cons a t ih =>
    have ha := sq_nonneg a
    simp [listSumSq]; grind

theorem listSumCube_nonneg {xs : List α} (h : ∀ x ∈ xs, (0 : α) ≤ x) : (0 : α) ≤ listSumCube xs := by
  induction xs with
  | nil => simp [listSumCube]
  | cons a t ih =>
    have ha : (0 : α) ≤ a := h a (by simp)
    have ha3 : (0 : α) ≤ a ^ 3 := by
      have h2 := sq_nonneg a
      have h3 := mul_nonneg_of_nonneg ha h2
      grind
    have ht : (0 : α) ≤ listSumCube t := ih (fun x hx => h x (by simp [hx]))
    simp [listSumCube]; grind

theorem listSumSq_le_sq_listSum {xs : List α} (h : ∀ x ∈ xs, (0 : α) ≤ x) :
    listSumSq xs ≤ (listSum xs) ^ 2 := by
  induction xs with
  | nil => simp [listSumSq, listSum]; grind
  | cons a t ih =>
    have ha : (0 : α) ≤ a := h a (by simp)
    have ht_all : ∀ x ∈ t, (0 : α) ≤ x := fun x hx => h x (by simp [hx])
    have htsum : (0 : α) ≤ listSum t := listSum_nonneg ht_all
    have htih := ih ht_all
    have hprod : (0 : α) ≤ a * listSum t := mul_nonneg_of_nonneg ha htsum
    simp [listSumSq, listSum]; grind

theorem listSumCube_le_listSumSq {xs : List α} (h0 : ∀ x ∈ xs, (0 : α) ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    listSumCube xs ≤ listSumSq xs := by
  induction xs with
  | nil => simp [listSumCube, listSumSq]
  | cons a t ih =>
    have ha0 : (0 : α) ≤ a := h0 a (by simp)
    have ha1 : a ≤ 1 := h1 a (by simp)
    have ha2 : (0 : α) ≤ a ^ 2 := sq_nonneg a
    have hdiff : (0 : α) ≤ a ^ 2 * (1 - a) := mul_nonneg_of_nonneg ha2 (by grind)
    have ht := ih (fun x hx => h0 x (by simp [hx])) (fun x hx => h1 x (by simp [hx]))
    simp [listSumCube, listSumSq]; grind

/-- Cauchy-Schwarz for a single list: (sum x_i)^2 <= len(xs) * sum x_i^2. -/
theorem list_cauchy_schwarz_ones (xs : List α) :
    (listSum xs) ^ 2 ≤ listNatCast xs.length * listSumSq xs := by
  induction xs with
  | nil => simp [listSum, listSumSq, listNatCast]; grind
  | cons a t ih =>
    -- Induction step via identity:
    -- (k + 1)*(a^2 + S2) - (a + S1)^2 = (k*S2 - S1^2) + (k*a^2 - 2*a*S1 + S2)?
    -- Wait: sum_{x in t} (a - x)^2 = k*a^2 - 2*a*S1 + S2 >= 0!
    -- Even better: prove k*a^2 - 2*a*S1 + S2 >= 0 directly by induction on t!
    have haux : ∀ (ys : List α), (0 : α) ≤ listNatCast ys.length * a ^ 2 - 2 * a * listSum ys + listSumSq ys := by
      intro ys
      induction ys with
      | nil => simp [listNatCast, listSum, listSumSq]; grind
      | cons b u ihu =>
        have hsq := sq_nonneg (a - b)
        simp [listNatCast, listSum, listSumSq]
        grind
    have hstep := haux t
    simp [listNatCast, listSum, listSumSq]
    grind

/-- Cauchy-Schwarz for moments 1, 2, 3: (sum y_j^2)^2 <= (sum y_j) * (sum y_j^3) for y_j >= 0. -/
theorem list_cauchy_schwarz_1_2_3 {ys : List α} (h : ∀ y ∈ ys, (0 : α) ≤ y) :
    (listSumSq ys) ^ 2 ≤ listSum ys * listSumCube ys := by
  induction ys with
  | nil => simp [listSum, listSumSq, listSumCube]; grind
  | cons a t ih =>
    have ha : (0 : α) ≤ a := h a (by simp)
    have ht_all : ∀ y ∈ t, (0 : α) ≤ y := fun y hy => h y (by simp [hy])
    have htih := ih ht_all
    -- Cross term: a * listSumCube t + a^3 * listSum t - 2 * a^2 * listSumSq t
    -- = sum_{y in t} a * y * (a - y)^2 >= 0!
    have hcross : ∀ (us : List α), (∀ y ∈ us, (0 : α) ≤ y) →
        2 * a ^ 2 * listSumSq us ≤ a * listSumCube us + a ^ 3 * listSum us := by
      intro us hus
      induction us with
      | nil => simp [listSum, listSumSq, listSumCube]; grind
      | cons b v ihv =>
        have hb : (0 : α) ≤ b := hus b (by simp)
        have hv := ihv (fun y hy => hus y (by simp [hy]))
        have hterm1 : (0 : α) ≤ a * b := mul_nonneg_of_nonneg ha hb
        have hterm2 : (0 : α) ≤ (a - b) ^ 2 := sq_nonneg (a - b)
        have hterm := mul_nonneg_of_nonneg hterm1 hterm2
        simp [listSum, listSumSq, listSumCube]; grind
    have hc := hcross t ht_all
    simp [listSum, listSumSq, listSumCube]; grind

end OrderedFieldLemmas

theorem forall_fin5 {P : Fin 5 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (i : Fin 5) : P i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

theorem forall_fin8 {P : Fin 8 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩)
    (i : Fin 8) : P i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

end CopositiveAngles
