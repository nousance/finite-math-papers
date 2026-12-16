module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Three independent blocks of a random binary sum

Finite Fourier estimates for three independent blocks. All probabilities
are normalized counts. Write ε = δ/2, U = 2^(Ck), ρ = 2^(-Ak).

* `three_block` combines `tuple_tail` and Parseval for arbitrary random
  maps satisfying `TupleBound`.
* `binary_tuple_bound` verifies both counting inputs by linear algebra
  over the binary field and repeated doubling in the group.
* `binary_three_block` gives the two finite error terms and
  `binary_small_corank` gives (2) with explicit cutoffs.
-/

noncomputable section
namespace Smooth
open Finset
open scoped BigOperators Classical ComplexConjugate

variable {X Y Z G Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype G] [Fintype Ω]
variable {s : ℕ} {ε U ρ : ℝ}

def flag (p : Prop) : ℝ := if p then 1 else 0

def pr (p : X → Prop) : ℝ := 𝔼 x, flag (p x)

lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag, hp, h hp]
  · simpa [flag, hp] using flag_nonneg q

lemma pr_nonneg (p : X → Prop) : 0 ≤ pr p :=
  expect_nonneg fun _ _ => flag_nonneg _

lemma pr_mono {p q : X → Prop} (h : ∀ x, p x → q x) : pr p ≤ pr q := by
  exact expect_le_expect fun x _ => flag_mono (h x)

lemma pr_prod (p : X × Y → Prop) :
    pr p = 𝔼 x, pr fun y => p (x, y) := by
  unfold pr
  rw [← univ_product_univ, expect_product]

lemma pr_union (p : X → Y → Prop) {b : ℝ} (h : ∀ y, pr (fun x => p x y) ≤ b) :
    pr (fun x => ∃ y, p x y) ≤ Fintype.card Y * b := by
  calc
    _ ≤ 𝔼 x, ∑ y, flag (p x y) := by
      apply expect_le_expect
      intro x _
      by_cases he : ∃ y, p x y
      · obtain ⟨y, hy⟩ := he
        have hsingle := single_le_sum (s := univ) (f := fun y => flag (p x y))
          (fun _ _ => flag_nonneg _) (mem_univ y)
        simpa [flag, hy, show ∃ y, p x y from ⟨y, hy⟩] using hsingle
      · simp [flag, he]
    _ = ∑ y, pr (fun x => p x y) := expect_sum_comm _ _ _
    _ ≤ ∑ _ : Y, b := sum_le_sum fun y _ => h y
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The two counting inputs for a random family of maps from a finite set. -/
structure TupleBound (s : ℕ) (V : Ω → X → G) (good : (Fin s → X) → Prop) : Prop where
  many : ∀ p : X → Prop, 2 ^ (s + 1) ≤ Fintype.card X * pr p →
    (Fintype.card X * pr p / 2) ^ s ≤ ∑ t, flag (good t ∧ ∀ j, p (t j))
  uniform : ∀ t, good t → ∀ D : G → Prop,
    pr (fun ω => ∀ j, D (V ω (t j))) ≤ (pr D) ^ s

/-- Count the independent tuples twice. This also covers the case s = 0. -/
theorem tuple_tail [Nonempty X] {V : Ω → X → G} {good : (Fin s → X) → Prop}
    (h : TupleBound s V good) (D : G → Prop) {τ : ℝ} (hτ : 0 < τ)
    (hsize : 2 ^ (s + 1) ≤ Fintype.card X * τ) :
    pr (fun ω => τ < pr (fun x => D (V ω x))) ≤ (2 * pr D / τ) ^ s := by
  let p := fun (ω : Ω) (x : X) => D (V ω x)
  let count := fun (ω : Ω) (t : Fin s → X) => flag (good t ∧ ∀ j, p ω (t j))
  have hX : 0 < (Fintype.card X : ℝ) := by positivity
  have hp : 0 < (Fintype.card X * τ / 2) ^ s := by positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 𝔼 ω, flag (τ < pr (p ω)) * (Fintype.card X * τ / 2) ^ s :=
      expect_mul _ _ _
    _ ≤ 𝔼 ω, ∑ t, count ω t := by
      apply expect_le_expect
      intro ω _
      by_cases hb : τ < pr (p ω)
      · rw [flag, ite_eq_left hb, one_mul]
        have hl := mul_le_mul_of_nonneg_left hb.le hX.le
        exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hl (by norm_num)) s).trans
          (h.many (p ω) (hsize.trans hl))
      · rw [flag, ite_eq_right hb, zero_mul]
        exact sum_nonneg fun _ _ => flag_nonneg _
    _ = ∑ t, 𝔼 ω, count ω t := expect_sum_comm _ _ _
    _ ≤ ∑ _ : Fin s → X, (pr D) ^ s := by
      apply sum_le_sum
      intro t _
      by_cases hg : good t
      · exact (pr_mono (fun ω (he : good t ∧ ∀ j, p ω (t j)) => he.2)).trans (h.uniform t hg D)
      · simp only [count, flag, hg, false_and, ite_false, expect_const_zero]
        exact pow_nonneg (pr_nonneg _) _
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ← mul_pow, ← mul_pow]
      congr 1
      field_simp

variable [AddCommGroup G]

/-- Density relative to uniform measure on G. -/
def density (v : X → G) (z : G) : ℝ :=
  Fintype.card G * pr fun x => v x = z

/-- Convolution by a uniform sample from another block. -/
def smear (f : G → ℝ) (v : X → G) (z : G) : ℝ :=
  𝔼 x, f (z - v x)

omit [Fintype G] in
lemma smear_le [Nonempty X] (v : X → G) {f : G → ℝ} (h : ∀ z, f z ≤ U) (z : G) :
    smear f v z ≤ U := expect_le univ_nonempty fun _ _ => h _

lemma density_nonneg (v : X → G) (z : G) : 0 ≤ density v z :=
  mul_nonneg (by positivity) (pr_nonneg _)

omit [AddCommGroup G] in
lemma pr_singleton (z : G) : pr (fun y => y = z) = 1 / Fintype.card G := by
  simp [pr, flag]

lemma density_mean [Nonempty X] (v : X → G) : 𝔼 z, density v z = 1 := by
  unfold density pr
  rw [← mul_expect, expect_comm]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp [flag, hG]

lemma density_moment [Nonempty X] (v : X → G) (h : ∀ z, density v z ≤ U) :
    𝔼 z, (density v z) ^ 2 ≤ U := by
  calc
    _ ≤ 𝔼 z, U * density v z := by
      apply expect_le_expect
      intro z _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h z) (density_nonneg v z)
    _ = U := by rw [← mul_expect, density_mean, mul_one]

omit [Fintype G] in
/-- A large density after averaging forces many final strings to land in
the translated exceptional set. -/
theorem many_hits [Nonempty X] {f : G → ℝ} (hf : ∀ z, f z ≤ U) (hU : 0 < U)
    (hε : 0 < ε) (v : X → G) (z : G) (h : 1 + 2 * ε < smear f v z) :
    ε / U < pr (fun x => 1 + ε < f (z - v x)) := by
  have hb : smear f v z ≤ 1 + ε + pr (fun x => 1 + ε < f (z - v x)) * U := by
    rw [pr, expect_mul, ← Fintype.expect_const (ι := X) (1 + ε), ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    simp only [Fintype.expect_const]
    unfold flag
    split
    · rw [one_mul]
      linarith [hf (z - v x)]
    · rw [zero_mul, add_zero]
      exact le_of_not_gt ‹_›
  rw [div_lt_iff₀ hU]
  linarith

/-- A quadratic moment estimate controls every translated exceptional set. -/
theorem few_targets {f : G → ℝ} {M : ℝ} (hε : 0 < ε) (z : G)
    (hf : 𝔼 x, (f x - 1) ^ 2 ≤ M) :
    pr (fun y => 1 + ε < f (z - y)) ≤ M / ε ^ 2 := by
  rw [pr, le_div_iff₀ (by positivity), expect_mul]
  refine le_trans ?_ hf
  calc
    _ ≤ 𝔼 y, (f (z - y) - 1) ^ 2 := by
      apply expect_le_expect
      intro y _
      unfold flag
      split
      · rw [one_mul]
        exact pow_le_pow_left₀ hε.le (by linarith) 2
      · rw [zero_mul]
        exact sq_nonneg _
    _ = _ := Fintype.expect_equiv (Equiv.subLeft z) _ _ fun _ => rfl

/-- Initial block of §1. The tuple count applies to each singleton fiber. -/
theorem initial_tail [Nonempty X] {V : Ω → X → G} {good : (Fin s → X) → Prop}
    (h : TupleBound s V good) (hU : 0 < U)
    (hsize : 2 ^ (s + 1) ≤ Fintype.card X * (U / Fintype.card G)) :
    pr (fun ω => ∃ z, U < density (V ω) z) ≤ Fintype.card G * (2 / U) ^ s := by
  apply pr_union (fun ω z => U < density (V ω) z)
  intro z
  have hG : 0 < (Fintype.card G : ℝ) := by positivity
  refine le_trans ?_ (le_trans (tuple_tail h (fun y => y = z) (div_pos hU hG) hsize) ?_)
  · apply pr_mono
    intro ω he
    exact (div_lt_iff₀' hG).mpr he
  · rw [pr_singleton]
    exact le_of_eq (congrArg (· ^ s) (by field_simp))

/-- Final block, conditional on any fixed middle density satisfying the
pointwise and quadratic bounds. -/
theorem final_tail [Nonempty X] {V : Ω → X → G} {good : (Fin s → X) → Prop}
    (h : TupleBound s V good) (hU : 0 < U) (hε : 0 < ε)
    (hsize : 2 ^ (s + 1) ≤ Fintype.card X * (ε / U))
    {f : G → ℝ} (hsup : ∀ z, f z ≤ U) (hmoment : 𝔼 z, (f z - 1) ^ 2 ≤ ρ ^ 2 * U) :
    pr (fun ω => ∃ z, 1 + 2 * ε < smear f (V ω) z) ≤
      Fintype.card G * (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ s := by
  apply pr_union (fun ω z => 1 + 2 * ε < smear f (V ω) z)
  intro z
  let D := fun y => 1 + ε < f (z - y)
  have hτ := div_pos hε hU
  refine le_trans ?_ (le_trans (tuple_tail h D hτ hsize) ?_)
  · exact pr_mono fun ω => many_hits hsup hU hε (V ω) z
  · apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (pr_nonneg _)) hτ.le)
    calc
      _ ≤ 2 * (ρ ^ 2 * U / ε ^ 2) / (ε / U) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (few_targets hε z hmoment) (by norm_num)) hτ.le
      _ = _ := by field_simp

/-- Normalization with the positive sign in the character. -/
def coeff (f : G → ℝ) (ψ : AddChar G ℂ) : ℂ :=
  𝔼 z, (f z : ℂ) * ψ z

/-- Parseval with a uniform average in physical space and a sum in the dual. -/
theorem parseval (f : G → ℝ) :
    ∑ ψ : AddChar G ℂ, ‖coeff f ψ‖ ^ 2 = 𝔼 z, f z ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  have hconj (ψ : AddChar G ℂ) :
      conj (coeff f ψ) = 𝔼 z, (f z : ℂ) * (ψ z)⁻¹ := by
    simp only [coeff, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul,
      Complex.conj_ofReal, map_natCast, AddChar.inv_apply_eq_conj]
  calc
    _ = ∑ ψ : AddChar G ℂ, 𝔼 z, 𝔼 w, ψ (z - w) * ((f z : ℂ) * f w) := by
      apply sum_congr rfl
      intro ψ _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hconj, coeff, Fintype.expect_mul_expect]
      apply expect_congr rfl
      intro z _
      apply expect_congr rfl
      intro w _
      rw [AddChar.map_sub_eq_div, div_eq_mul_inv]
      ring
    _ = 𝔼 z, 𝔼 w, (∑ ψ : AddChar G ℂ, ψ (z - w)) * ((f z : ℂ) * f w) := by
      simp_rw [sum_mul, expect_sum_comm]
    _ = _ := by
      apply expect_congr rfl
      intro z _
      simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [expect_boole_mul, Complex.ofReal_pow, sq]

lemma coeff_smear (f : G → ℝ) (v : X → G) (ψ : AddChar G ℂ) :
    coeff (smear f v) ψ = coeff f ψ * (𝔼 x, ψ (v x)) := by
  simp only [coeff, smear, Complex.ofReal_expect, expect_mul, mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (Equiv.subRight (v x))
  intro z
  change (f (z - v x) : ℂ) * ψ z = (f (z - v x) : ℂ) * ψ (z - v x) * ψ (v x)
  rw [mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel]

/-- The hypothesis on the middle block uses its actual character averages. -/
def smallSpectrum (v : X → G) (ρ : ℝ) : Prop :=
  ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖𝔼 x, ψ (v x)‖ ≤ ρ

/-- Mean one kills the constant character exactly. -/
theorem middle_moment [Nonempty Y] {v : Y → G} (hv : smallSpectrum v ρ)
    {f : G → ℝ} (hmean : 𝔼 z, f z = 1) (hm : 𝔼 z, f z ^ 2 ≤ U) :
    𝔼 z, (smear f v z - 1) ^ 2 ≤ ρ ^ 2 * U := by
  have hcoeff (ψ : AddChar G ℂ) :
      coeff (fun z => smear f v z - 1) ψ =
        coeff f ψ * (𝔼 y, ψ (v y)) - (𝔼 z, ψ z) := by
    rw [← coeff_smear]
    simp only [coeff, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, expect_sub_distrib]
  rw [← parseval (fun z => smear f v z - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg ρ))
  rw [← parseval, mul_sum]
  apply sum_le_sum
  intro ψ _
  rw [hcoeff]
  by_cases hψ : ψ = 0
  · have hc : coeff f 0 = 1 := by
      simp only [coeff, AddChar.zero_apply, mul_one, ← Complex.ofReal_expect, hmean,
        Complex.ofReal_one]
    rw [hψ, hc]
    simp only [AddChar.zero_apply, Fintype.expect_const, mul_one, sub_self, norm_zero,
      norm_one, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [AddChar.expect_eq_zero_iff_ne_zero.mpr hψ, sub_zero, norm_mul, mul_pow,
      mul_comm (ρ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv ψ hψ) _) (sq_nonneg _)

lemma pr_le_one [Nonempty X] (p : X → Prop) : pr p ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  unfold flag
  split <;> norm_num

lemma smear_density (v : X → G) (w : Y → G) :
    smear (density v) w = density (fun u : X × Y => v u.1 + w u.2) := by
  funext z
  rw [density, pr_prod]
  simp only [smear, density, pr, mul_expect, ← eq_sub_iff_add_eq]
  rw [expect_comm]

/-- The bad event includes the spectral condition on the middle block. -/
def excess (v : X → G) (w : Y → G) (u : Z → G) (ε ρ : ℝ) : Prop :=
  smallSpectrum w ρ ∧ ∃ z, 1 + 2 * ε < smear (smear (density v) w) u z

/-- Condition on the first two blocks. No restriction on the distribution
of the middle block is needed. -/
theorem three_block {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {V : A → X → G} (W : B → Y → G) {T : C → Z → G}
    {goodX : (Fin s → X) → Prop} {goodZ : (Fin s → Z) → Prop}
    (hV : TupleBound s V goodX) (hT : TupleBound s T goodZ)
    (hU : 0 < U) (hε : 0 < ε)
    (hX : 2 ^ (s + 1) ≤ Fintype.card X * (U / Fintype.card G))
    (hZ : 2 ^ (s + 1) ≤ Fintype.card Z * (ε / U)) (ρ : ℝ) :
    pr (fun a : A × B × C => excess (V a.1) (W a.2.1) (T a.2.2) ε ρ) ≤
      Fintype.card G * ((2 / U) ^ s + (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ s) := by
  let big := fun a => ∃ z, U < density (V a) z
  let R := (Fintype.card G : ℝ) * (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ s
  have hR : 0 ≤ R := by unfold R; positivity
  rw [pr_prod, mul_add]
  refine le_trans (b := pr big + R) ?_ (add_le_add_left (initial_tail hV hU hX) R)
  rw [pr, ← Fintype.expect_const (ι := A) R, ← expect_add_distrib]
  apply expect_le_expect
  intro a _
  by_cases ha : big a
  · rw [flag, ite_eq_left ha]
    exact (pr_le_one _).trans (le_add_of_nonneg_right hR)
  rw [flag, ite_eq_right ha, zero_add, pr_prod]
  apply expect_le univ_nonempty
  intro b _
  by_cases hb : smallSpectrum (W b) ρ
  · have hsup : ∀ z, density (V a) z ≤ U :=
      fun z => le_of_not_gt fun hz => ha ⟨z, hz⟩
    have hm := middle_moment hb (density_mean (V a)) (density_moment (V a) hsup)
    refine le_trans ?_ (final_tail hT hU hε hZ (smear_le (W b) hsup) hm)
    exact pr_mono fun _ h => h.2
  · simp only [pr, excess, hb, false_and, flag, ite_false, expect_const_zero]
    exact hR

section Binary
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Binary masks, with their natural vector space structure. -/
abbrev Cube (I : Type*) := I → ZMod 2

/-- Each new independent entry of the tuple has at most 2^s forbidden choices. -/
lemma span_size (t : Fin s → Cube I) :
    ∑ x : Cube I, flag (x ∈ Submodule.span (ZMod 2) (Set.range t)) ≤ (2 : ℝ) ^ s := by
  rw [← Fintype.range_linearCombination]
  let L := Fintype.linearCombination (ZMod 2) t
  have h : univ.filter (fun x => x ∈ L.range) ⊆ univ.image L := by
    intro x hx
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨c, mem_univ c, hc⟩
  have hc := (card_le_card h).trans card_image_le
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  unfold flag
  rw [sum_boole]
  exact_mod_cast hc

lemma choices (p : Cube I → Prop) (t : Fin s → Cube I)
    (hsize : 2 ^ (s + 1) ≤ Fintype.card (Cube I) * pr p) :
    Fintype.card (Cube I) * pr p / 2 ≤
      ∑ x, flag (p x ∧ x ∉ Submodule.span (ZMod 2) (Set.range t)) := by
  have h : Fintype.card (Cube I) * pr p ≤
      (∑ x, flag (p x ∧ x ∉ Submodule.span (ZMod 2) (Set.range t))) + (2 : ℝ) ^ s := by
    refine le_trans ?_ (add_le_add_right (span_size t) _)
    rw [pr, Fintype.card_mul_expect, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hm : x ∈ Submodule.span (ZMod 2) (Set.range t)
    · by_cases hp : p x <;> simp [flag, hp, hm]
    · simp [flag, hm]
  rw [pow_succ] at hsize
  linarith

/-- Greedy counting of ordered independent tuples inside an arbitrary subset. -/
theorem independent_count (p : Cube I → Prop)
    (hsize : 2 ^ (s + 1) ≤ Fintype.card (Cube I) * pr p) :
    (Fintype.card (Cube I) * pr p / 2) ^ s ≤
      ∑ t : Fin s → Cube I, flag (LinearIndependent (ZMod 2) t ∧ ∀ j, p (t j)) := by
  induction s with
  | zero => simp [flag]
  | succ s ih =>
    have hsize' : 2 ^ (s + 1) ≤ Fintype.card (Cube I) * pr p :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _)).trans hsize
    rw [pow_succ, ← (Fin.consEquiv fun _ : Fin (s+1) => Cube I).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (ih hsize')
      (div_nonneg (mul_nonneg (by positivity) (pr_nonneg _)) (by norm_num))) ?_
    rw [sum_mul]
    apply sum_le_sum
    intro t _
    by_cases ht : LinearIndependent (ZMod 2) t ∧ ∀ j, p (t j)
    · rw [flag, ite_eq_left ht, one_mul]
      refine (choices p t hsize').trans (sum_le_sum ?_)
      intro x _
      apply flag_mono
      intro hx
      refine ⟨ht.1.finCons hx.2, ?_⟩
      rw [Fin.forall_fin_succ]
      exact ⟨hx.1, fun i => ht.2 i⟩
    · rw [flag, ite_eq_right ht, zero_mul]
      exact sum_nonneg fun _ _ => flag_nonneg _

omit [DecidableEq I] in
/-- A left inverse of the row map modulo two, written by columns. -/
lemma dual_columns {t : Fin s → Cube I} (ht : LinearIndependent (ZMod 2) t) :
    ∃ w : I → Fin s → ZMod 2,
      ∀ j l, ∑ i, t j i * w i l = if l = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination (ZMod 2) t).exists_leftInverse_of_injective
    (by rw [LinearMap.ker_eq_bot]; exact ht.fintypeLinearCombination_injective)
  refine ⟨fun i => g (Pi.single i 1), ?_⟩
  intro j l
  have h : g (t j) = Pi.single j 1 := by
    simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply_single,
      one_smul, LinearMap.id_apply] using LinearMap.congr_fun hg (Pi.single j 1)
  have he : ∑ i, t j i • (Pi.single i (1 : ZMod 2)) = t j := by
    funext k
    simp [Pi.smul_apply, Pi.single_apply]
  have hw := congrArg g he
  rw [h, map_sum] at hw
  simpa only [Fintype.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    using congrFun hw l

omit [DecidableEq I] in
/-- Lifting the mask entries to natural numbers leaves an even error. -/
lemma natural_columns {t : Fin s → Cube I} (ht : LinearIndependent (ZMod 2) t) :
    ∃ (w : I → Fin s → ℕ) (e : Fin s → Fin s → ℕ),
      ∀ j l, ∑ i, (t j i).val * w i l = (if l = j then 1 else 0) + 2 * e j l := by
  obtain ⟨u, hu⟩ := dual_columns ht
  let n := fun j l => ∑ i, (t j i).val * (u i l).val
  refine ⟨fun i l => (u i l).val, fun j l => n j l / 2, ?_⟩
  intro j l
  have hc : (n j l : ZMod 2) = if l = j then 1 else 0 := by
    simp only [n, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, hu]
  have hm : n j l % 2 = if l = j then 1 else 0 := by
    rw [← ZMod.val_natCast, hc]
    split <;> rfl
  exact (Nat.mod_add_div (n j l) 2).symm.trans (congrArg (· + 2 * (n j l / 2)) hm)

/-- One random binary sum, before averaging over the independent binary mask. -/
def binarySum (v : I → G) (x : Cube I) : G := ∑ i, (x i).val • v i

def tupleMap (t : Fin s → Cube I) : (I → G) →+ (Fin s → G) where
  toFun v j := binarySum v (t j)
  map_zero' := by ext; simp [binarySum]
  map_add' v w := by ext; simp [binarySum, smul_add, sum_add_distrib]

omit [Fintype G] [DecidableEq I] in
/-- The natural lift of the mod-two right inverse works up to a double. -/
lemma solve_mod_two {t : Fin s → Cube I} (ht : LinearIndependent (ZMod 2) t)
    (y : Fin s → G) : ∃ v r, tupleMap t v = y + (2 : ℕ) • r := by
  obtain ⟨w, e, he⟩ := natural_columns ht
  refine ⟨fun i => ∑ l, w i l • y l, fun j => ∑ l, e j l • y l, ?_⟩
  funext j
  change ∑ i, (t j i).val • (∑ l, w i l • y l) = y j + (2 : ℕ) • ∑ l, e j l • y l
  simp_rw [smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, he, add_smul, sum_add_distrib]
  simp [ite_smul]

omit [Fintype G] [DecidableEq I] in
/-- Repeated doubling corrects one more binary digit at each step. -/
lemma solve_mod_pow {t : Fin s → Cube I} (ht : LinearIndependent (ZMod 2) t)
    (y : Fin s → G) (n : ℕ) : ∃ v r, tupleMap t v = y + (2 ^ n : ℕ) • r := by
  induction n with
  | zero => exact ⟨0, -y, by simp⟩
  | succ n ih =>
    obtain ⟨v, r, hv⟩ := ih
    obtain ⟨w, u, hw⟩ := solve_mod_two ht r
    refine ⟨v - (2 ^ n : ℕ) • w, -u, ?_⟩
    rw [map_sub, map_nsmul, hv, hw, smul_add, smul_smul, pow_succ,
      ← sub_sub, add_sub_cancel_right, sub_eq_add_neg, smul_neg]

omit [Fintype G] [DecidableEq I] in
/-- Surjectivity for any abelian group killed by a power of two. -/
theorem tuple_onto {t : Fin s → Cube I} (ht : LinearIndependent (ZMod 2) t)
    {n : ℕ} (hG : ∀ g : G, (2 ^ n : ℕ) • g = 0) :
    Function.Surjective (tupleMap t : (I → G) →+ (Fin s → G)) := by
  intro y
  obtain ⟨v, r, hv⟩ := solve_mod_pow ht y n
  have hr : (2 ^ n : ℕ) • r = 0 := funext fun i => hG (r i)
  exact ⟨v, by rw [hv, hr, add_zero]⟩

/-- Translation in the source realizes every translation in the target. -/
lemma pr_onto [AddCommGroup X] (T : X →+ G) (hT : Function.Surjective T)
    (p : G → Prop) : pr (fun x => p (T x)) = pr p := by
  calc
    _ = 𝔼 g : G, 𝔼 x, flag (p (T x + g)) := by
      rw [← Fintype.expect_const (ι := G) (pr _)]
      apply expect_congr rfl
      intro g _
      obtain ⟨x, rfl⟩ := hT g
      symm
      exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun y =>
        congrArg (fun z => flag (p z)) (map_add T y x).symm
    _ = _ := by
      rw [expect_comm, ← Fintype.expect_const (ι := X) (pr p)]
      apply expect_congr rfl
      intro x _
      exact Fintype.expect_equiv (Equiv.addLeft (T x)) _ _ fun _ => rfl

/-- Independent mask rows have exactly independent uniform sums. -/
theorem binary_tuple_bound {n : ℕ} (hG : ∀ g : G, (2 ^ n : ℕ) • g = 0) (s : ℕ) :
    TupleBound s (binarySum : (I → G) → Cube I → G) (fun t => LinearIndependent (ZMod 2) t) where
  many := fun p hp => independent_count p hp
  uniform := by
    intro t ht D
    have hh := pr_onto (X := I → G) (G := Fin s → G) (tupleMap t) (tuple_onto ht hG)
      (fun y => ∀ j, D (y j))
    refine hh.le.trans ?_
    rw [pr, pr, expect_pow, Fintype.piFinset_univ]
    apply expect_le_expect
    intro x _
    by_cases h : ∀ i, D (x i) <;> simp [flag, prod_boole, h]

omit [Fintype G] [Fintype I] [DecidableEq I] in
lemma char_sum (ψ : AddChar G ℂ) (v : I → G) (S : Finset I) :
    ψ (∑ i ∈ S, v i) = ∏ i ∈ S, ψ (v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

omit [Fintype G] in
/-- The average over the binary cube factors into the product B from §1. -/
theorem binary_spectrum (ψ : AddChar G ℂ) (v : I → G) :
    ‖𝔼 x, ψ (binarySum v x)‖ = ∏ i, ‖(1 + ψ (v i)) / 2‖ := by
  have hpair : (univ : Finset (ZMod 2)) = {0, 1} := by
    symm
    exact eq_univ_of_card _ (by simp [ZMod.card])
  have hsum (i : I) : ∑ x : ZMod 2, ψ (x.val • v i) = 1 + ψ (v i) := by
    rw [hpair, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [ZMod.val_one]
  have hp := Fintype.prod_sum (κ := fun _ : I => ZMod 2)
    (fun (i : I) x => ψ (x.val • v i))
  rw [Fintype.expect_eq_sum_div_card, ← norm_prod, prod_div_distrib]
  simp_rw [binarySum, char_sum, ← hp, hsum, prod_const, card_univ]
  simp [Cube, ZMod.card]

end Binary

/-- The three independent lists of uniform group elements. -/
abbrev Blocks (G : Type*) (a m : ℕ) := (Fin a → G) × (Fin m → G) × (Fin m → G)

/-- A fair binary sum of all three lists with its density measured against uniform. -/
def fullDensity {a m : ℕ} (v : Blocks G a m) : G → ℝ :=
  density (fun x : (Cube (Fin a) × Cube (Fin m)) × Cube (Fin m) =>
    binarySum v.1 x.1.1 + binarySum v.2.1 x.1.2 + binarySum v.2.2 x.2)

/-- The joint event in (2), with a bound on every nontrivial character. -/
def binaryExcess {a m : ℕ} (δ ρ : ℝ) (v : Blocks G a m) : Prop :=
  (∀ ψ : AddChar G ℂ, ψ ≠ 0 → ∏ i, ‖(1 + ψ (v.2.1 i)) / 2‖ ≤ ρ) ∧
    ∃ z, 1 + δ < fullDensity v z

/-- A large value after adding any further independent sum implies the
same event for the three blocks alone. This covers the fixed pivot list. -/
theorem excess_of_extra {a m : ℕ} [Nonempty X] {δ : ℝ} {v : Blocks G a m}
    (extra : X → G) (z : G)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ∏ i, ‖(1 + ψ (v.2.1 i)) / 2‖ ≤ ρ)
    (hz : 1 + δ < smear (fullDensity v) extra z) :
    binaryExcess δ ρ v := by
  refine ⟨hψ, ?_⟩
  by_contra h
  exact hz.not_ge (smear_le extra (fun y => le_of_not_gt fun hy => h ⟨y, hy⟩) z)

/-- Finite three-block estimate. Only the exponent condition on G, positivity
and the two minimum fiber sizes are assumed. In the notation of §1 the
two bases in the bound are 2^(1-Ck) and 2 (2/δ)^3 2^((2C-2A)k). -/
theorem binary_three_block {n a m : ℕ} (hG : ∀ g : G, (2 ^ n : ℕ) • g = 0)
    (hU : 0 < U) (hε : 0 < ε)
    (hX : 2 ^ (s + 1) ≤ (2 : ℝ) ^ a * (U / Fintype.card G))
    (hZ : 2 ^ (s + 1) ≤ (2 : ℝ) ^ m * (ε / U)) (ρ : ℝ) :
    pr (binaryExcess (2 * ε) ρ : Blocks G a m → Prop) ≤
      Fintype.card G * ((2 / U) ^ s + (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ s) := by
  have hX' : 2 ^ (s + 1) ≤ Fintype.card (Cube (Fin a)) * (U / Fintype.card G) := by
    simpa [Cube, ZMod.card] using hX
  have hZ' : 2 ^ (s + 1) ≤ Fintype.card (Cube (Fin m)) * (ε / U) := by
    simpa [Cube, ZMod.card] using hZ
  refine le_trans ?_ (three_block (binarySum : (Fin m → G) → Cube (Fin m) → G)
    (binary_tuple_bound (I := Fin a) hG s) (binary_tuple_bound (I := Fin m) hG s)
    hU hε hX' hZ' ρ)
  apply pr_mono
  intro v h
  refine ⟨fun ψ hψ => ?_, ?_⟩
  · rw [binary_spectrum]
    exact h.1 ψ hψ
  · rw [smear_density, smear_density]
    exact h.2

/-- Dyadic cutoffs sufficient to make the final-block base no larger than
the initial-block base. Here c = Ck, r = Ak and 2^(-d) ≤ ε. -/
lemma compare_bases {c r d : ℕ} (hε : 1 / (2 : ℝ) ^ d ≤ ε)
    (hr : (c + d) * 3 ≤ r * 2) :
    2 * (1 / (2 : ℝ) ^ r) ^ 2 * (2 ^ c) ^ 2 / ε ^ 3 ≤ 2 / 2 ^ c := by
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have h : ((2 : ℝ) ^ c) ^ 3 ≤ (2 ^ r) ^ 2 * ε ^ 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hε 3) (by positivity))
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    rw [pow_mul, pow_add, mul_pow, pow_mul] at hpow
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact hpow
  field_simp
  exact h

/-- In the application N = nk. Including both union bounds costs at
most 2^(N+1), so the exponent 22N suffices for the two single-site tails. -/
lemma combine_tails {N c : ℕ} (hN : 1 ≤ N) (hc : 22 * N + s ≤ c * s)
    {b g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 2 ^ N)
    (hb : 0 ≤ b) (hb' : b ≤ 2 / 2 ^ c) :
    g * ((2 / 2 ^ c) ^ s + b ^ s) ≤ 1 / 2 ^ (20 * N) := by
  have hp : (2 / (2 : ℝ) ^ c) ^ s ≤ 1 / 2 ^ (22 * N) := by
    rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hc
  calc
    _ ≤ g * (1 / 2 ^ (22 * N) + 1 / 2 ^ (22 * N)) :=
      mul_le_mul_of_nonneg_left (add_le_add hp ((pow_le_pow_left₀ hb hb' s).trans hp)) hg
    _ ≤ 2 ^ N * (1 / 2 ^ (22 * N) + 1 / 2 ^ (22 * N)) :=
      mul_le_mul_of_nonneg_right hg' (by positivity)
    _ = 2 ^ (N + 1) / 2 ^ (22 * N) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- A finite version of (2), including the numerical exponent. Take N = nk,
s = ⌊m/2⌋, c = Ck and r = Ak. The last four inequalities give separate
conditions on the first cube, the final cube and the two cutoffs. -/
theorem binary_exp_tail {n a m N c r d : ℕ}
    (hG : ∀ g : G, (2 ^ n : ℕ) • g = 0)
    (hN : 1 ≤ N) (hg : Fintype.card G ≤ 2 ^ N)
    (hε : 1 / (2 : ℝ) ^ d ≤ ε)
    (hX : 2 ^ (s + 1) * Fintype.card G ≤ 2 ^ a)
    (hZ : s + 1 + c + d ≤ m)
    (hc : 22 * N + s ≤ c * s) (hr : (c + d) * 3 ≤ r * 2) :
    pr (binaryExcess (2 * ε) (1 / 2 ^ r) : Blocks G a m → Prop) ≤
      1 / 2 ^ (20 * N) := by
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hcard : 0 < (Fintype.card G : ℝ) := by positivity
  have hx : 2 ^ (s + 1) ≤ (2 : ℝ) ^ a * (2 ^ c / Fintype.card G) := by
    rw [← mul_div_assoc, le_div_iff₀ hcard]
    have hx' : (2 : ℝ) ^ (s + 1) * Fintype.card G ≤ 2 ^ a := by exact_mod_cast hX
    exact hx'.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hz : 2 ^ (s + 1) ≤ (2 : ℝ) ^ m * (ε / 2 ^ c) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hε (by positivity))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hZ
  exact (binary_three_block hG (by positivity) he hx hz (1 / 2 ^ r)).trans
    (combine_tails hN hc hcard.le (by exact_mod_cast hg) (by positivity) (compare_bases hε hr))

/-- Equation (2) with explicit constants, using s = ⌊m/2⌋. Choose q so
n ≤ q m, put C = 66 q + 1 and choose d with 2^(-d) ≤ δ/2. Then A =
2(C+d) works whenever Ck+d+1 ≤ s. In particular only the last inequality
requires k to be small compared with m. -/
theorem binary_small_corank {e n k m q d : ℕ}
    (hG : ∀ g : G, (2 ^ e : ℕ) • g = 0)
    (hε : 1 / (2 : ℝ) ^ d ≤ ε) (hk : 1 ≤ k)
    (hq : n ≤ q * m) (hg : 2 ^ (4 * m) * Fintype.card G ≤ 2 ^ n)
    (hsmall : (66 * q + 1) * k + d + 1 ≤ m / 2) :
    pr (binaryExcess (2 * ε) (1 / 2 ^ (2 * (66 * q + 1 + d) * k)) :
      Blocks G (n - k - 2 * m) m → Prop) ≤ 1 / 2 ^ (20 * (n * k)) := by
  let C := 66 * q + 1
  let t := m / 2
  change C * k + d + 1 ≤ t at hsmall
  have hk' : k ≤ C * k := Nat.le_mul_of_pos_left k (by unfold C; omega)
  have ht : 1 ≤ t := by omega
  have hm : m ≤ 3 * t := by unfold t at *; omega
  have hmn : 4 * m ≤ n := by
    apply (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    exact (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hg
  have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have hX : 2 ^ (t + 1) * Fintype.card G ≤ 2 ^ (n - k - 2 * m) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 ^ (k + 2 * m) by positivity)
    rw [mul_right_comm, ← pow_add, ← pow_add,
      show n - k - 2 * m + (k + 2 * m) = n by unfold t at *; omega]
    have hle : t + 1 + (k + 2 * m) ≤ 4 * m := by unfold t at *; omega
    exact (Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) hle)).trans hg
  have hc : 22 * (n * k) + t ≤ C * k * t := by
    calc
      _ ≤ 22 * (q * (3 * t) * k) + k * t :=
        Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (hq.trans (Nat.mul_le_mul_left q hm))))
          (Nat.le_mul_of_pos_left t hk)
      _ = _ := by unfold C; ring
  refine binary_exp_tail hG (by unfold t at *; omega) ?_ hε hX ?_ hc ?_
  · exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
      (hg.trans (pow_le_pow_right₀ (by decide) hnk))
  · unfold t at *
    omega
  · have hd := Nat.le_mul_of_pos_right d hk
    change (C * k + d) * 3 ≤ 2 * (C + d) * k * 2
    rw [mul_assoc 2, add_mul C d k]
    omega

end Smooth
