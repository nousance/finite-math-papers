module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Finite product laws and the exposure estimate -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Module
open scoped Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The product weight. -/
def wt (w : ι → κ → ℝ) (c : ι → κ) : ℝ := ∏ i, w i (c i)

def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_true hP, ind_true (h hP)]
  · rw [ind_false hP]; exact ind_nonneg _

theorem sum_prod (f : ι → κ → ℝ) : ∑ c : ι → κ, ∏ i, f i (c i) = ∏ i, ∑ x, f i x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem wt_nonneg {w : ι → κ → ℝ} (h0 : ∀ i x, 0 ≤ w i x) (c : ι → κ) : 0 ≤ wt w c :=
  Finset.prod_nonneg fun i _ => h0 i _

theorem wt_sum {w : ι → κ → ℝ} (h1 : ∀ i, ∑ x, w i x = 1) : ∑ c, wt w c = 1 := by
  unfold wt; rw [sum_prod]; exact prod_eq_one fun i _ => h1 i

theorem prod_off (J : Finset ι) (q : ℝ) :
    ∏ i, (if i ∈ J then 1 else q) = q^(Fintype.card ι - J.card) := by
  have : (univ.filter fun i => i ∉ J) = Jᶜ := by ext i; simp
  rw [prod_ite, prod_const_one, one_mul, prod_const, this, card_compl]

def merge (J : Finset ι) (a c : ι → κ) : ι → κ := fun i => if i ∈ J then a i else c i

def swapEquiv (J : Finset ι) : ((ι → κ) × (ι → κ)) ≃ ((ι → κ) × (ι → κ)) where
  toFun p := (merge J p.1 p.2, merge J p.2 p.1)
  invFun p := (merge J p.1 p.2, merge J p.2 p.1)
  left_inv p := by ext i <;> by_cases h : i ∈ J <;> simp [merge, h]
  right_inv p := by ext i <;> by_cases h : i ∈ J <;> simp [merge, h]

/-- Resampling the coordinates outside `J` does not change the law. -/
theorem resample {w : ι → κ → ℝ} (h1 : ∀ i, ∑ x, w i x = 1) (J : Finset ι) (h : (ι → κ) → ℝ) :
    ∑ c, wt w c * h c = ∑ a, wt w a * ∑ c, wt w c * h (merge J a c) := by
  have e1 : ∑ c, wt w c * h c = ∑ p : (ι → κ) × (ι → κ), wt w p.1 * wt w p.2 * h p.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    change _ = ∑ y, wt w a * wt w y * h a
    rw [← sum_mul, ← mul_sum, wt_sum h1, mul_one]
  rw [e1, ← Equiv.sum_comp (swapEquiv J), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have : wt w (merge J a c) * wt w (merge J c a) = wt w a * wt w c := by
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ J <;> simp [merge, h, mul_comm]
  change wt w (merge J a c) * wt w (merge J c a) * _ = _
  rw [this, mul_assoc]; rfl

/-- If the coordinates outside `J` are determined by those in `J`, up to value. -/
theorem determined_le {K : Type} {w : ι → κ → ℝ} (h0 : ∀ i x, 0 ≤ w i x)
    (h1 : ∀ i, ∑ x, w i x = 1) (val : ι → κ → K) {q : ℝ} (J : Finset ι)
    (hq : ∀ i ∉ J, ∀ z, ∑ x, w i x * ind (val i x = z) ≤ q) (S : (ι → κ) → Prop)
    (hS : ∀ a b, S a → S b → (∀ i ∈ J, a i = b i) → ∀ i ∉ J, val i (a i) = val i (b i)) :
    ∑ c, wt w c * ind (S c) ≤ q^(Fintype.card ι - J.card) := by
  rw [resample h1 J]
  have key : ∀ a, ∑ c, wt w c * ind (S (merge J a c)) ≤ q^(Fintype.card ι - J.card) := by
    intro a
    have q0 : (∃ i, i ∉ J) → 0 ≤ q := fun ⟨i, hi⟩ => by
      by_cases hκ : Nonempty κ
      · obtain ⟨x⟩ := hκ
        exact (sum_nonneg fun y _ => mul_nonneg (h0 i y) (ind_nonneg _)).trans (hq i hi (val i x))
      · have := h1 i
        rw [not_nonempty_iff] at hκ
        simp at this
    have qpow : 0 ≤ q^(Fintype.card ι - J.card) := by
      by_cases h : ∃ i, i ∉ J
      · exact pow_nonneg (q0 h) _
      · push Not at h
        have : J = univ := eq_univ_iff_forall.2 h
        rw [this, card_univ, Nat.sub_self, pow_zero]; exact zero_le_one
    by_cases h : ∃ c, S (merge J a c)
    · obtain ⟨c₀, hc₀⟩ := h
      obtain ⟨φ, f1, f2⟩ : ∃ φ : ι → κ → ℝ, (∀ i ∈ J, ∀ x, φ i x = w i x) ∧
          ∀ i ∉ J, ∀ x, φ i x = w i x * ind (val i x = val i (c₀ i)) :=
        ⟨fun i x => if i ∈ J then w i x else w i x * ind (val i x = val i (c₀ i)),
          fun i hi x => if_pos hi, fun i hi x => if_neg hi⟩
      have f0 : ∀ i x, 0 ≤ φ i x := fun i x => by
        by_cases hi : i ∈ J
        · rw [f1 i hi]; exact h0 _ _
        · rw [f2 i hi]; exact mul_nonneg (h0 _ _) (ind_nonneg _)
      have g1 : ∀ c, wt w c * ind (S (merge J a c)) ≤ ∏ i, φ i (c i) := by
        intro c
        by_cases hc : S (merge J a c)
        · rw [ind_true hc, mul_one]
          refine le_of_eq (prod_congr rfl fun i _ => ?_)
          by_cases hi : i ∈ J
          · rw [f1 i hi]
          · have := hS _ _ hc hc₀ (fun j hj => by simp [merge, hj]) i hi
            simp only [merge, hi, if_false] at this
            rw [f2 i hi, ind_true this, mul_one]
        · rw [ind_false hc, mul_zero]
          exact Finset.prod_nonneg fun i _ => f0 _ _
      have g2 : ∀ i, ∑ x, φ i x ≤ if i ∈ J then 1 else q := by
        intro i
        by_cases hi : i ∈ J
        · rw [if_pos hi, sum_congr rfl fun x _ => f1 i hi x, h1 i]
        · rw [if_neg hi, sum_congr rfl fun x _ => f2 i hi x]; exact hq i hi _
      refine (sum_le_sum fun c _ => g1 c).trans ?_
      rw [sum_prod, ← prod_off J q]
      exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => f0 i x) fun i _ => g2 i
    · push Not at h
      rw [sum_eq_zero fun c _ => by rw [ind_false (h c), mul_zero]]
      exact qpow
  calc _ ≤ ∑ a, wt w a * q^(Fintype.card ι - J.card) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (wt_nonneg h0 a)
    _ = _ := by rw [← sum_mul, wt_sum h1, one_mul]

/-- For every choice outside, some values on the few coordinates off `J` succeed. -/
theorem few_ge {w : ι → κ → ℝ} (h0 : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) {q : ℝ}
    (q0 : 0 ≤ q) (J : Finset ι) (hq : ∀ i ∉ J, ∀ x, q ≤ w i x) (S : (ι → κ) → Prop)
    (hS : ∀ a, ∃ c, S (merge J a c)) :
    q^(Fintype.card ι - J.card) ≤ ∑ c, wt w c * ind (S c) := by
  rw [resample h1 J]
  have key : ∀ a, q^(Fintype.card ι - J.card) ≤ ∑ c, wt w c * ind (S (merge J a c)) := by
    intro a
    obtain ⟨c₀, hc₀⟩ := hS a
    obtain ⟨φ, f1, f2⟩ : ∃ φ : ι → κ → ℝ, (∀ i ∈ J, ∀ x, φ i x = w i x) ∧
        ∀ i ∉ J, ∀ x, φ i x = w i x * ind (x = c₀ i) :=
      ⟨fun i x => if i ∈ J then w i x else w i x * ind (x = c₀ i),
        fun i hi x => if_pos hi, fun i hi x => if_neg hi⟩
    have g1 : ∀ c, ∏ i, φ i (c i) ≤ wt w c * ind (S (merge J a c)) := by
      intro c
      by_cases hc : ∀ i ∉ J, c i = c₀ i
      · have : merge J a c = merge J a c₀ := by
          ext i; by_cases hi : i ∈ J <;> simp [merge, hi, hc]
        rw [this, ind_true hc₀, mul_one]
        refine le_of_eq (prod_congr rfl fun i _ => ?_)
        by_cases hi : i ∈ J
        · rw [f1 i hi]
        · rw [f2 i hi, ind_true (hc i hi), mul_one]
      · push Not at hc
        obtain ⟨i, hi, hne⟩ := hc
        rw [prod_eq_zero (mem_univ i) (by rw [f2 i hi, ind_false hne, mul_zero])]
        exact mul_nonneg (wt_nonneg h0 _) (ind_nonneg _)
    have g2 : ∀ i, (if i ∈ J then 1 else q) ≤ ∑ x, φ i x := by
      intro i
      by_cases hi : i ∈ J
      · rw [if_pos hi, sum_congr rfl fun x _ => f1 i hi x, h1 i]
      · rw [if_neg hi, sum_congr rfl fun x _ => f2 i hi x]
        have : ∑ x, w i x * ind (x = c₀ i) = w i (c₀ i) := by
          rw [sum_eq_single (c₀ i)]
          · rw [ind_true rfl, mul_one]
          · intro b _ hb; rw [ind_false hb, mul_zero]
          · intro h; exact absurd (mem_univ _) h
        rw [this]; exact hq i hi _
    refine le_trans ?_ (sum_le_sum fun c _ => g1 c)
    rw [sum_prod, ← prod_off J q]
    exact Finset.prod_le_prod₀ (fun i _ => ite_nonneg zero_le_one q0) fun i _ => g2 i
  calc _ = ∑ a, wt w a * q^(Fintype.card ι - J.card) := by rw [← sum_mul, wt_sum h1, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (wt_nonneg h0 a)

theorem coord_select {K : Type} [Field K] (C : Submodule K (ι → K)) :
    ∃ J : Finset ι, J.card ≤ finrank K C ∧ ∀ v ∈ C, (∀ i ∈ J, v i = 0) → v = 0 := by
  let f : ι → Module.Dual K C := fun i => (LinearMap.proj i).comp C.subtype
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent'.{0} K f
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  · intro v hv h0
    have key : ∀ g ∈ Submodule.span K (Set.range (f ∘ a)), g ⟨v, hv⟩ = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    funext i
    have := key (f i) (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
    simpa [f] using this

/-- A random word lies in a subspace of codimension at least `d` with probability at most `q^d`. -/
theorem subspace_le {K : Type} [Field K] {w : ι → κ → ℝ} (h0 : ∀ i x, 0 ≤ w i x)
    (h1 : ∀ i, ∑ x, w i x = 1) (val : ι → κ → K) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hq : ∀ i z, ∑ x, w i x * ind (val i x = z) ≤ q) (C : Submodule K (ι → K)) :
    ∑ c, wt w c * ind ((fun i => val i (c i)) ∈ C) ≤ q^(Fintype.card ι - finrank K C) := by
  obtain ⟨J, hJ, hC⟩ := coord_select C
  refine (determined_le h0 h1 val J (fun i _ => hq i) _ ?_).trans
    (pow_le_pow_of_le_one q0 q1 (by omega))
  intro a b ha hb hab i _
  have := hC _ (C.sub_mem ha hb) (fun i hi => by simp [hab i hi])
  exact sub_eq_zero.1 (congrFun this i)

end FiniteMath.SymmBias
