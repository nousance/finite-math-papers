module

public import Review.SymmetricRepair.Solution
public import Review.SymmLawsLossProof.Entropy
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-! # Exact rank from one witness, for independent letters

The positions outside `Q` are prescribed by a template which itself has rank `t`. If the prescription
keeps the rank at most `t`, then rank `t` has probability at least the price of the prescription times
the `t`-th power of the least letter probability. -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

/-- The three models: free symmetric diagonal, zero diagonal, alternating. -/
inductive Kind | free | hollow | alternating

variable {κ : Type} [Fintype κ]

/-- Probability of an event for independent letters with law `p` at the positions `F`. -/
def pr {F : Type} [Fintype F] [DecidableEq F] (p : κ → ℝ) (S : (F → κ) → Prop) : ℝ :=
  ∑ ω, if S ω then ∏ e, p (ω e) else 0

/-- The matrix read from the letters at the positions `(i,j)` with `i ≤ j`. -/
def matrixOf (val : κ → ℂ) (k : Kind) {n : ℕ} (ω : Fin n × Fin n → κ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i < j then val (ω (i, j))
    else if j < i then (match k with | .alternating => -val (ω (j, i)) | _ => val (ω (j, i)))
    else match k with | .free => val (ω (i, i)) | _ => 0

theorem sum_agree {F : Type} [Fintype F] [DecidableEq F] {p : κ → ℝ} (h1 : ∑ a, p a = 1) (Q : Finset F) (x : F → κ) :
    ∑ y : F → κ, (if ∀ e ∉ Q, y e = x e then ∏ e, p (y e) else 0) = ∏ e ∈ Qᶜ, p (x e) := by
  have e1 : ∀ y : F → κ, (if ∀ e ∉ Q, y e = x e then ∏ e, p (y e) else 0) =
      ∏ e, if e ∉ Q ∧ y e ≠ x e then 0 else p (y e) := by
    intro y
    split
    · next h => exact prod_congr rfl fun e _ => by rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact h2 (h e h1)
    · next h =>
      push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact (prod_eq_zero (mem_univ e) (by rw [ite_eq_left ⟨he, hne⟩])).symm
  rw [sum_congr rfl fun y _ => e1 y]
  have := (Finset.prod_univ_sum (fun _ : F => (univ : Finset κ)) fun e a => if e ∉ Q ∧ a ≠ x e then 0 else p a).symm
  rw [Fintype.piFinset_univ] at this
  rw [this, ← prod_mul_prod_compl Q]
  have q1 : ∏ e ∈ Q, ∑ a, (if e ∉ Q ∧ a ≠ x e then 0 else p a) = 1 :=
    prod_eq_one fun e he => by simp [he, h1]
  rw [q1, one_mul]
  refine prod_congr rfl fun e he => ?_
  have he' : e ∉ Q := mem_compl.1 he
  simp [he', Finset.sum_ite]

theorem repaired {F : Type} [Fintype F] [DecidableEq F] {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (h1 : ∑ a, p a = 1)
    (Q s : Finset F) (ω₀ : F → κ) (S : (F → κ) → Prop)
    (h : ∀ y : F → κ, (∀ e ∉ Q, y e = ω₀ e) → ∃ z : F → κ, (∀ e ∉ s, z e = y e) ∧ S z) :
    (∏ e ∈ Qᶜ, p (ω₀ e)) * δ^s.card ≤ pr p S := by
  have p0 : ∀ a, 0 ≤ p a := fun a => δ0.le.trans (hδ a)
  have w0 : ∀ y : F → κ, 0 ≤ ∏ e, p (y e) := fun y => prod_nonneg fun e _ => p0 _
  rw [← sum_agree h1 Q ω₀]
  have cover : ∑ y : F → κ, (if ∀ e ∉ Q, y e = ω₀ e then ∏ e, p (y e) else 0) ≤
      ∑ z : F → κ, if S z then ∑ y : F → κ, (if ∀ e ∉ s, y e = z e then ∏ e, p (y e) else 0) else 0 := by
    have : ∀ z : F → κ, (if S z then ∑ y : F → κ, (if ∀ e ∉ s, y e = z e then ∏ e, p (y e) else 0) else 0) =
        ∑ y : F → κ, if S z ∧ ∀ e ∉ s, y e = z e then ∏ e, p (y e) else 0 := by
      intro z; by_cases hz : S z <;> simp [hz]
    rw [sum_congr rfl fun z _ => this z, sum_comm]
    refine sum_le_sum fun y _ => ?_
    split
    · next hy =>
      obtain ⟨z, hz1, hz2⟩ := h y hy
      have nn : ∀ z ∈ (univ : Finset (F → κ)), (0:ℝ) ≤ if S z ∧ ∀ e ∉ s, y e = z e then ∏ e, p (y e) else 0 :=
        fun z _ => by
          split
          · exact w0 _
          · exact le_rfl
      have := single_le_sum nn (mem_univ z)
      rwa [ite_eq_left (show S z ∧ ∀ e ∉ s, y e = z e from ⟨hz2, fun e he => (hz1 e he).symm⟩)] at this
    · refine sum_nonneg fun z _ => ?_
      split
      · exact w0 _
      · exact le_rfl
  refine (mul_le_mul_of_nonneg_right cover (pow_nonneg δ0.le _)).trans ?_
  rw [Finset.sum_mul]
  change _ ≤ ∑ z : F → κ, if S z then ∏ e, p (z e) else 0
  refine Finset.sum_le_sum (N := ℝ) fun z _ => ?_
  split
  · rw [sum_agree h1 s z, ← prod_mul_prod_compl s fun e => p (z e), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun e _ => p0 _)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => δ0.le) fun e _ => hδ _
  · simp

/-- One witness suffices. -/
theorem from_witness {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (k : Kind) {n t : ℕ} (Q : Finset (Fin n × Fin n)) (ω₀ : Fin n × Fin n → κ)
    (hup : ∀ ω : Fin n × Fin n → κ, (∀ e ∉ Q, ω e = ω₀ e) → (matrixOf val k ω).rank ≤ t)
    (hw : (matrixOf val k ω₀).rank = t) :
    (∏ e ∈ Qᶜ, p (ω₀ e)) * δ^t ≤ pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t := by
  let mix : (↥Q → κ) → Fin n × Fin n → κ := fun x e => if h : e ∈ Q then x ⟨e, h⟩ else ω₀ e
  have dep : ∀ e : Fin n × Fin n, ∃ s : Finset ↥Q, s.card ≤ 1 ∧ ∀ x y : ↥Q → κ, (∀ i ∈ (s : Set ↥Q), x i = y i) → mix x e = mix y e := by
    intro e
    by_cases h : e ∈ Q
    · refine ⟨{⟨e, h⟩}, by simp, fun x y hxy => ?_⟩
      simp only [mix, h, dite_true]; exact hxy _ (by simp)
    · exact ⟨∅, by simp, fun x y _ => by simp only [mix, h, dite_false]⟩
  obtain ⟨s, _, _, hs, hrep⟩ := FiniteMath.Verification.SymmetricRepair.repair_rank (ι := ↥Q) (B := fun _ => κ)
    (fun x => matrixOf val k (mix x)) (fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · obtain ⟨s, h1, h2⟩ := dep (i, j)
        exact ⟨s, h1, fun x y hxy => by simp only [matrixOf, of_apply, h, ite_true]; rw [h2 x y hxy]⟩
      · obtain ⟨s, h1, h2⟩ := dep (i, i)
        subst h
        exact ⟨s, h1, fun x y hxy => by simp only [matrixOf, of_apply, lt_irrefl, ite_false]; rw [h2 x y hxy]⟩
      · obtain ⟨s, h1, h2⟩ := dep (j, i)
        exact ⟨s, h1, fun x y hxy => by simp only [matrixOf, of_apply, h, h.not_gt, ite_true, ite_false]; rw [h2 x y hxy]⟩)
    (fun e => ω₀ e.1)
  have m0 : mix (fun e => ω₀ e.1) = ω₀ := by funext e; simp only [mix]; split <;> rfl
  simp only [m0, hw] at hs hrep
  have key := repaired δ0 hδ h1 Q (s.map (Function.Embedding.subtype _)) ω₀
    (fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t) (fun y hy => by
      obtain ⟨z, hz1, -, hz2⟩ := hrep fun e => y e.1
      refine ⟨mix z, fun e he => ?_, le_antisymm (hup _ fun e he => by simp only [mix, he, dite_false]) hz2⟩
      by_cases h : e ∈ Q
      · simp only [mix, h, dite_true]
        exact hz1 ⟨e, h⟩ fun h' => he (mem_map.2 ⟨⟨e, h⟩, h', rfl⟩)
      · simp only [mix, h, dite_false]; exact (hy e h).symm)
  refine le_trans ?_ key
  rw [card_map]
  have pn : 0 ≤ ∏ e ∈ Qᶜ, p (ω₀ e) := prod_nonneg fun e _ => δ0.le.trans (hδ _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one δ0.le δ1 hs) pn

/-- In bits: `Q` contains `f` positions above the diagonal, and at most `D` prescribed ones deviate from the
modal letter `c`. -/
theorem from_witness_bits {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (k : Kind) {n t f D : ℕ} (c : κ) (Q : Finset (Fin n × Fin n)) (ω₀ : Fin n × Fin n → κ)
    (hQ : ∀ e : Fin n × Fin n, e.2 < e.1 → e ∈ Q)
    (hf : f = (Q.filter fun e => e.1 < e.2).card) (hD : (Qᶜ.filter fun e => e.1 < e.2 ∧ ω₀ e ≠ c).card ≤ D)
    (hup : ∀ ω : Fin n × Fin n → κ, (∀ e ∉ Q, ω e = ω₀ e) → (matrixOf val k ω).rank ≤ t)
    (hw : (matrixOf val k ω₀).rank = t) :
    0 < (pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t) ∧
    -lg (pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t) ≤
      (((univ.filter fun e : Fin n × Fin n => e.1 < e.2).card : ℝ) - f) * lg (1/p c) + (D + n + t) * lg (1/δ) := by
  have key := from_witness δ0 hδ δ1 h1 val k Q ω₀ hup hw
  set P := pr p fun ω : Fin n × Fin n → κ => (matrixOf val k ω).rank = t
  have p0 : ∀ a, 0 < p a := fun a => δ0.trans_le (hδ a)
  have pp : 0 < ∏ e ∈ Qᶜ, p (ω₀ e) := prod_pos fun e _ => p0 _
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) key
  refine ⟨P0, ?_⟩
  have Lδ : 0 ≤ lg (1/δ) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ δ0]; linarith)
  have p1 : ∀ a, p a ≤ 1 := fun a => by rw [← h1]; exact single_le_sum (fun b _ => (p0 b).le) (mem_univ a)
  have Lp : ∀ a, 0 ≤ -lg (p a) ∧ -lg (p a) ≤ lg (1/δ) := by
    intro a
    have : lg (1/δ) = -lg δ := by unfold lg; rw [one_div, Real.logb_inv]
    rw [this]
    exact ⟨neg_nonneg.2 (Real.logb_nonpos one_lt_two (p0 a).le (p1 a)),
      neg_le_neg (Real.logb_le_logb_of_le one_lt_two δ0 (hδ a))⟩
  have l1 : lg ((∏ e ∈ Qᶜ, p (ω₀ e)) * δ^t) ≤ lg P := Real.logb_le_logb_of_le one_lt_two (by positivity) key
  have l2 : lg ((∏ e ∈ Qᶜ, p (ω₀ e)) * δ^t) = ∑ e ∈ Qᶜ, lg (p (ω₀ e)) - t * lg (1/δ) := by
    unfold lg
    rw [Real.logb_mul pp.ne' (by positivity), Real.logb_prod _ _ fun e _ => (p0 _).ne', Real.logb_pow, one_div, Real.logb_inv]; ring
  have term : ∀ e ∈ Qᶜ, -lg (p (ω₀ e)) ≤ (if e.1 < e.2 then lg (1/p c) else 0) +
      ((if e.1 < e.2 ∧ ω₀ e ≠ c then 1 else 0) + (if e.1 = e.2 then 1 else 0)) * lg (1/δ) := by
    intro e he
    have h2 := mem_compl.1 he
    have hc : lg (1/p c) = -lg (p c) := by unfold lg; rw [one_div, Real.logb_inv]
    have b := Lp (ω₀ e); have bc := Lp c
    rw [hc]
    generalize lg (1/δ) = B at b bc ⊢
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · by_cases h3 : ω₀ e = c
      · rw [h3]; simp only [h, h.ne]; simp
      · simp only [h, h.ne]; simp [h3]; linarith
    · simp [h]; linarith
    · exact absurd (hQ e h) h2
  have s1 := sum_le_sum term
  rw [sum_neg_distrib, sum_add_distrib, ← sum_mul, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    ← sum_filter, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at s1
  have c1 : ((Qᶜ.filter fun e => e.1 < e.2).card : ℝ) = ((univ.filter fun e : Fin n × Fin n => e.1 < e.2).card : ℝ) - f := by
    have : (Q.filter fun e => e.1 < e.2).card + (Qᶜ.filter fun e => e.1 < e.2).card = (univ.filter fun e : Fin n × Fin n => e.1 < e.2).card := by
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]
    rw [← this, hf]; push_cast; ring
  have c2 : ((Qᶜ.filter fun e => e.1 = e.2).card : ℝ) ≤ n := by
    have : (Qᶜ.filter fun e => e.1 = e.2).card ≤ (univ : Finset (Fin n)).card :=
      card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) fun x hx y hy h => by
        have hx := (mem_filter.1 (mem_coe.1 hx)).2; have hy := (mem_filter.1 (mem_coe.1 hy)).2
        exact Prod.ext h (by rw [← hx, ← hy, h])
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have c3 : ((Qᶜ.filter fun e => e.1 < e.2 ∧ ω₀ e ≠ c).card : ℝ) ≤ D := by exact_mod_cast hD
  rw [c1] at s1
  have := mul_le_mul_of_nonneg_right (add_le_add c3 c2) Lδ
  linarith

end FiniteMath.SymmLaws
