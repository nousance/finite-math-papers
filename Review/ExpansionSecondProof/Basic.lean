module

public import Review.ExpansionSwitch.Solution
public import Mathlib.Tactic

@[expose] public section

/-! # Finite product laws and partial exposure -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {Ω R ι κ : Type} [Fintype Ω] [Fintype R] [Fintype ι] [DecidableEq ι]

/-- A probability law on a finite type. -/
structure Law (p : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  sum_one : ∑ x, p x = 1

theorem mass_nonneg {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (E : Ω → Prop) : 0 ≤ mass p E :=
  sum_nonneg fun x _ => by split <;> simp [hp]

theorem mass_mono {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {E F : Ω → Prop} (h : ∀ x, E x → F x) :
    mass p E ≤ mass p F := by
  refine sum_le_sum fun x _ => ?_
  by_cases a : E x
  · simp [a, h x a]
  · simp only [ite_eq_right a]; split <;> simp [hp]

theorem mass_congr {p : Ω → ℝ} {E F : Ω → Prop} (h : ∀ x, E x ↔ F x) : mass p E = mass p F := by
  rw [show E = F from funext fun x => propext (h x)]

theorem mass_le_one {p : Ω → ℝ} (hp : Law p) (E : Ω → Prop) : mass p E ≤ 1 := by
  rw [← hp.sum_one]
  exact sum_le_sum fun x _ => by split <;> simp [hp.nonneg]

theorem mass_or_le {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (E F : Ω → Prop) :
    mass p (fun x => E x ∨ F x) ≤ mass p E + mass p F := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases a : E x <;> by_cases b : F x <;> simp [a, b, hp]

theorem mass_exists_mem_le {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Finset κ)
    (E : κ → Ω → Prop) :
    mass p (fun x => ∃ k ∈ s, E k x) ≤ ∑ k ∈ s, mass p (E k) := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h0 : ∀ k ∈ s, 0 ≤ (if E k x then p x else 0) := fun k _ => by split <;> simp [hp]
  by_cases h : ∃ k ∈ s, E k x
  · obtain ⟨k, hk, hE⟩ := h
    rw [ite_eq_left ⟨k, hk, hE⟩]
    exact le_trans (by rw [ite_eq_left hE]) (single_le_sum h0 hk)
  · rw [ite_eq_right h]
    exact sum_nonneg h0

theorem mass_exists_mem_le_card {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Finset κ)
    (E : κ → Ω → Prop) {c : ℝ} (hc : ∀ k ∈ s, mass p (E k) ≤ c) :
    mass p (fun x => ∃ k ∈ s, E k x) ≤ s.card * c :=
  (mass_exists_mem_le hp s E).trans ((sum_le_sum hc).trans (by rw [sum_const, nsmul_eq_mul]))

theorem mass_eq_sum (p : Ω → ℝ) (E : Ω → Prop) :
    mass p E = ∑ x, p x * if E x then 1 else 0 := by
  simp only [mass, mul_ite, mul_one, mul_zero]

theorem mass_dominate {p q : Ω → ℝ} {K : ℝ} (h : ∀ x, p x ≤ K * q x) (E : Ω → Prop) :
    mass p E ≤ K * mass q E := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · exact h x
  · simp

theorem sum_ite_eq_mass (p : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    (∑ x, if E x then p x else 0) = mass p E := by
  unfold mass
  refine sum_congr rfl fun x _ => ?_
  congr

/-- Markov's inequality for a nonnegative function. -/
theorem mass_markov {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    {c : ℝ} (hc : 0 < c) : mass p (fun x => c ≤ f x) ≤ (∑ x, p x * f x) / c := by
  rw [le_div_iff₀ hc, mass, sum_mul]
  refine sum_le_sum fun x _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left ‹_› (hp x)
  · rw [zero_mul]
    exact mul_nonneg (hp x) (hf x)

omit [Fintype R] [DecidableEq ι] in
theorem weight_nonneg {w : ι → R → ℝ} (hw : ∀ i x, 0 ≤ w i x) (A : ι → R) : 0 ≤ weight w A :=
  prod_nonneg fun i _ => hw i _

theorem Law.weight {w : ι → R → ℝ} (hw : ∀ i, Law (w i)) : Law (weight w) where
  nonneg := weight_nonneg fun i => (hw i).nonneg
  sum_one := by
    have h := Fintype.prod_sum (fun i x => w i x)
    simp only [(hw _).sum_one, prod_const_one] at h
    exact h.symm

/-- Independent tests multiply. -/
theorem mass_forall (w : ι → R → ℝ) (T : ι → R → Prop) :
    mass (weight w) (fun A => ∀ i, T i (A i)) = ∏ i, mass (w i) (T i) := by
  unfold mass weight
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1

omit [Fintype R] [DecidableEq ι] in
theorem weight_dominate {w v : ι → R → ℝ} {K : ℝ} (hw : ∀ i x, 0 ≤ w i x)
    (h : ∀ i x, w i x ≤ K * v i x) (A : ι → R) :
    weight w A ≤ K ^ Fintype.card ι * weight v A := by
  unfold weight
  calc ∏ i, w i (A i) ≤ ∏ i, K * v i (A i) := prod_le_prod₀ (fun i _ => hw i _) fun i _ => h i _
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]

/-! ## Exposure of a fixed set of coordinates -/

/-- The coordinates in I are tested against fixed conditions. The others are tested
against conditions chosen from the values on I. -/
theorem expose (w : ι → R → ℝ) (hw : ∀ i, Law (w i)) (I : Finset ι)
    (T₀ : ι → R → Prop) (T : (ι → R) → ι → R → Prop)
    (hT : ∀ A B, (∀ i ∈ I, A i = B i) → T A = T B) {a c : ℝ} (hc : 0 ≤ c)
    (h₀ : ∀ i ∈ I, mass (w i) (T₀ i) ≤ a) (h : ∀ A, ∀ i ∉ I, mass (w i) (T A i) ≤ c) :
    mass (weight w) (fun A => (∀ i ∈ I, T₀ i (A i)) ∧ ∀ i ∉ I, T A i (A i)) ≤
      a ^ I.card * c ^ (Iᶜ).card := by
  rcases isEmpty_or_nonempty R with hR | ⟨⟨r₀⟩⟩
  · have hI : IsEmpty ι := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨i⟩ := hne
      have := (hw i).sum_one
      simp at this
    have e₁ : I = ∅ := Finset.eq_empty_of_isEmpty _
    have e₂ : Iᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    rw [e₁] at *
    rw [show (∅ : Finset ι)ᶜ = ∅ from Finset.eq_empty_of_isEmpty _]
    simpa using mass_le_one (Law.weight hw) _
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ : ι => R)
  -- a canonical extension of the exposed part
  let ext (x : {i // i ∈ I} → R) : ι → R := fun i => if hi : i ∈ I then x ⟨i, hi⟩ else r₀
  have hext (A : ι → R) : T A = T (ext (e A).1) := by
    apply hT
    intro i hi
    simp [ext, e, hi, Equiv.piEquivPiSubtypeProd]
  have hsplit (A : ι → R) : weight w A =
      (∏ i : {i // i ∈ I}, w i ((e A).1 i)) * ∏ i : {i // i ∉ I}, w i ((e A).2 i) := by
    unfold weight
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)]
    congr 1
    exact prod_congr (by ext; simp) fun _ _ => rfl
  let F (x : {i // i ∈ I} → R) (y : {i // i ∉ I} → R) : ℝ :=
    (if ∀ i, T₀ i.1 (x i) then ∏ i : {i // i ∈ I}, w i (x i) else 0) *
      if ∀ i : {i // i ∉ I}, T (ext x) i.1 (y i) then ∏ i : {i // i ∉ I}, w i (y i) else 0
  have h₁ : mass (weight w) (fun A => (∀ i ∈ I, T₀ i (A i)) ∧ ∀ i ∉ I, T A i (A i)) =
      ∑ z : ({i // i ∈ I} → R) × ({i // i ∉ I} → R), F z.1 z.2 := by
    unfold mass
    rw [← e.sum_comp]
    refine sum_congr rfl fun A _ => ?_
    have ea : (∀ i ∈ I, T₀ i (A i)) ↔ ∀ i : {i // i ∈ I}, T₀ i.1 ((e A).1 i) := by
      rw [Subtype.forall]; rfl
    have eb : (∀ i ∉ I, T A i (A i)) ↔
        ∀ i : {i // i ∉ I}, T (ext (e A).1) i.1 ((e A).2 i) := by
      rw [Subtype.forall, ← hext]; rfl
    dsimp only [F]
    rw [hsplit]
    by_cases ha' : ∀ i ∈ I, T₀ i (A i)
    · by_cases hb : ∀ i ∉ I, T A i (A i)
      · rw [ite_eq_left ⟨ha', hb⟩, ite_eq_left (ea.mp ha'), ite_eq_left (eb.mp hb)]
      · rw [ite_eq_right (fun hh => hb hh.2), ite_eq_right (fun hh => hb (eb.mpr hh)), mul_zero]
    · rw [ite_eq_right (fun hh => ha' hh.1), ite_eq_right (fun hh => ha' (ea.mpr hh)), zero_mul]
  rw [h₁, Fintype.sum_prod_type]
  have h₂ (x : {i // i ∈ I} → R) :
      ∑ y, F x y ≤ (if ∀ i, T₀ i.1 (x i) then ∏ i : {i // i ∈ I}, w i (x i) else 0) *
        c ^ (Iᶜ).card := by
    simp only [F, ← mul_sum]
    apply mul_le_mul_of_nonneg_left
    · have := mass_forall (fun i : {i // i ∉ I} => w i) (fun i => T (ext x) i.1)
      refine (le_of_eq ((sum_ite_eq_mass _ _).trans this)).trans ?_
      refine (prod_le_prod₀ (fun i _ => mass_nonneg (hw _).nonneg _)
        (fun i _ => h (ext x) i.1 i.2)).trans ?_
      rw [prod_const, card_univ]
      apply le_of_eq
      congr 1
      rw [Fintype.card_subtype]
      congr 1
      ext i; simp
    · split
      · exact prod_nonneg fun i _ => (hw _).nonneg _
      · exact le_rfl
  refine (sum_le_sum fun x _ => h₂ x).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
  have := mass_forall (fun i : {i // i ∈ I} => w i) (fun i => T₀ i.1)
  refine (le_of_eq ((sum_ite_eq_mass _ _).trans this)).trans ?_
  refine (prod_le_prod₀ (fun i _ => mass_nonneg (hw _).nonneg _)
    (fun i _ => h₀ i.1 i.2)).trans ?_
  rw [prod_const, card_univ, Fintype.card_coe]

/-- Exposure without conditions on the exposed coordinates. -/
theorem expose_tests (w : ι → R → ℝ) (hw : ∀ i, Law (w i)) (I : Finset ι)
    (T : (ι → R) → ι → R → Prop) (hT : ∀ A B, (∀ i ∈ I, A i = B i) → T A = T B) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ A, ∀ i ∉ I, mass (w i) (T A i) ≤ c) :
    mass (weight w) (fun A => ∀ i ∉ I, T A i (A i)) ≤ c ^ (Iᶜ).card := by
  have := expose w hw I (fun _ _ => True) T hT (a := 1) hc
    (fun i _ => mass_le_one (hw i) _) h
  simpa using this

/-- Tests indexed by a set of bounded size that depends on the exposed values only. -/
theorem expose_exists {P : Type} (w : ι → R → ℝ) (hw : ∀ i, Law (w i)) (I : Finset ι)
    (S : (ι → R) → Finset P) (T : P → (ι → R) → ι → R → Prop) {K : ℕ}
    (hS : ∀ A B, (∀ i ∈ I, A i = B i) → S A = S B) (hK : ∀ A, (S A).card ≤ K)
    (hT : ∀ q A B, (∀ i ∈ I, A i = B i) → T q A = T q B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A, ∀ q ∈ S A, ∀ i ∉ I, mass (w i) (T q A i) ≤ c) :
    mass (weight w) (fun A => ∃ q ∈ S A, ∀ i ∉ I, T q A i (A i)) ≤ K * c ^ (Iᶜ).card := by
  rcases isEmpty_or_nonempty P with hP | ⟨⟨q₀⟩⟩
  · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ K * c ^ (Iᶜ).card)
    exact sum_eq_zero fun A _ => ite_eq_right fun ⟨q, _⟩ => hP.elim q
  let pick (A : ι → R) (k : Fin K) : P := (S A).toList.getD k q₀
  let T' (k : Fin K) (A : ι → R) (i : ι) (r : R) : Prop := pick A k ∈ S A ∧ T (pick A k) A i r
  have hp : ∀ A B, (∀ i ∈ I, A i = B i) → pick A = pick B := by
    intro A B hAB
    simp only [pick, hS A B hAB]
  refine (mass_mono (Law.weight hw).nonneg (F := fun A => ∃ k ∈ (univ : Finset (Fin K)),
    ∀ i ∉ I, T' k A i (A i)) ?_).trans ?_
  · rintro A ⟨q, hq, ht⟩
    obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem (mem_toList.mpr hq)
    have hkK : k < K := by
      have := hK A
      rw [length_toList] at hk
      omega
    have e : pick A ⟨k, hkK⟩ = q := by
      simp only [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hk', Option.getD_some]
    exact ⟨⟨k, hkK⟩, mem_univ _, fun i hi => by rw [show T' ⟨k, hkK⟩ A i (A i) =
      (pick A ⟨k, hkK⟩ ∈ S A ∧ T (pick A ⟨k, hkK⟩) A i (A i)) from rfl, e]; exact ⟨hq, ht i hi⟩⟩
  · refine (mass_exists_mem_le_card (Law.weight hw).nonneg _ _ fun k _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin])
    apply expose_tests w hw I (T' k) _ hc
    · intro A i hi
      by_cases hm : pick A k ∈ S A
      · exact (mass_mono (hw i).nonneg fun r hr => hr.2).trans (h A _ hm i hi)
      · refine le_trans (le_of_eq ?_) hc
        exact sum_eq_zero fun r _ => ite_eq_right fun hr => hm hr.1
    · intro A B hAB
      funext i r
      simp only [T', hp A B hAB, hS A B hAB, hT _ A B hAB]

end FiniteMath.SecondTerm
end
