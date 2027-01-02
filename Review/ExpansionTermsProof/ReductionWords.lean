module

public import Review.ExpansionTermsProof.ReductionBridge

@[expose] public section

/-! # Sums over the words of one random row or column -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology FiniteMath.Boundary
open scoped Classical

variable {m n d N s : ℕ} {ρ δ : ℝ}

/-- The probability of a property of a random word. -/
def wm (ρ δ : ℝ) (P : (Fin N → Fin 3) → Prop) : ℝ :=
  ∑ y, if P y then ∏ i, entry ρ δ (y i) else 0

theorem entry_sum (ρ δ : ℝ) : ∑ a, entry ρ δ a = 1 := by
  simp [entry, Fin.sum_univ_three]
  ring

theorem entry_nonneg (h : IsLaw ρ δ) (a : Fin 3) : 0 ≤ entry ρ δ a := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  have h6 : 0 ≤ 1 - ρ := by linarith
  fin_cases a
  · exact h1
  · exact mul_nonneg h6 (by linarith)
  · exact mul_nonneg h6 (by linarith)

theorem entry_le_atom (ρ δ : ℝ) (a : Fin 3) : entry ρ δ a ≤ atom ρ δ := by
  fin_cases a
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem atom_nonneg (h : IsLaw ρ δ) : 0 ≤ atom ρ δ := h.1.trans (le_max_left _ _)

theorem atom_le_one (h : IsLaw ρ δ) : atom ρ δ ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := abs_le.mp h3
  refine max_le h2 (max_le ?_ ?_) <;> nlinarith

theorem prod_entry_nonneg (h : IsLaw ρ δ) {ι : Type*} [Fintype ι] (y : ι → Fin 3) :
    0 ≤ ∏ i, entry ρ δ (y i) := prod_nonneg fun _ _ => entry_nonneg h _

theorem wm_nonneg (h : IsLaw ρ δ) (P : (Fin N → Fin 3) → Prop) : 0 ≤ wm ρ δ P := by
  refine sum_nonneg fun y _ => ?_
  split
  · exact prod_entry_nonneg h y
  · exact le_rfl

theorem wm_mono (h : IsLaw ρ δ) {P Q : (Fin N → Fin 3) → Prop} (hPQ : ∀ y, P y → Q y) :
    wm ρ δ P ≤ wm ρ δ Q := by
  refine sum_le_sum fun y _ => ?_
  by_cases hP : P y
  · rw [ite_eq_left hP, ite_eq_left (hPQ y hP)]
  · rw [ite_eq_right hP]
    split
    · exact prod_entry_nonneg h y
    · exact le_rfl

theorem wm_congr {P Q : (Fin N → Fin 3) → Prop} (h : ∀ y, P y ↔ Q y) : wm ρ δ P = wm ρ δ Q :=
  congrArg _ (funext fun y => propext (h y))

theorem words_sum (ρ δ : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] : ∑ y : ι → Fin 3, ∏ i, entry ρ δ (y i) = 1 := by
  rw [← Fintype.prod_sum fun (_ : ι) a => entry ρ δ a]
  simp [entry_sum]

theorem wm_true (ρ δ : ℝ) : wm ρ δ (fun _ : Fin N → Fin 3 => True) = 1 := by
  simp only [wm, ite_true]
  exact words_sum ρ δ (Fin N)

/-- Only the selected coordinates matter for a property of them. -/
theorem wm_restrict (ρ δ : ℝ) (e : Fin s ↪ Fin N) (P : (Fin s → Fin 3) → Prop) :
    wm ρ δ (fun y : Fin N → Fin 3 => P fun i => y (e i)) = wm ρ δ P := by
  have h := FiniteMath.NearFair.Analytic.expect_piW_embedding (fun _ : Fin N => entry ρ δ)
    (fun _ => entry_sum ρ δ) e (fun z => if P z then 1 else 0)
  simpa only [wm, Tikhomirov.piW, mul_ite, mul_one, mul_zero] using h

/-- If the other coordinates determine the `d` selected ones, then the probability is at most the
`d`-th power of the largest atom. -/
theorem wm_pivot (h : IsLaw ρ δ) (p : Fin d ↪ Fin N) (P : (Fin N → Fin 3) → Prop)
    (hP : ∀ y y', P y → P y' → (∀ i, i ∉ Set.range p → y i = y' i) → y = y') :
    wm ρ δ P ≤ atom ρ δ ^ d := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range p) (fun _ : Fin N => Fin 3)
  have hprod (a : ∀ _ : {i // i ∈ Set.range p}, Fin 3) (b : ∀ _ : {i // i ∉ Set.range p}, Fin 3) :
      ∏ i, entry ρ δ (e.symm (a, b) i) = (∏ i, entry ρ δ (a i)) * ∏ i, entry ρ δ (b i) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ Set.range p)]
    congr 1
    · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
      congr 1
      exact dite_eq_left i.2
    · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
      congr 1
      exact dite_eq_right i.2
  have hcard : Fintype.card {i // i ∈ Set.range p} = d := by
    have := Set.card_range_of_injective p.injective
    rw [Fintype.card_fin] at this
    exact (Fintype.card_congr (Equiv.refl _)).trans this
  have hin (b : ∀ _ : {i // i ∉ Set.range p}, Fin 3) :
      (∑ a, if P (e.symm (a, b)) then ∏ i, entry ρ δ (a i) else 0) ≤ atom ρ δ ^ d := by
    by_cases hb : ∃ a, P (e.symm (a, b))
    · obtain ⟨a, ha⟩ := hb
      rw [sum_eq_single a]
      · rw [ite_eq_left ha]
        refine (Finset.prod_le_prod₀ (fun i _ => entry_nonneg h _) fun i _ => entry_le_atom ρ δ _).trans ?_
        rw [prod_const, card_univ, hcard]
      · intro a' _ hne
        refine ite_eq_right fun ha' => hne ?_
        have := hP _ _ ha' ha fun i hi => by
          change (if h : i ∈ Set.range p then a' ⟨i, h⟩ else b ⟨i, h⟩) =
            if h : i ∈ Set.range p then a ⟨i, h⟩ else b ⟨i, h⟩
          rw [dite_eq_right hi, dite_eq_right hi]
        exact (Prod.ext_iff.mp (e.symm.injective this)).1
      · exact fun hn => absurd (mem_univ a) hn
    · rw [sum_eq_zero fun a _ => ite_eq_right fun ha => hb ⟨a, ha⟩]
      exact pow_nonneg (atom_nonneg h) d
  calc wm ρ δ P = ∑ q : (∀ _ : {i // i ∈ Set.range p}, Fin 3) × (∀ _ : {i // i ∉ Set.range p}, Fin 3),
        if P (e.symm q) then ∏ i, entry ρ δ (e.symm q i) else 0 := (e.symm.sum_comp _).symm
    _ = ∑ b, ∑ a, if P (e.symm (a, b)) then ∏ i, entry ρ δ (e.symm (a, b) i) else 0 :=
        Fintype.sum_prod_type_right _
    _ = ∑ b, (∏ i, entry ρ δ (b i)) * ∑ a, if P (e.symm (a, b)) then ∏ i, entry ρ δ (a i) else 0 := by
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [hprod, mul_ite, mul_zero, mul_comm]
    _ ≤ ∑ b : (∀ _ : {i // i ∉ Set.range p}, Fin 3), (∏ i, entry ρ δ (b i)) * atom ρ δ ^ d :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hin b) (prod_entry_nonneg h b)
    _ = atom ρ δ ^ d := by rw [← sum_mul, words_sum, one_mul]

theorem letter_injective : Function.Injective letter := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [letter] at h)

/-- A space of dimension `d` has probability at most the `d`-th power of the largest atom. -/
theorem mass_le (h : IsLaw ρ δ) (H : Relations m) (hd : finrank ℝ H = d) :
    mass ρ δ H ≤ atom ρ δ ^ d := by
  subst hd
  obtain ⟨C⟩ := Core.exists_chart H
  refine wm_pivot h C.idx (fun y => Satisfies H fun i => letter (y i)) fun y y' hy hy' he => ?_
  have hz : ∀ i, i ∉ Set.range C.idx → letter (y i) - letter (y' i) = 0 := fun i hi => by
    rw [he i hi, sub_self]
  have hs : ∀ u ∈ H, ∑ k, u (C.idx k) * (letter (y (C.idx k)) - letter (y' (C.idx k))) = 0 := by
    intro u hu
    rw [← sub_eq_zero.mpr ((hy u hu).trans (hy' u hu).symm), ← sum_sub_distrib]
    simp only [← mul_sub]
    refine Fintype.sum_of_injective C.idx C.idx.injective _ _ ?_ fun _ => rfl
    intro i hi
    rw [hz i hi, mul_zero]
  funext i
  by_cases hi : i ∈ Set.range C.idx
  · obtain ⟨k, rfl⟩ := hi
    have h1 := hs (C.read.symm (Pi.single k 1)) (C.read.symm (Pi.single k 1)).2
    simp only [← C.read_apply, LinearEquiv.apply_symm_apply] at h1
    rw [sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h1
    simp only [Pi.single_eq_same, one_mul] at h1
    exact letter_injective (sub_eq_zero.mp h1)
  · exact he i hi

/-! ## Extension by zero -/

theorem satisfies_map (e : Fin s ↪ Fin m) (K : Relations s) (x : Fin m → ℝ) :
    Satisfies (K.map (Function.ExtendByZero.linearMap ℝ ℝ e)) x ↔ Satisfies K fun i => x (e i) := by
  have hs (u : Fin s → ℝ) : ∑ i, (Function.extend e u 0) i * x i = ∑ k, u k * x (e k) := by
    refine (Fintype.sum_of_injective e e.injective _ _ ?_ fun k => ?_).symm
    · intro i hi
      rw [Function.extend_apply' _ _ _ (by simpa using hi)]
      simp
    · rw [e.injective.extend_apply]
  constructor
  · intro h u hu
    rw [← hs u]
    exact h _ (Submodule.mem_map_of_mem hu)
  · rintro h _ ⟨u, hu, rfl⟩
    exact (hs u).trans (h u hu)

/-- Passing to more labels changes neither the dimension nor the probability. -/
theorem mass_map (ρ δ : ℝ) (e : Fin s ↪ Fin m) (K : Relations s) :
    mass ρ δ (K.map (Function.ExtendByZero.linearMap ℝ ℝ e)) = mass ρ δ K := by
  refine Eq.trans ?_ (wm_restrict ρ δ e fun y => Satisfies K fun i => letter (y i))
  exact wm_congr fun y => satisfies_map e K _

theorem finrank_map (e : Fin s ↪ Fin m) (K : Relations s) :
    finrank ℝ (K.map (Function.ExtendByZero.linearMap ℝ ℝ e)) = finrank ℝ K := by
  have hi : Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ e) :=
    Function.extend_injective e.injective (0 : Fin m → ℝ)
  exact (Submodule.equivMapOfInjective _ hi K).finrank_eq.symm

end FiniteMath.Verification.ExpansionTermsReduction
end
