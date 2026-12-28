module

public import Review.NearFair.CopyLabels

@[expose] public section

/-!
# Product-law bounds for events determined by retained coordinates

If each assignment outside a selected coordinate set has at most one
extension in an event, the probability is at most the product of the
largest atoms on the selected coordinates. This is a finite product-law
statement; no independence or analytic hypothesis is left implicit.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

theorem prob_piW_le_of_unique_fibers {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → α → ℝ) (hμ : ∀ i, IsLaw (μ i))
    (S : ι → Prop) [DecidablePred S] (E : (ι → α) → Prop)
    {h : ℝ} (hh : 0 ≤ h) (hupper : ∀ i, S i → ∀ a, μ i a ≤ h)
    (hunique : ∀ x y, E x → E y → (∀ i, ¬S i → x i = y i) → x = y) :
    prob (piW μ) E ≤ h ^ Fintype.card {i // S i} := by
  classical
  let e := Equiv.piEquivPiSubtypeProd S (fun _ => α)
  let ν := fun i : {i // S i} => μ i
  let ξ := fun i : {i // ¬S i} => μ i
  have hweight (ω : ι → α) :
      piW μ ω = piW ν (e ω).1 * piW ξ (e ω).2 :=
    (Fintype.prod_subtype_mul_prod_subtype S (fun i => μ i (ω i))).symm
  have hselected (x : {i // S i} → α) : piW ν x ≤ h ^ Fintype.card {i // S i} := by
    unfold piW
    calc (∏ i, ν i (x i)) ≤ ∏ _ : {i // S i}, h :=
        prod_le_prod₀ (fun i _ => (hμ i).nonneg _) (fun i _ => hupper i i.property _)
      _ = _ := by simp
  have hremaining (z : {i // ¬S i} → α) : 0 ≤ piW ξ z :=
    prod_nonneg (fun i _ => (hμ i).nonneg _)
  have htotal : (∑ z, piW ξ z) = 1 := by
    rw [sum_piW]
    simp [ξ, fun i => (hμ i).sum_one]
  have hfiber (z : {i // ¬S i} → α) :
      (∑ x : {i // S i} → α, piW ν x * ind (E (e.symm (x, z)))) ≤
        h ^ Fintype.card {i // S i} := by
    have huniq (x y : {i // S i} → α)
        (hx : E (e.symm (x, z))) (hy : E (e.symm (y, z))) : x = y := by
      have heq : e.symm (x, z) = e.symm (y, z) := by
        apply hunique _ _ hx hy
        intro i hi
        have hx' := congrFun (congrArg Prod.snd (e.apply_symm_apply (x, z))) ⟨i, hi⟩
        have hy' := congrFun (congrArg Prod.snd (e.apply_symm_apply (y, z))) ⟨i, hi⟩
        exact hx'.trans hy'.symm
      exact congrArg Prod.fst (e.symm.injective heq)
    by_cases hex : ∃ x, E (e.symm (x, z))
    · obtain ⟨x, hx⟩ := hex
      calc (∑ y, piW ν y * ind (E (e.symm (y, z))))
          = piW ν x * ind (E (e.symm (x, z))) := by
            apply sum_eq_single x
            · intro y _ hy
              have hny : ¬E (e.symm (y, z)) := fun hy' => hy (huniq y x hy' hx)
              simp [ind, hny]
            · simp
        _ = piW ν x := by rw [ind_of hx, mul_one]
        _ ≤ _ := hselected x
    · have hn (x : {i // S i} → α) : ¬E (e.symm (x, z)) := fun hx => hex ⟨x, hx⟩
      simpa [ind, hn] using pow_nonneg hh (Fintype.card {i // S i})
  calc
    prob (piW μ) E =
        ∑ z : ({i // S i} → α) × ({i // ¬S i} → α),
          (piW ν z.1 * piW ξ z.2) * ind (E (e.symm z)) := by
      unfold prob
      simpa only [← hweight, e.symm_apply_apply] using e.sum_comp
        (fun z : ({i // S i} → α) × ({i // ¬S i} → α) =>
          (piW ν z.1 * piW ξ z.2) * ind (E (e.symm z)))
    _ = ∑ z : {i // ¬S i} → α,
        piW ξ z * (∑ x : {i // S i} → α, piW ν x * ind (E (e.symm (x, z)))) := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ z : {i // ¬S i} → α, piW ξ z * h ^ Fintype.card {i // S i} :=
      sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hfiber z) (hremaining z))
    _ = _ := by rw [← sum_mul, htotal, one_mul]

theorem columnMass_le_of_unique_fibers {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (S : ι → Prop) [DecidablePred S] (E : (ι → Bool) → Prop)
    (hunique : ∀ x y, E x → E y → (∀ i, ¬S i → x i = y i) → x = y) :
    columnMass p E ≤ h ^ Fintype.card {i // S i} := by
  apply prob_piW_le_of_unique_fibers (fun _ => bern p) (fun _ => isLaw_bern hp0 hp1) S E hh
  · intro i _ b
    cases b
    · exact hpc
    · exact hp
  · exact hunique

theorem prob_le_atom_of_subsingleton {α : Type*} [Fintype α]
    (μ : α → ℝ) (E : α → Prop) {h : ℝ} (hh : 0 ≤ h)
    (hupper : ∀ a, μ a ≤ h) (hunique : ∀ a b, E a → E b → a = b) :
    prob μ E ≤ h := by
  classical
  by_cases hex : ∃ a, E a
  · obtain ⟨a, ha⟩ := hex
    have heq : prob μ E = μ a := by
      unfold prob
      rw [sum_eq_single a]
      · rw [ind_of ha, mul_one]
      · intro b _ hb
        have hn : ¬E b := fun h => hb (hunique b a h ha)
        simp [ind, hn]
      · simp
    rw [heq]
    exact hupper a
  · have hn (a : α) : ¬E a := fun h => hex ⟨a, h⟩
    simpa [prob, ind, hn] using hh

/-- Conditional version for one coordinate. `H` ignores the coordinate,
and for fixed other coordinates `G` admits at most one value there. -/
theorem prob_piW_and_le_of_unique_coordinate {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → α → ℝ) (hμ : ∀ i, IsLaw (μ i)) (j : ι)
    (H G : (ι → α) → Prop) {h : ℝ} (hh : 0 ≤ h)
    (hupper : ∀ a, μ j a ≤ h)
    (hH : ∀ x a, H (Function.update x j a) ↔ H x)
    (hunique : ∀ x a b, G (Function.update x j a) → G (Function.update x j b) → a = b) :
    prob (piW μ) (fun x => H x ∧ G x) ≤ h * prob (piW μ) H := by
  classical
  have hinner (x : ι → α) :
      (∑ a, μ j a * ind (H (Function.update x j a) ∧ G (Function.update x j a))) ≤
        h * ind (H x) := by
    simp_rw [hH]
    by_cases hx : H x
    · simpa [prob, hx, ind_of] using prob_le_atom_of_subsingleton (μ j)
        (fun a => G (Function.update x j a)) hh hupper (hunique x)
    · simp [ind, hx]
  unfold prob
  rw [sum_piW_update j (hμ j).sum_one, mul_sum]
  apply sum_le_sum
  intro x _
  calc piW μ x * (∑ a, μ j a * ind (H (Function.update x j a) ∧ G (Function.update x j a)))
      ≤ piW μ x * (h * ind (H x)) :=
        mul_le_mul_of_nonneg_left (hinner x) (piW_nonneg (fun i a => (hμ i).nonneg a) x)
    _ = _ := by ring

theorem columnMass_copy_and_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (P : (ι → Bool) → Prop) (s : Bool) {i j : ι} (hij : i ≠ j)
    (hP : ∀ x b, P (Function.update x j b) ↔ P x) :
    columnMass p (fun x => P x ∧ x j = xor s (x i)) ≤ h * columnMass p P := by
  apply prob_piW_and_le_of_unique_coordinate (fun _ => bern p)
    (fun _ => isLaw_bern hp0 hp1) j P (fun x => x j = xor s (x i)) hh
  · intro b
    cases b
    · exact hpc
    · exact hp
  · exact hP
  · intro x a b ha hb
    simp only [Function.update_self, Function.update_of_ne hij] at ha hb
    exact ha.trans hb.symm

end

end NearFair
