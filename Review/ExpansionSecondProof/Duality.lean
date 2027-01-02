module

public import Review.ExpansionSecondProof.SplitOrder
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-! # Removable columns lie in the span of the others modulo q -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function
open ZMod (stdAddChar)
open scoped Classical

variable {m N q : ℕ}

/-- Every character of the residues modulo q is a multiple of the standard one. -/
theorem exists_shift [NeZero q] (ψ : AddChar (ZMod q) ℂ) : ∃ v : ZMod q, ∀ t, ψ t = stdAddChar (v * t) := by
  have hinj : Injective fun v : ZMod q => AddChar.mulShift (stdAddChar (N := q)) v :=
    AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar q)
  have hbij : Bijective fun v : ZMod q => AddChar.mulShift (stdAddChar (N := q)) v := by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨hinj, rfl⟩
  obtain ⟨v, hv⟩ := hbij.2 ψ
  exact ⟨v, fun t => by rw [← hv]; rfl⟩

/-- Characters separate a vector from a subgroup of vectors of residues. -/
theorem mem_of_annihilators [NeZero q] (H : AddSubgroup (Fin m → ZMod q)) (a : Fin m → ZMod q)
    (h : ∀ v : Fin m → ZMod q, (∀ x ∈ H, ∑ i, v i * x i = 0) → ∑ i, v i * a i = 0) : a ∈ H := by
  by_contra ha
  have h0 : (QuotientAddGroup.mk' H) a ≠ 0 := fun h => ha ((QuotientAddGroup.eq_zero_iff a).mp h)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr h0
  let χ : AddChar (Fin m → ZMod q) ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' H)
  have hv (i : Fin m) := exists_shift (χ.compAddMonoidHom (AddMonoidHom.single (fun _ => ZMod q) i))
  choose v hv using hv
  have hsum {G : Type} [AddCommMonoid G] (φ : AddChar G ℂ) (f : Fin m → G) :
      φ (∑ i, f i) = ∏ i, φ (f i) :=
    map_prod φ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) univ
  have hχ (x : Fin m → ZMod q) : χ x = stdAddChar (∑ i, v i * x i) := by
    rw [hsum]
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [hsum]
    exact prod_congr rfl fun i _ => hv i (x i)
  refine hψ ?_
  change χ a = 1
  rw [hχ, h v fun x hx => ?_, AddChar.map_zero_eq_one]
  apply ZMod.injective_stdAddChar
  rw [← hχ, AddChar.map_zero_eq_one]
  change ψ ((QuotientAddGroup.mk' H) x) = 1
  rw [show (QuotientAddGroup.mk' H) x = 0 from (QuotientAddGroup.eq_zero_iff x).mpr hx,
    AddChar.map_zero_eq_one]

/-- The column lies in the span of the others modulo q. -/
theorem Can.span {q : ℕ} (hq : 0 < q) {B : Fin m → Fin N → Fin 5} {j : Fin N} (h : Can q B j) :
    ∃ u : Fin N → ℤ, u j = 0 ∧ ∀ i, (q : ℤ) ∣ ∑ k, u k * val (B i k) - val (B i j) := by
  have : NeZero q := ⟨hq.ne'⟩
  let w (k : Fin N) (i : Fin m) : ZMod q := if k = j then 0 else (val (B i k) : ZMod q)
  have hmem : (fun i => (val (B i j) : ZMod q)) ∈
      (Submodule.span ℤ (Set.range w)).toAddSubgroup := by
    refine mem_of_annihilators _ _ fun v hv => ?_
    have h₁ := h.2 (fun i => ((v i).val : ℤ)) fun k hk => by
      have h₂ := hv (w k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h₂]
      unfold dot col
      push_cast
      refine sum_congr rfl fun i _ => ?_
      simp only [w]
      rw [ite_eq_right hk, ZMod.natCast_zmod_val]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h₁
    rw [← h₁]
    unfold dot col
    push_cast
    exact sum_congr rfl fun i _ => by rw [ZMod.natCast_zmod_val]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (show (fun i => (val (B i j) : ZMod q)) ∈ Submodule.span ℤ (Set.range w) from hmem)
  refine ⟨fun k => if k = j then 0 else c k, ite_eq_left rfl, fun i => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h₁ := congrFun hc i
  rw [Finset.sum_apply] at h₁
  push_cast
  rw [← h₁, sub_eq_zero]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, zsmul_eq_mul, w]
  split <;> simp

/-- The column lies in the rational span of the others. -/
theorem Can.rational {q : ℕ} {B : Fin m → Fin N → Fin 5} {j : Fin N} (h : Can q B j) :
    ∃ u : Fin N → ℚ, u j = 0 ∧ ∀ i, ∑ k, u k * (val (B i k) : ℚ) = val (B i j) := by
  obtain ⟨⟨k, hk, hkj⟩, _⟩ := h
  have hkj' : (k j : ℚ) ≠ 0 := by exact_mod_cast hkj
  refine ⟨fun a => if a = j then 0 else -(k a : ℚ) / k j, ite_eq_left rfl, fun i => ?_⟩
  have h₁ : ∑ a, (k a : ℚ) * val (B i a) = 0 := by
    have := congrArg ((↑) : ℤ → ℚ) (hk i)
    unfold dot at this
    push_cast at this
    exact this
  rw [← add_sum_erase _ _ (mem_univ j)] at h₁ ⊢
  dsimp only
  rw [ite_eq_left rfl, zero_mul, zero_add]
  have h₂ : ∑ a ∈ univ.erase j, (if a = j then 0 else -(k a : ℚ) / k j) * (val (B i a) : ℚ) =
      -(∑ a ∈ univ.erase j, (k a : ℚ) * val (B i a)) / k j := by
    rw [← sum_neg_distrib, sum_div]
    refine sum_congr rfl fun a ha => ?_
    rw [ite_eq_right (ne_of_mem_erase ha)]; ring
  rw [h₂, div_eq_iff hkj']
  linear_combination -h₁

end FiniteMath.SecondTerm
end
