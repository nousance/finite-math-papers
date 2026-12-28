module

public import Review.ExpansionProof.Model
public import Review.ExpansionProof.QuotientPhase
public import Review.ExpansionProof.QuotientRows

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

variable {m l : ℕ} {A : ZMatrix m l}

open FiniteMath.Review.ExpansionIndex.Characters

/-- Complex characters of the additive column quotient, multiplied pointwise. -/
abbrev ColumnDual (A : ZMatrix m l) := AddChar (ColumnQuotient A) ℂ

/-- All annihilating rows correspond to characters killed by q. -/
def annihilatorEquiv (A : ZMatrix m l) (q : ℕ) [NeZero q] :
    {w : Fin m → Fin q // kills q (liftRow w) A} ≃ {ψ : ColumnDual A // ψ ^ q = 1} :=
  (residueRowEquiv A q).trans <| Equiv.ofBijective
    (fun f => ⟨(cyclicPhase q).compAddMonoidHom f, phase_pow_eq_one f⟩) (by
      constructor
      · intro f g h
        apply AddChar.compAddMonoidHom_injective_right _ (cyclicPhase_injective q)
        exact congrArg Subtype.val h
      · rintro ⟨ψ, hψ⟩
        obtain ⟨f, hf⟩ := exists_phase_factor ψ hψ
        exact ⟨f, Subtype.ext hf.symm⟩)

/-- The order is exactly q if and only if the row is primitive modulo q. -/
theorem annihilatorEquiv_order_eq_iff {q : ℕ} [NeZero q]
    (w : {w : Fin m → Fin q // kills q (liftRow w) A}) :
    orderOf (annihilatorEquiv A q w).val = q ↔ primitive q (liftRow w.val) :=
  (phase_order_eq_iff_surjective (quotientRowHom w.property)).trans
    (quotientRowHom_surjective_iff w.property)

/-- Count each character at its exact order, including the trivial character at one. -/
def annRowsEquiv (A : ZMatrix m l) (q : ℕ) [NeZero q] :
    ↥(annRows q A) ≃ {ψ : ColumnDual A // orderOf ψ = q} := by
  calc
    ↥(annRows q A) ≃ {w : Fin m → Fin q // kills q (liftRow w) A ∧ primitive q (liftRow w)} :=
      Equiv.subtypeEquivRight (fun _ => mem_annRows.trans and_comm)
    _ ≃ {w : {w : Fin m → Fin q // kills q (liftRow w) A} // primitive q (liftRow w.val)} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    _ ≃ {ψ : {ψ : ColumnDual A // ψ ^ q = 1} // orderOf ψ.val = q} :=
      (annihilatorEquiv A q).subtypeEquiv (fun w => (annihilatorEquiv_order_eq_iff w).symm)
    _ ≃ {ψ : ColumnDual A // orderOf ψ = q} :=
      Equiv.subtypeSubtypeEquivSubtype (p := fun ψ : ColumnDual A => ψ ^ q = 1)
        (q := fun ψ : ColumnDual A => orderOf ψ = q) (fun {ψ} hψ => by rw [← hψ, pow_orderOf_eq_one])

/-- Every parity annihilator contributes, including the zero row. -/
theorem K₂_eq_parityKernel (A : ZMatrix m l) :
    K₂ A = Nat.card (parityKernel (ColumnDual A)) := by
  have e : ↥(parityRows A) ≃ ↥(parityKernel (ColumnDual A)) :=
    (Equiv.subtypeEquivRight (fun _ => mem_parityRows)).trans (annihilatorEquiv A 2)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem annRows_card_eq (A : ZMatrix m l) (q : ℕ) [NeZero q] :
    (annRows q A).card = Nat.card {ψ : ColumnDual A // orderOf ψ = q} := by
  rw [← Nat.card_congr (annRowsEquiv A q), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Partition the moderate-order characters by their exact positive orders. -/
theorem full.Y_eq_characterCount (hA : full A) (B : ℝ) :
    Y B A = characterCount (ColumnDual A) B := by
  have : Finite (ColumnQuotient A) := hA.finite_columnQuotient
  let _ := Fintype.ofFinite (ColumnDual A)
  let s := Finset.univ.filter (fun ψ : ColumnDual A => (orderOf ψ : ℝ) ≤ B)
  have hm : Set.MapsTo orderOf (↑s : Set (ColumnDual A)) ↑(Icc 1 ⌊B⌋₊) := by
    intro ψ hψ
    exact mem_Icc.mpr ⟨orderOf_pos ψ, Nat.le_floor (mem_filter.mp hψ).2⟩
  rw [Y, characterCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro q hq
  have hpos : 0 < q := (mem_Icc.mp hq).1
  have : NeZero q := ⟨hpos.ne'⟩
  have hB : (q : ℝ) ≤ B := (Nat.le_floor_iff' hpos.ne').mp (mem_Icc.mp hq).2
  rw [annRows_card_eq A q, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext ψ
  simp only [s, mem_filter, mem_univ, true_and]
  exact ⟨fun he => ⟨he.symm ▸ hB, he⟩, And.right⟩

end FiniteMath.Boundary
end
