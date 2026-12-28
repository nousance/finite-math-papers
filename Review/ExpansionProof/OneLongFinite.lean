module

public import Review.ExpansionProof.OneLongDefs
public import Review.ExpansionProof.SpanSelection
public import Review.ExpansionProof.LawHead

@[expose] public section

/-!
# Paying for all columns outside a spanning set

A long left relation on the whole matrix restricts to the selected columns.
Spanning then guarantees that every left relation on the restriction persists.
This allows the choice of a single long relation from the retained data alone.
The presence of other, shorter relations is immaterial.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset FiniteMath.Review
open scoped Classical Matrix

variable {m l t s b : ℕ} {ρ δ d e : ℝ}

/-- On a good retained block, choose a long relation, normalize it, and test
the omitted columns against it under their original product law. -/
private theorem test_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    {y : Sample m t} (hlong : ∃ u, normal y u ∧ s < twoSupport u)
    (hgood : ¬twoProjected ρ δ d s ⊥ y) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun z : Sample m b => ∀ u, normal y u → normal z u) ≤
      d^b := by
  obtain ⟨u, hu, hs⟩ := hlong
  obtain ⟨a, ha, hunit⟩ := HeadLaw.unit_scale u ((Nat.zero_le s).trans_lt hs)
  have hn : normal y (a • u) := by
    rw [normal_iff_vecMul_eq_zero, Matrix.smul_vecMul, (normal_iff_vecMul_eq_zero y u).mp hu,
      smul_zero]
  have hsmall : ExpansionInput.freshAtom ρ δ (a • u) 0 ≤ d := by
    by_contra! h
    apply hgood
    refine ⟨a • u, hunit, ?_, ?_, 0, h⟩
    · rwa [HeadLaw.support_smul ha]
    · rw [Submodule.mem_bot]
      ext j
      exact hn j
  rw [← Input_atom] at hsmall
  have hp := pos_nonneg hρ' hδ
  have hb := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hb (F := fun z => normal z (a • u)) (fun _ h => h _ hn)).trans ?_
  refine (prob_all_col b (fun w => (∑ i, (vector w i : ℝ) * (a • u) i) = 0)).trans_le ?_
  refine pow_le_pow_left₀ ?_ hsmall _
  refine sum_nonneg fun w _ => ?_
  split
  · exact colMass_nonneg hρ hp hb _
  · exact le_rfl

/-- The spanning condition is used only for the implication to necessary
tests. The exceptional event is charged without conditioning on spanning. -/
private theorem fixed_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d)
    {r : Fin t → Fin l} {c : Fin b → Fin l} (hr : Function.Injective r)
    (hc : Function.Injective c) (hrc : ∀ i j, r i ≠ c j)
    (hatom : prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m) (l := t) ρ δ d s ⊥) ≤ e) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => longEvent t s x ∧ spanningColumns x r) ≤
      e + d^b := by
  let bad := twoProjected (m := m) (l := t) ρ δ d s ⊥
  let P (y : Sample m t) := (∃ u, normal y u ∧ s < twoSupport u) ∧ ¬bad y
  let Q (y : Sample m t) (z : Sample m b) := ∀ u, normal y u → normal z u
  let E (x : Sample m l) := bad (subSample id r x)
  let G (x : Sample m l) := P (subSample id r x) ∧ Q (subSample id r x) (subSample id c x)
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  have hsum := pos_neg_sum ρ δ
  have hE : prob ρ (pos ρ δ) (neg ρ δ) E ≤ e :=
    (prob_subSample hsum Function.injective_id hr bad).trans_le hatom
  have hG : prob ρ (pos ρ δ) (neg ρ δ) G ≤ d^b := by
    refine (prob_blocks_and_le hρ hp hn hsum (hr.prodMap Function.injective_id)
      (hc.prodMap Function.injective_id) (fun i j h => hrc i.1 j.1 (congrArg Prod.fst h))
      P Q (fun _ h => test_le hρ hρ' hδ h.1 h.2)).trans ?_
    exact mul_le_of_le_one_left (pow_nonneg hd _) (prob_le_one hρ hp hn hsum P)
  refine le_trans ?_ ((prob_or_le hρ hp hn E G).trans (add_le_add hE hG))
  apply prob_mono hρ hp hn
  rintro x ⟨⟨_, u, hu, hs⟩, hspan⟩
  by_cases h : E x
  · exact Or.inl h
  have hfull := (normal_iff_vecMul_eq_zero x u).mpr hu
  exact Or.inr ⟨⟨⟨u, fun j => hfull (r j), hs⟩, h⟩,
    fun v hv j => hspan.normal_strip (r := id) hv (c j)⟩

/-- Finite bound from an all-center estimate on just the retained block.
No estimate of a square singularity probability occurs in this argument. -/
theorem longEvent_le (ht : t ≤ l) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hd : 0 ≤ d)
    (hatom : prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m) (l := t) ρ δ d s ⊥) ≤ e) :
    prob ρ (pos ρ δ) (neg ρ δ) (longEvent (m := m) (l := l) t s) ≤
      (Nat.choose l t : ℝ) * (e + d^(l-t)) := by
  let S := powersetCard t (univ : Finset (Fin l))
  let P (J : Finset (Fin l)) (x : Sample m l) := ∃ hJ : J.card = t,
    longEvent t s x ∧ spanningColumns x (J.orderEmbOfFin hJ)
  have hcover (x : Sample m l) (hx : longEvent t s x) : ∃ J ∈ S, P J x := by
    obtain ⟨J, hJ, hspan⟩ := exists_spanning_columns x hx.1 ht
    exact ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJ⟩, hJ, hx, hspan⟩
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hn hcover).trans ((prob_exists_mem_le hρ hp hn S P).trans ?_)
  have hS : S.card = Nat.choose l t := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hS, ← nsmul_eq_mul]
  refine sum_le_card_nsmul S _ _ ?_
  intro J hj
  have hJ := (mem_powersetCard.mp hj).2
  have hJ' : Jᶜ.card = l-t := by rw [card_compl, Fintype.card_fin, hJ]
  let r := J.orderEmbOfFin hJ
  let c := Jᶜ.orderEmbOfFin hJ'
  have hrc (i j) : r i ≠ c j := by
    intro h
    exact mem_compl.mp (Jᶜ.orderEmbOfFin_mem hJ' j) (h ▸ J.orderEmbOfFin_mem hJ i)
  refine le_trans ?_ (fixed_le hρ hρ' hδ hd r.injective c.injective hrc hatom)
  apply prob_mono hρ hp hn
  rintro _ ⟨_, h⟩
  exact h

end FiniteMath.Boundary.OneSide
end
