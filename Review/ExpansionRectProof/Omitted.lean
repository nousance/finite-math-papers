module

public import Review.ExpansionProof.OneLong

@[expose] public section

/-!
# The omitted columns with the exact exceptional event at zero

The library bound pays for exceptional atoms at every center. Here only
the zero center is charged, as in the paper.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Filter FiniteMath.Review
open scoped Classical Matrix

variable {m l t s b : ℕ} {ρ δ d : ℝ}

/-- Some long relation is orthogonal to a fresh column with probability above d. -/
def zeroBad (ρ δ d : ℝ) (s : ℕ) (y : Sample m l) : Prop :=
  ∃ u, normal y u ∧ s < twoSupport u ∧ d < ExpansionInput.freshAtom ρ δ u 0

theorem zeroBad_projected {y : Sample m l} (h : zeroBad ρ δ d s y) :
    twoProjected ρ δ d s ⊥ y := by
  obtain ⟨u, hu, hs, hd⟩ := h
  obtain ⟨a, ha, hunit⟩ := HeadLaw.unit_scale u ((Nat.zero_le s).trans_lt hs)
  refine ⟨a • u, hunit, by rwa [HeadLaw.support_smul ha], ?_, 0, ?_⟩
  · rw [Submodule.mem_bot]
    ext j
    have hn : normal y (a • u) := by
      rw [normal_iff_vecMul_eq_zero, Matrix.smul_vecMul, (normal_iff_vecMul_eq_zero y u).mp hu,
        smul_zero]
    exact hn j
  · have := HeadLaw.atom_smul (ρ := ρ) (δ := δ) ha u 0
    rw [mul_zero] at this
    rwa [this]

private theorem test_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    {y : Sample m t} (hlong : ∃ u, normal y u ∧ s < twoSupport u)
    (hgood : ¬zeroBad ρ δ d s y) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun z : Sample m b => ∀ u, normal y u → normal z u) ≤
      d^b := by
  obtain ⟨u, hu, hs⟩ := hlong
  have hsmall : ExpansionInput.freshAtom ρ δ u 0 ≤ d :=
    le_of_not_gt fun h => hgood ⟨u, hu, hs, h⟩
  rw [← Input_atom] at hsmall
  have hp := pos_nonneg hρ' hδ
  have hb := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hb (F := fun z => normal z u) (fun _ h => h _ hu)).trans ?_
  refine (prob_all_col b (fun w => (∑ i, (vector w i : ℝ) * u i) = 0)).trans_le ?_
  refine pow_le_pow_left₀ ?_ hsmall _
  refine sum_nonneg fun w _ => ?_
  split
  · exact colMass_nonneg hρ hp hb _
  · exact le_rfl

private theorem fixed_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d)
    {r : Fin t → Fin l} {c : Fin b → Fin l} (hr : Function.Injective r)
    (hc : Function.Injective c) (hrc : ∀ i j, r i ≠ c j) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => longEvent t s x ∧ spanningColumns x r) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (zeroBad (m := m) (l := t) ρ δ d s) + d^b := by
  let bad := zeroBad (m := m) (l := t) ρ δ d s
  let P (y : Sample m t) := (∃ u, normal y u ∧ s < twoSupport u) ∧ ¬bad y
  let Q (y : Sample m t) (z : Sample m b) := ∀ u, normal y u → normal z u
  let E (x : Sample m l) := bad (subSample id r x)
  let G (x : Sample m l) := P (subSample id r x) ∧ Q (subSample id r x) (subSample id c x)
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  have hsum := pos_neg_sum ρ δ
  have hE : prob ρ (pos ρ δ) (neg ρ δ) E ≤ prob ρ (pos ρ δ) (neg ρ δ) bad :=
    (prob_subSample hsum Function.injective_id hr bad).le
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

/-- Estimate (3.1) of the paper, for all finite sizes. -/
theorem omitted_le (ht : t ≤ l) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d) :
    prob ρ (pos ρ δ) (neg ρ δ) (longEvent (m := m) (l := l) t s) ≤
      (Nat.choose l t : ℝ) *
        (prob ρ (pos ρ δ) (neg ρ δ) (zeroBad (m := m) (l := t) ρ δ d s) + d^(l-t)) := by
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
  refine le_trans ?_ (fixed_le hρ hρ' hδ hd r.injective c.injective hrc)
  apply prob_mono hρ hp hn
  rintro _ ⟨_, h⟩
  exact h

/-- One support bound precedes the threshold base β. -/
theorem zeroBad_rate (a : ℕ) (T : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) :
    ∃ s : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ) (zeroBad (m := t+a) (l := t) ρ δ (β^t) s) ≤ ξ^t := by
  obtain ⟨s, _, h⟩ := Prescribed.uniform_atoms (le_max_right T 0) hξ hξ'.le
  refine ⟨s, fun β hβ hβ' => ?_⟩
  obtain ⟨ε, hε, hε', hatom⟩ := h β hβ hβ'
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hatom a, Square.eventually_bias_small (max T 0)] with t ht hsmall ρ δ hρ hρ' hδ
  have hT := hδ.trans (le_max_left T 0)
  have hd := hsmall δ hT
  refine le_trans (prob_mono hρ (pos_nonneg (hρ'.trans hε') hd) (neg_nonneg (hρ'.trans hε') hd)
    fun _ => zeroBad_projected) ?_
  exact ht (t+a) t 0 le_rfl (by omega) (by omega) (by omega) (Nat.zero_le _)
    ρ δ hρ hρ' hd hT ⊥ (by simp)

end FiniteMath.Boundary.OneSide
end
