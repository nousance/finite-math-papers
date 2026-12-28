module

public import Review.ExpansionProof.PrescribedTest

@[expose] public section

/-!
# A strip estimate for an arbitrary prescribed border

First fix the labels to retain. Charge the atom exception on those labels
without any conditioning. On the complement charge the necessary tests
alone on the omitted entries and retain the full event on the restriction.
The resulting bound is uniform over the spanning choices.
-/

noncomputable section
namespace FiniteMath.Boundary.Prescribed

open Finset
open scoped Classical Matrix

variable {m l p q k s t : ℕ} {ρ δ d e U : ℝ}

theorem fixed_strip_le (ht : t < p+m) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hd : 0 ≤ d) (C : Block p q) (F : Block p l) (G : Block m q)
    {r : Fin k → Fin l} {v : ℕ} {c : Fin v → Fin l}
    (hr : Function.Injective r) (hc : Function.Injective c) (hrc : ∀ i j, r i ≠ c j)
    (hatom : AtomBound ρ δ d e s m k p) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => event t s C F G x ∧ spans (array C F G x) r) ≤
      e + prob ρ (pos ρ δ) (neg ρ δ) (event t s C (F.submatrix id r) G) * d^v := by
  let B := F.submatrix id r
  let bad := twoProjected (m := m) ρ δ d s (LinearMap.range (topMap B))
  let P (y : Sample m k) := event t s C B G y ∧ ¬bad y
  let Q := tests C B G (F.submatrix id c)
  let X (x : Sample m l) := bad (subSample id r x)
  let Y (x : Sample m l) := P (subSample id r x) ∧ Q (subSample id r x) (subSample id c x)
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  have hsum := pos_neg_sum ρ δ
  have hbad : prob ρ (pos ρ δ) (neg ρ δ) X ≤ e := by
    unfold X
    rw [prob_subSample hsum Function.injective_id hr bad]
    exact hatom _ (topMap_finrank B)
  have hgood : prob ρ (pos ρ δ) (neg ρ δ) Y ≤
      prob ρ (pos ρ δ) (neg ρ δ) (event t s C B G) * d^v := by
    refine (prob_blocks_and_le hρ hp hn hsum (hr.prodMap Function.injective_id)
      (hc.prodMap Function.injective_id) (fun i j h => hrc i.1 j.1 (congrArg Prod.fst h))
      P Q (fun _ h => tests_le ht hρ hρ' hδ _ h.1 h.2)).trans ?_
    exact mul_le_mul_of_nonneg_right (prob_mono hρ hp hn (fun _ h => h.1)) (pow_nonneg hd v)
  refine le_trans ?_ ((prob_or_le hρ hp hn X Y).trans (add_le_add hbad hgood))
  apply prob_mono hρ hp hn
  rintro x ⟨hx, hspan⟩
  by_cases h : X x
  · exact Or.inl h
  exact Or.inr ⟨⟨event_cols hx hr hspan, h⟩, tests_of_spans c hspan⟩

/-- Retain k random columns and all q prescribed columns. The event on
the smaller array can itself be bounded by a further strip estimate. -/
theorem strip_le (ht : t < p+m) (ht' : t ≤ q+k) (hk : k ≤ l)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hd : 0 ≤ d) (C : Block p q) (F : Block p l) (G : Block m q)
    (hatom : AtomBound ρ δ d e s m k p)
    (hU : ∀ r : Fin k → Fin l, Function.Injective r →
      prob ρ (pos ρ δ) (neg ρ δ) (event t s C (F.submatrix id r) G) ≤ U) :
    prob ρ (pos ρ δ) (neg ρ δ) (event t s C F G) ≤
      (Nat.choose l k : ℝ) * (e + U * d^(l-k)) := by
  let S := powersetCard k (univ : Finset (Fin l))
  let P (J : Finset (Fin l)) (x : Sample m l) := ∃ hJ : J.card = k,
    event t s C F G x ∧ spans (array C F G x) (J.orderEmbOfFin hJ)
  have hcover (x : Sample m l) (hx : event t s C F G x) : ∃ J ∈ S, P J x := by
    obtain ⟨J, hJ, hspan⟩ := exists_spanning (A := array C F G x)
      hx.2.2.independent (hx.1.trans ht') hk
    exact ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJ⟩, hJ, hx, hspan⟩
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hn hcover).trans ((prob_exists_mem_le hρ hp hn S P).trans ?_)
  have hS : S.card = Nat.choose l k := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hS, ← nsmul_eq_mul]
  refine sum_le_card_nsmul S _ _ ?_
  intro J hj
  have hJ := (mem_powersetCard.mp hj).2
  have hJ' : Jᶜ.card = l-k := by rw [card_compl, Fintype.card_fin, hJ]
  let r := J.orderEmbOfFin hJ
  let c := Jᶜ.orderEmbOfFin hJ'
  have hrc (i j) : r i ≠ c j := by
    intro h
    exact mem_compl.mp (Jᶜ.orderEmbOfFin_mem hJ' j) (h ▸ J.orderEmbOfFin_mem hJ i)
  refine le_trans ?_ ((fixed_strip_le ht hρ hρ' hδ hd C F G r.injective c.injective hrc hatom).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU r r.injective) (pow_nonneg hd _))))
  apply prob_mono hρ hp hn
  rintro _ ⟨_, h⟩
  exact h

/-- Apply the strip lemma to the transpose first, keeping t+1 rows.
Their restriction is charged by keeping t spanning columns and testing
the b remaining columns. The other a−1 rows are tested independently. -/
theorem both_strips_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ≤ t) (hq : q ≤ t) (hm : p+m = t+a) (hl : q+l = t+b)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d)
    (C : Block p q) (F : Block p l) (G : Block m q)
    (hatomR : AtomBound ρ δ d e s l (t+1-p) q)
    (hatomL : AtomBound ρ δ d e s (t+1-p) (t-q) p) :
    prob ρ (pos ρ δ) (neg ρ δ) (event t s C F G) ≤
      (Nat.choose m (a-1) : ℝ) *
        (e + ((Nat.choose l b : ℝ) * (e + d^b)) * d^(a-1)) := by
  have hm' : m - (t+1-p) = a-1 := by omega
  have hl' : l - (t-q) = b := by omega
  have hcm : m.choose (t+1-p) = m.choose (a-1) :=
    (Nat.choose_symm (show t+1-p ≤ m by omega)).symm.trans (congrArg m.choose hm')
  have hcl : l.choose (t-q) = l.choose b :=
    (Nat.choose_symm (show t-q ≤ l by omega)).symm.trans (congrArg l.choose hl')
  have hbound (r : Fin (t+1-p) → Fin m) :
      prob ρ (pos ρ δ) (neg ρ δ) (event t s Cᵀ (Gᵀ.submatrix id r) Fᵀ) ≤
        (Nat.choose l b : ℝ) * (e + d^b) := by
    let D := Gᵀ.submatrix id r
    have hret : ∀ c : Fin (t-q) → Fin l, Function.Injective c →
        prob ρ (pos ρ δ) (neg ρ δ) (event t s C (F.submatrix id c) Dᵀ) ≤ 1 :=
      fun _ _ => prob_le_one hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (pos_neg_sum _ _) _
    have h := strip_le (by omega) (by omega) (by omega) hρ hρ' hδ hd C F Dᵀ hatomL hret
    rw [hcl, hl', one_mul] at h
    rw [← prob_transpose (event t s C F Dᵀ)] at h
    refine le_trans ?_ h
    exact prob_mono hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (fun _ hx => event_transpose hx)
  have h := strip_le (by omega) (by omega) (by omega) hρ hρ' hδ hd Cᵀ Gᵀ Fᵀ hatomR
    (fun r _ => hbound r)
  rw [hcm, hm', ← prob_transpose (event t s Cᵀ Gᵀ Fᵀ)] at h
  refine le_trans ?_ h
  exact prob_mono hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (fun _ hx => event_transpose hx)

end FiniteMath.Boundary.Prescribed
end
