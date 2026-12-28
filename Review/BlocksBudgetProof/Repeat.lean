module

public import Review.BlocksBudgetProof.Serve
public import Mathlib.Data.Fin.Tuple.Sort

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Random blocks, groups of several sizes: one repeat -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- The chance of blocks and results for groups with the sizes n. -/
def drawnWeight (w : Blk ι b → ℝ) (μ : Measure (ι → ℝ)) {J : Type*} [Fintype J] {n : J → ℕ}
    (d : ∀ j, Blk ι b × (Fin (n j) → ι)) : ℝ := ∏ j, (w (d j).1 * one μ (d j).2)

theorem drawnWeight_nonneg {w : Blk ι b → ℝ} (hw : weights w) {μ : Measure (ι → ℝ)} (hμ : isLaw μ)
    {J : Type*} [Fintype J] {n : J → ℕ} (d : ∀ j, Blk ι b × (Fin (n j) → ι)) : 0 ≤ drawnWeight w μ d :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (hw.1 _).le (one_nonneg hμ _)

theorem drawnWeight_total {w : Blk ι b → ℝ} (hw : weights w) {μ : Measure (ι → ℝ)} (hμ : isLaw μ)
    {J : Type*} [Fintype J] [DecidableEq J] (n : J → ℕ) :
    ∑ d : ∀ j, Blk ι b × (Fin (n j) → ι), ENNReal.ofReal (drawnWeight w μ d) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => drawnWeight_nonneg hw hμ d, ← ENNReal.ofReal_one]
  congr 1
  have := Finset.prod_univ_sum (fun j : J => (univ : Finset (Blk ι b × (Fin (n j) → ι))))
    fun j x => w x.1 * one μ x.2
  rw [Fintype.piFinset_univ] at this
  refine this.symm.trans (Finset.prod_eq_one fun j _ => ?_)
  rw [Fintype.sum_prod_type]
  simp [← Finset.mul_sum, one_total hμ, hw.2]

/-- Any finite index set may be used for the groups. -/
theorem drawn_le {R : Kind ι} {w : Blk ι b → ℝ} {h T : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {n : J → ℕ} (n1 : ∀ j, 1 ≤ n j) (nT : ∑ j, n j ≤ T)
    {U : (∀ j, Blk ι b × (Fin (n j) → ι)) → Measure (ι → ℝ)} (lU : ∀ d, isLaw (U d))
    (rU : ∀ d e, (∀ j, (d j).1 = (e j).1 ∧ R (d j).1.1 (n j) (d j).2 (e j).2) → U d = U e) {r : ℝ≥0∞}
    (H : ∀ μ, isLaw μ → atMost h μ →
      ∑ d, ENNReal.ofReal (drawnWeight w μ d) * wasserstein (U d) μ ≤ r) :
    riskDrawnAny R w h T ≤ r := by
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let P := Equiv.piCongrLeft (fun j => Blk ι b × (Fin (n j) → ι)) e
  have Pe (d) (i) : P d (e i) = d i := Equiv.piCongrLeft_apply_apply _ _ _ _
  refine iInf_le_of_le (Fintype.card J) (iInf_le_of_le (fun i => n (e i)) (iInf_le_of_le
    ⟨fun i => n1 _, by rw [Equiv.sum_comp e n]; exact nT⟩ ?_))
  refine iInf₂_le_of_le (fun d => U (P d)) ⟨fun d => lU _, fun d d' k => rU _ _ fun j => ?_⟩
    (iSup₂_le fun μ ⟨lμ, aμ⟩ => ?_)
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [Pe, Pe]; exact k i
  · refine le_trans (le_of_eq ?_) (H μ lμ aμ)
    rw [← Equiv.sum_comp P]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2
    rw [drawnWeight, ← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => by rw [Pe]; rfl

/-- Blocks and results of the groups of the first repeat, and the rest. -/
def split {J J' : Type*} (n : J → ℕ) (n' : J' → ℕ) :
    (J → Blk ι b) × (∀ j, Fin (n j) → ι) × (∀ j, Blk ι b × (Fin (n' j) → ι)) ≃
      ∀ a : J ⊕ J', Blk ι b × (Fin (Sum.elim n n' a) → ι) where
  toFun x a := match a with
    | .inl j => (x.1 j, x.2.1 j)
    | .inr j => x.2.2 j
  invFun d := (fun j => (d (.inl j)).1, fun j => (d (.inl j)).2, fun j => d (.inr j))
  left_inv _ := rfl
  right_inv d := by funext a; cases a <;> rfl

theorem repeat_step [Nonempty ι] {R : Kind ι} (hR : R = lost ∨ R = pooled) {w : Blk ι b → ℝ}
    (hw : weights w) {K : ℕ}
    (hK : ∀ k : ℕ, ∑ β : Fin (K*k) → Blk ι b with ¬ served K β, ∏ j, w (β j) ≤ 1/4)
    {h t t' : ℕ} {r r' : ℝ} (r0 : 0 ≤ r) (r0' : 0 ≤ r') (H : riskAny R b h t < ENNReal.ofReal r)
    (H' : riskDrawnAny R w h t' < ENNReal.ofReal r') :
    riskDrawnAny R w h (K*t+t') ≤ ENNReal.ofReal (r + r'/4) := by
  obtain ⟨k, H⟩ := iInf_lt_iff.mp H
  obtain ⟨l, H⟩ := iInf_lt_iff.mp H
  obtain ⟨⟨l1, lt⟩, H⟩ := iInf_lt_iff.mp H
  obtain ⟨S, H⟩ := iInf_lt_iff.mp H
  obtain ⟨hS, H⟩ := iInf_lt_iff.mp H
  obtain ⟨k', H'⟩ := iInf_lt_iff.mp H'
  obtain ⟨l', H'⟩ := iInf_lt_iff.mp H'
  obtain ⟨⟨l1', lt'⟩, H'⟩ := iInf_lt_iff.mp H'
  obtain ⟨S', H'⟩ := iInf_lt_iff.mp H'
  obtain ⟨hS', H'⟩ := iInf_lt_iff.mp H'
  have β0 : Nonempty (Blk ι b) := by
    by_contra k
    rw [not_nonempty_iff] at k
    have := hw.2
    simp at this
  have one1 : 1 ≤ (Fintype.card ι).choose b := by
    rw [← Fintype.card_finset_len]; exact Fintype.card_pos
  have lt2 : ∑ i, l i ≤ t := (Nat.le_mul_of_pos_left _ one1).trans lt
  let σ : Equiv.Perm (Fin k) := Tuple.sort (OrderDual.toDual ∘ l)
  have anti {i j : Fin k} (ij : i ≤ j) : l (σ j) ≤ l (σ i) :=
    Tuple.monotone_sort (OrderDual.toDual ∘ l) ij
  let L (j : Fin (K*k)) : ℕ := l (σ (Fin.divNat (finCongr (mul_comm K k) j)))
  have sumL : ∑ j, L j = K * ∑ i, l i := by
    have e1 : ∑ j, L j = ∑ j : Fin (k*K), l (σ (Fin.divNat j)) :=
      Equiv.sum_comp (finCongr (mul_comm K k)) fun j => l (σ (Fin.divNat j))
    have e2 : ∑ j : Fin (k*K), l (σ (Fin.divNat j)) = ∑ x : Fin k × Fin K, l (σ x.1) :=
      Equiv.sum_comp finProdFinEquiv.symm fun x : Fin k × Fin K => l (σ x.1)
    rw [e1, e2, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, Equiv.sum_comp σ l]
  have ex (β : Fin (K*k) → Blk ι b) : ∃ V : (∀ j, Fin (L j) → ι) → Measure (ι → ℝ), (∀ y, isLaw (V y)) ∧
      (∀ y y', (∀ j, R (β j).1 (L j) (y j) (y' j)) → V y = V y') ∧
      (served K β → ∀ μ, isLaw μ → atMost h μ → listError V μ ≤ ENNReal.ofReal r) := by
    by_cases s : served K β
    · obtain ⟨f, fi, hf⟩ := served_places s
      obtain ⟨V, a, c, d⟩ := serve hR hS (n := L) (β := β) (g := fun x => f (x.1, σ.symm x.2))
        (fun x y e => by
          have := fi e
          simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
          exact Prod.ext this.1 this.2)
        (fun B i => (hf B _).1) fun B i => by
          have lt := (hf B (σ.symm i)).2
          have : Fin.divNat (finCongr (mul_comm K k) (f (B, σ.symm i))) ≤ σ.symm i := by
            refine Fin.le_def.mpr (Nat.lt_succ_iff.mp ?_)
            exact Nat.div_lt_of_lt_mul lt
          have := anti this
          rwa [Equiv.apply_symm_apply] at this
      exact ⟨V, a, c, fun _ μ lμ aμ => (d μ lμ).trans ((le_iSup₂_of_le μ ⟨lμ, aμ⟩ le_rfl).trans H.le)⟩
    · exact ⟨fun _ => Measure.dirac (nearest 0), fun _ => dirac_law (nearest_mem _), fun _ _ _ => rfl,
        fun k => absurd k s⟩
  choose V lV rV eV using ex
  let U (d : ∀ a : Fin (K*k) ⊕ Fin k', Blk ι b × (Fin (Sum.elim L l' a) → ι)) : Measure (ι → ℝ) :=
    if served K (fun j => (d (.inl j)).1) then V (fun j => (d (.inl j)).1) (fun j => (d (.inl j)).2)
      else S' fun j => d (.inr j)
  refine drawn_le (n := Sum.elim L l') (U := U) (fun a => ?_) ?_ (fun d => ?_) (fun d e hd => ?_)
    fun μ lμ aμ => ?_
  · cases a
    · exact l1 _
    · exact l1' _
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sumL]
    exact Nat.add_le_add (Nat.mul_le_mul_left K lt2) lt'
  · simp only [U]
    split_ifs
    · exact lV _ _
    · exact hS'.1 _
  · have eβ : (fun j => (d (.inl j)).1) = fun j => (e (.inl j)).1 := funext fun j => (hd _).1
    simp only [U]
    rw [← eβ]
    split_ifs
    · exact rV _ _ _ fun j => (hd (.inl j)).2
    · exact hS'.2 _ _ fun j => hd (.inr j)
  · have h2 : drawnErrorList w S' μ ≤ ENNReal.ofReal r' := (le_iSup₂_of_le μ ⟨lμ, aμ⟩ le_rfl).trans H'.le
    have w0 (β : Fin (K*k) → Blk ι b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
    have o0 (y : ∀ j, Fin (L j) → ι) : 0 ≤ ∏ j, one μ (y j) := Finset.prod_nonneg fun j _ => one_nonneg lμ _
    have wt (β y z) : ENNReal.ofReal (drawnWeight w μ (split L l' (β, y, z))) =
        ENNReal.ofReal (∏ j, w (β j)) * (ENNReal.ofReal (∏ j, one μ (y j)) * ENNReal.ofReal (drawnWeight w μ z)) := by
      rw [← ENNReal.ofReal_mul (o0 y), ← ENNReal.ofReal_mul (w0 β)]
      congr 1
      rw [drawnWeight, Fintype.prod_sum_type, ← mul_assoc, ← Finset.prod_mul_distrib]
      rfl
    have t1 : ∑ y : ∀ j, Fin (L j) → ι, ENNReal.ofReal (∏ j, one μ (y j)) = 1 := list_total lμ L
    have t2 : ∑ z : ∀ j, Blk ι b × (Fin (l' j) → ι), ENNReal.ofReal (drawnWeight w μ z) = 1 :=
      drawnWeight_total hw lμ l'
    have each (β : Fin (K*k) → Blk ι b) : ∑ y : ∀ j, Fin (L j) → ι, ∑ z : ∀ j, Blk ι b × (Fin (l' j) → ι),
        ENNReal.ofReal (drawnWeight w μ (split L l' (β, y, z))) * wasserstein (U (split L l' (β, y, z))) μ ≤
          ENNReal.ofReal (∏ j, w (β j)) * ENNReal.ofReal r +
            (if ¬ served K β then ENNReal.ofReal (∏ j, w (β j)) else 0) * ENNReal.ofReal r' := by
      by_cases s : served K β
      · have eU (y z) : U (split L l' (β, y, z)) = V β y := if_pos s
        simp only [eU, wt]
        rw [if_neg (not_not.mpr s), zero_mul, add_zero]
        calc _ = ENNReal.ofReal (∏ j, w (β j)) * (listError (V β) μ *
              ∑ z : ∀ j, Blk ι b × (Fin (l' j) → ι), ENNReal.ofReal (drawnWeight w μ z)) := by
              rw [listError, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
          _ ≤ _ := by rw [t2, mul_one]; exact mul_le_mul_right (eV β s μ lμ aμ) _
      · have eU (y z) : U (split L l' (β, y, z)) = S' z := if_neg s
        simp only [eU, wt]
        rw [if_pos s]
        refine le_trans ?_ le_add_self
        calc _ = ENNReal.ofReal (∏ j, w (β j)) * ((∑ y : ∀ j, Fin (L j) → ι, ENNReal.ofReal (∏ j, one μ (y j))) *
              drawnErrorList w S' μ) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [drawnErrorList, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by rw [mul_assoc, mul_assoc]; rfl
          _ ≤ _ := by rw [t1, one_mul]; exact mul_le_mul_right h2 _
    rw [← Equiv.sum_comp (split L l'), Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁ := ∀ j, Fin (L j) → ι)]
    refine (Finset.sum_le_sum fun β _ => each β).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter,
      ← ENNReal.ofReal_sum_of_nonneg fun β _ => w0 β, ← ENNReal.ofReal_sum_of_nonneg fun β _ => w0 β,
      weights_total hw, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add r0 (by positivity)]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun β _ => w0 β)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (hK k) r0'
    linarith

end Budget
end ChangingBlocks
