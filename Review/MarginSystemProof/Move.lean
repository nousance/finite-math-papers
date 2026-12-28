module

public import Review.MarginSystemProof.Words

@[expose] public section

/-! # Numbering the rows outside U -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost
open scoped Classical

variable {R : Type} {M r : ℕ} {t : Fin r → ℕ}

/-- The block I in the new numbering. -/
def back (σ : Fin M ≃ R) (I : Finset R) : Finset (Fin M) := I.map σ.symm.toEmbedding

lemma back_card (σ : Fin M ≃ R) (I : Finset R) : #(back σ I) = #I := card_map _

lemma back_sum {A : Type*} [AddCommMonoid A] (σ : Fin M ≃ R) (I : Finset R) (f : R → A) :
    ∑ i ∈ back σ I, f (σ i) = ∑ i ∈ I, f i := by
  unfold back; rw [sum_map]; simp

lemma sep_move (σ : Fin M ≃ R) (I : Finset R) (S : ℝ) (v : R → Grp t) :
    Answer.Separated I S v ↔ Separated (back σ I) S fun i => v (σ i) := by
  refine forall_congr' fun z => forall_congr' fun _ => forall_congr' fun u => ?_
  rw [back_sum σ I fun i => ‖pairing (v i) z + u‖ ^ 2]
  rfl

lemma window_move (σ : Fin M ≃ R) (I : Finset R) (p d : ℝ) :
    (fun x : Fin M → Bool => Answer.Window p d I fun i => x (σ.symm i)) = window p d (back σ I) := by
  funext x
  apply propext
  unfold Answer.Window window
  have := back_sum σ I fun i => if x (σ.symm i) then (1 : ℝ) else 0
  simp only [Equiv.symm_apply_apply] at this
  rw [back_card, this]

lemma phi_move [Fintype R] (σ : Fin M ≃ R) (p : ℝ) (E : (R → Bool) → Prop) (v : R → Grp t)
    (y : R → UnitAddCircle) (ω : Grp t) :
    Answer.Phi p E v y ω =
      transform (law p (fun x => E fun i => x (σ.symm i)) (fun i => v (σ i)) ω) fun i => y (σ i) := by
  unfold Answer.Phi
  rw [sum_columns σ]
  unfold transform law
  refine sum_inst fun x => ?_
  have e1 : ∑ i, (if x (σ.symm i) then v i else 0) = pick (fun i => v (σ i)) x := by
    unfold pick; rw [← σ.sum_comp]; simp
  have e2 : ∏ i, (if x (σ.symm i) then p else 1 - p) = ∏ i, (if x i then p else 1 - p) := by
    rw [← σ.prod_comp]; simp
  have e3 : (AddCircle.toCircle (∑ i, if x (σ.symm i) then y i else 0) : ℂ) =
      ∏ i, (if x i then e (y (σ i)) else 1) := by
    rw [← σ.sum_comp]
    simp only [Equiv.symm_apply_apply]
    change e _ = _
    rw [e_sum]
    apply prod_congr rfl; intro i _
    split_ifs <;> simp [e_zero]
  rw [e1, e2, e3]
  split_ifs
  · rfl
  · simp

lemma good_move [Fintype R] (σ : Fin M ≃ R) (p : ℝ) (E : (R → Bool) → Prop) (v : R → Grp t) :
    Answer.Good p E v ↔
      Good p (fun x => E fun i => x (σ.symm i)) ((M : ℝ) ^ 10)⁻¹ fun i => v (σ i) := by
  have cR : (Fintype.card R : ℝ) ^ (-10 : ℤ) = ((M : ℝ) ^ 10)⁻¹ := by
    rw [← Fintype.card_congr σ, Fintype.card_fin, zpow_neg]; rfl
  have pr : ∀ (y : R → UnitAddCircle) (z : Grp t), ∏ i, K p (y i + pairing (v i) z) =
      ∏ i, K p (y (σ i) + pairing (v (σ i)) z) := fun y z =>
    (σ.prod_comp fun i => K p (y i + pairing (v i) z)).symm
  constructor
  · intro h y ω
    obtain ⟨z, hz⟩ := h (fun i => y (σ.symm i)) ω
    refine ⟨z, ?_⟩
    rw [phi_move σ, cR] at hz
    have p' := pr (fun i => y (σ.symm i)) z
    simp only [Equiv.symm_apply_apply] at hz p'
    exact hz.trans (add_le_add_left p'.le _)
  · intro h y ω
    obtain ⟨z, hz⟩ := h (fun i => y (σ i)) ω
    refine ⟨z, ?_⟩
    rw [phi_move σ, cR]
    exact hz.trans (add_le_add_left (pr y z).ge _)

/-- The number of ones in a block is rarely far from its mean. -/
theorem miss_window {p l d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) (I : Finset (Fin M)) :
    miss p (window p d I) ≤ 2 * Real.exp (l ^ 2 * #I - l * d) := by
  have mgf : ∀ s : ℝ, |s| ≤ 1 → ∑ c : Fin M → Bool, (∏ i, if c i then p else 1 - p) *
      Real.exp (s * (∑ i ∈ I, (if c i then (1 : ℝ) else 0) - p * #I)) ≤ Real.exp (s ^ 2 * #I) := by
    intro s hs
    have q0 := sub_nonneg.2 hp1
    have e : ∑ c : Fin M → Bool, (∏ i, if c i then p else 1 - p) *
        Real.exp (s * (∑ i ∈ I, (if c i then (1 : ℝ) else 0) - p * #I)) =
        ∏ i, (if i ∈ I then p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-(s * p)) else 1) := by
      have := (Finset.prod_univ_sum (fun _ : Fin M => (univ : Finset Bool))
        (fun i b => (if b then p * (if i ∈ I then Real.exp (s * (1 - p)) else 1)
          else (1 - p) * (if i ∈ I then Real.exp (-(s * p)) else 1))))
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at this
      calc _ = _ := ?_
        _ = _ := this.symm
        _ = _ := by
          apply prod_congr rfl; intro i _
          by_cases h : i ∈ I
          · simp [h]
          · simp [h]
      refine sum_inst fun c => ?_
      have e1 : s * (∑ i ∈ I, (if c i then (1 : ℝ) else 0) - p * #I) =
          ∑ i, (if i ∈ I then (if c i then s * (1 - p) else -(s * p)) else 0) := by
        rw [sum_ite_mem, univ_inter, card_eq_sum_ones, Nat.cast_sum, mul_sum, ← sum_sub_distrib, mul_sum]
        apply sum_congr rfl
        intro i _
        split_ifs <;> push_cast <;> ring
      rw [e1, Real.exp_sum, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ I <;> cases c i <;> simp [h]
    rw [e, prod_ite_mem, univ_inter, prod_const]
    calc _ ≤ Real.exp (s ^ 2) ^ #I := pow_le_pow_left₀ (by positivity) (one_bit hp hp1 hs) _
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have m1 := mgf l (by rw [abs_of_nonneg l0]; exact l1)
  have m2 := mgf (-l) (by rw [abs_neg, abs_of_nonneg l0]; exact l1)
  rw [neg_sq] at m2
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ ((add_le_add m1 m2).trans (two_mul _).ge)
  unfold miss
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have b0 := bits_nonneg hp hp1 c
  split_ifs with h
  · rw [zero_mul]; positivity
  · unfold window at h
    push Not at h
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ b0
    generalize (∑ i ∈ I, (if c i then (1 : ℝ) else 0) - p * #I) = x at h ⊢
    rcases lt_abs.1 h with h | h
    · have : Real.exp (l * d) ≤ Real.exp (l * x) := by gcongr
      have := Real.exp_pos (-l * x); linarith
    · have : Real.exp (l * d) ≤ Real.exp (-l * x) := by
        apply Real.exp_le_exp.2; nlinarith
      have := Real.exp_pos (l * x); linarith

end MarginSystem
