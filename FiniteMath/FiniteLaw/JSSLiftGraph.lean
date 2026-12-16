module

public import FiniteMath.FiniteLaw.JSSPivotDefs
public import FiniteMath.FiniteLaw.JSSReduce
public import FiniteMath.Corank.Lift

@[expose] public section

/-!
# A full integral graph from a rank defect over the p-adics

A largest-norm pivot normalizes one whole null vector into the valuation ring.
The generic pivot step in Lift then works directly over that ring. Only the
last step reduces coefficients, keeping all the pivot entries equal to one.
-/

noncomputable section
namespace JSS
open Matrix Finset

variable {q m n r : ℕ} [Fact q.Prime]

theorem padic_null_direction (X : Matrix (Fin m) (Fin n) ℤ_[q])
    (hr : (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank < n) :
    ∃ (p : Fin n) (v : Fin n → ℤ_[q]), v p = 1 ∧ X *ᵥ v = 0 := by
  let Y := X.map (fun z : ℤ_[q] => (z : ℚ_[q]))
  have hker : LinearMap.ker Y.mulVecLin ≠ ⊥ := by
    intro h
    have he := Y.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, h, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at he
    exact hr.ne he
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  obtain ⟨p, _, hp⟩ := univ.exists_max_image (fun j => ‖x j‖) ⟨i, mem_univ _⟩
  have hpos : 0 < ‖x p‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi) (hp i (mem_univ _))
  have hintegral (j : Fin n) : ‖x j / x p‖ ≤ 1 := by
    rw [norm_div, div_le_one hpos]
    exact hp j (mem_univ _)
  let v : Fin n → ℤ_[q] := fun j => ⟨x j / x p, hintegral j⟩
  refine ⟨p, v, PadicInt.ext (div_self (norm_pos_iff.mp hpos)), ?_⟩
  funext a
  apply PadicInt.ext
  change ((∑ j, X a j * v j : ℤ_[q]) : ℚ_[q]) = ((0 : ℤ_[q]) : ℚ_[q])
  rw [PadicInt.coe_sum, PadicInt.coe_zero]
  simp only [PadicInt.coe_mul]
  change (∑ j, (X a j : ℚ_[q]) * (x j / x p)) = 0
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  change (Y *ᵥ x) a / x p = 0
  rw [hx, Pi.zero_apply, zero_div]

/-- Deleting a column costs at most one direction. At each step the
unselected directions vanish at every pivot already removed. -/
theorem padic_integral_graph (X : Matrix (Fin m) (Fin n) ℤ_[q])
    (hr : (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + r ≤ n) :
    Lift.HasGraph X r := by
  induction r generalizing n with
  | zero =>
    refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, 0, fun _ i => Fin.elim0 i, ?_⟩
    exact fun _ => Matrix.mulVec_zero _
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p, v, hp, hv⟩ := padic_null_direction X (by omega)
      apply Lift.graph_step _ p v hp hv
      apply ih
      apply (Nat.add_le_add_right
        ((X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank_submatrix_le id p.succAbove) r).trans
      omega

/-- Each column is a vector of coefficients for the entire order-q^J graph.
The row equations are expressed with natural scalar multiplication, as in
the weighted-mask calculation. -/
theorem padic_full_lift (X : Matrix (Fin m) (Fin n) ℤ_[q])
    (hr : (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + r ≤ n) (J : ℕ) :
    ∃ (I : Fin r ↪ Fin n) (V : Fin n → G q J r),
      (∀ i, V (I i) = Pi.single i 1) ∧
      (∀ i, ∑ j, (PadicInt.toZModPow J (X i j)).val • V j = 0) := by
  obtain ⟨I, F, hI, hF⟩ := padic_integral_graph X hr
  let e : Fin r → Fin r → ℤ_[q] := fun k => Pi.single k 1
  let V : Fin n → G q J r := fun j k => PadicInt.toZModPow J (F (e k) j)
  refine ⟨I, V, ?_, ?_⟩
  · intro i
    funext k
    by_cases h : i = k
    · subst k
      simp [V, hI, e]
    · simp [V, hI, e, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]
  · intro i
    funext k
    rw [Finset.sum_apply]
    simp only [nsmul_val_G, Pi.zero_apply]
    have h := congrArg (PadicInt.toZModPow J) (congrFun (hF (e k)) i)
    change PadicInt.toZModPow J (∑ j, X i j * F (e k) j) = PadicInt.toZModPow J 0 at h
    rw [map_sum, map_zero] at h
    simp only [map_mul] at h
    exact h

end JSS
