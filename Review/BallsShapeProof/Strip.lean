module

public import Review.BallsEntropyProof.Answer

@[expose] public section

/-! Pattern tests and the number of tables with changes in fixed spaces. -/

noncomputable section
namespace BallsShape
open Finset Module
open scoped Classical
open BallsFill BallsEnt

variable {n : ℕ}

/-- Words on at most k rows have nearly their independent frequencies. -/
def Pat (k : ℕ) (γ p : ℝ) (X : Table n) : Prop :=
  ∀ A : Finset (Fin n), #A ≤ k → ∀ z : Fin n → Bool,
    |(#{j | ∀ i ∈ A, X i j = z i} : ℝ) - n * ∏ i ∈ A, bit p (z i)| ≤ γ * n

def cw (X : Table n) (j : Fin n) : Fin n → Bool := fun i => X i j

lemma num_eq (U : Submodule ℝ (Fin n → ℝ)) (x : Fin n → Bool) : num U x = #{y : Fin n → Bool | dif y x ∈ U} := by
  unfold num; congr 1; ext y; simp

lemma meanLog_eq (U : Submodule ℝ (Fin n → ℝ)) (p : ℝ) : meanLog U p = ∑ x : Fin n → Bool, wt p x * Real.log (num U x) := by
  unfold meanLog; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma dif_off {U : Submodule ℝ (Fin n → ℝ)} {A : Finset (Fin n)} (hs : ∀ u ∈ U, ∀ i, i ∉ A → u i = 0) {x y : Fin n → Bool}
    (h : dif y x ∈ U) {i : Fin n} (hi : i ∉ A) : y i = x i := dif_eq_zero.1 (hs _ h i hi)

lemma num_ext {U : Submodule ℝ (Fin n → ℝ)} {A : Finset (Fin n)} (hs : ∀ u ∈ U, ∀ i, i ∉ A → u i = 0) {x x' : Fin n → Bool}
    (h : ∀ i ∈ A, x i = x' i) : num U x = num U x' := by
  have key : ∀ (x x' : Fin n → Bool), (∀ i ∈ A, x i = x' i) → ∀ y, dif y x ∈ U → dif (fun i => if i ∈ A then y i else x' i) x' = dif y x := by
    intro x x' h y hy
    funext i
    by_cases hi : i ∈ A
    · simp only [dif, hi, ite_true, h i hi]
    · rw [hs _ hy i hi, dif_eq_zero]; simp [hi]
  rw [num_eq, num_eq]
  refine Finset.card_nbij' (fun y i => if i ∈ A then y i else x' i) (fun y i => if i ∈ A then y i else x i) ?_ ?_ ?_ ?_
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [key x x' h y hy]; exact hy⟩)
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [key x' x (fun i hi => (h i hi).symm) y hy]; exact hy⟩)
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    funext i
    by_cases hi : i ∈ A
    · simp [hi]
    · simp [hi, dif_off hs hy hi]
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    funext i
    by_cases hi : i ∈ A
    · simp [hi]
    · simp [hi, dif_off hs hy hi]

lemma num_le_two {U : Submodule ℝ (Fin n → ℝ)} {A : Finset (Fin n)} (hs : ∀ u ∈ U, ∀ i, i ∉ A → u i = 0) (x : Fin n → Bool) :
    num U x ≤ 2 ^ #A := by
  have : 2 ^ #A = #(univ : Finset (↥A → Bool)) := by simp
  rw [this]
  refine Finset.card_le_card_of_injOn (res A) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro y hy z hz h
  have hy := (mem_filter.1 (mem_coe.1 hy)).2
  have hz := (mem_filter.1 (mem_coe.1 hz)).2
  funext i
  by_cases hi : i ∈ A
  · exact congrFun h ⟨i, hi⟩
  · rw [dif_off hs hy hi, dif_off hs hz hi]

lemma product_bound {k : ℕ} {γ p : ℝ} (hγ : 0 ≤ γ) {X : Table n} (hX : Pat k γ p X) {U : Submodule ℝ (Fin n → ℝ)} {A : Finset (Fin n)}
    (hA : #A ≤ k) (hs : ∀ u ∈ U, ∀ i, i ∉ A → u i = 0) :
    ∏ j, (num U (cw X j) : ℝ) ≤ Real.exp (n * (meanLog U p + 2 ^ k * γ * (k * Real.log 2))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ext : (↥A → Bool) → Fin n → Bool := fun z i => if h : i ∈ A then z ⟨i, h⟩ else false
  let F : (↥A → Bool) → ℝ := fun z => Real.log (num U (ext z))
  have hF : ∀ x : Fin n → Bool, Real.log (num U x) = F (res A x) := by
    intro x
    change _ = Real.log _
    rw [num_ext hs (x := x) (x' := ext (res A x)) (fun i hi => by simp [ext, hi, res])]
  have hF0 : ∀ z, 0 ≤ F z := fun z => Real.log_nonneg (by
    have := num_pos U (ext z)
    have : 0 < num U (ext z) := by exact_mod_cast this
    exact_mod_cast this)
  have hF1 : ∀ z, F z ≤ k * Real.log 2 := by
    intro z
    have h1 : (num U (ext z) : ℝ) ≤ 2 ^ #A := by exact_mod_cast num_le_two hs (ext z)
    calc F z ≤ Real.log ((2 : ℝ) ^ #A) := Real.log_le_log (num_pos _ _) h1
      _ = #A * Real.log 2 := Real.log_pow _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hl2.le
  have e1 : ∏ j, (num U (cw X j) : ℝ) = Real.exp (∑ j, F (res A (cw X j))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hF, Real.exp_log (num_pos _ _)]
  rw [e1, Real.exp_le_exp]
  have e2 : ∑ j, F (res A (cw X j)) = ∑ z : ↥A → Bool, (#{j | res A (cw X j) = z} : ℝ) * F z := by
    rw [← Finset.sum_fiberwise univ (fun j => res A (cw X j)) (fun j => F (res A (cw X j)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F z) (fun j hj => by rw [(mem_filter.1 hj).2]), sum_const, nsmul_eq_mul]
  have e3 : ∀ z : ↥A → Bool, (#{j | res A (cw X j) = z} : ℝ) ≤ n * wt p z + γ * n := by
    intro z
    have h1 := (abs_le.1 (hX A hA (ext z))).2
    have h2 : (univ.filter fun j => ∀ i ∈ A, X i j = ext z i) = univ.filter fun j => res A (cw X j) = z := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; funext a; have := h a.1 a.2; simpa [ext, res, cw] using this
      · rintro h i hi; have := congrFun h ⟨i, hi⟩; simpa [ext, hi, res, cw] using this
    have h3 : ∏ i ∈ A, bit p (ext z i) = wt p z := by
      unfold wt
      rw [← Finset.prod_coe_sort A (fun i => bit p (ext z i))]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [ext]
    rw [h2, h3] at h1; linarith
  have e4 : ∑ z : ↥A → Bool, wt p z * F z = meanLog U p := by
    have h1 := marginal p A F
    rw [meanLog_eq]
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · exact Finset.sum_congr (by ext; simp) fun x _ => by rw [hF x]; rfl
  rw [e2]
  calc ∑ z : ↥A → Bool, (#{j | res A (cw X j) = z} : ℝ) * F z ≤ ∑ z : ↥A → Bool, (n * (wt p z * F z) + γ * n * (k * Real.log 2)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 := mul_le_mul_of_nonneg_right (e3 z) (hF0 z)
        have h2 := mul_le_mul_of_nonneg_left (hF1 z) (show 0 ≤ γ * n by positivity)
        linarith
    _ = n * meanLog U p + 2 ^ #A * (γ * n * (k * Real.log 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, e4]; simp
    _ ≤ _ := by
        have h1 : (2 : ℝ) ^ #A ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hA
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ γ * n * (k * Real.log 2) by positivity)
        linarith

/-- Tables whose columns outside J change in U, whose rows outside I change in V, with a prescribed corner. -/
def strip (X : Table n) (I J : Finset (Fin n)) (U V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → Fin n → ℝ) : Finset (Table n) :=
  univ.filter fun Y => (∀ j, j ∉ J → dif (cw Y j) (cw X j) ∈ U) ∧ (∀ i, i ∉ I → dif (Y i) (X i) ∈ V) ∧
    ∀ i ∈ I, ∀ j ∈ J, difference Y X i j = w i j

lemma strip_card (X : Table n) (I J : Finset (Fin n)) (U V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → Fin n → ℝ) :
    #(strip X I J U V w) ≤ (∏ j, num U (cw X j)) * ∏ i, num V (X i) := by
  have : (∏ j, num U (cw X j)) * ∏ i, num V (X i) =
      #((Fintype.piFinset fun j => univ.filter fun y => dif y (cw X j) ∈ U) ×ˢ (Fintype.piFinset fun i => univ.filter fun y => dif y (X i) ∈ V)) := by
    rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]; simp only [num_eq]
  rw [this]
  refine Finset.card_le_card_of_injOn (fun Y => (fun j => if j ∈ J then cw X j else cw Y j, fun i => if i ∈ I then X i else Y i)) ?_ ?_
  · intro Y hY
    obtain ⟨h1, h2, _⟩ := (mem_filter.1 (mem_coe.1 hY)).2
    refine mem_coe.2 (mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, ?_⟩, Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
    · simp only
      split_ifs with hj
      · rw [dif_self]; exact U.zero_mem
      · exact h1 j hj
    · simp only
      split_ifs with hi
      · rw [dif_self]; exact V.zero_mem
      · exact h2 i hi
  · intro Y hY Z hZ h
    obtain ⟨_, _, h3⟩ := (mem_filter.1 (mem_coe.1 hY)).2
    obtain ⟨_, _, h4⟩ := (mem_filter.1 (mem_coe.1 hZ)).2
    rw [Prod.mk.injEq] at h
    funext i j
    by_cases hj : j ∈ J
    · by_cases hi : i ∈ I
      · have h5 := (h3 i hi j hj).trans (h4 i hi j hj).symm
        unfold difference at h5
        simp only [Matrix.of_apply, sub_left_inj] at h5
        revert h5; cases Y i j <;> cases Z i j <;> simp
      · have := congrFun h.2 i
        simp only [hi, ite_false] at this
        exact congrFun this j
    · have := congrFun h.1 j
      simp only [hj, ite_false] at this
      exact congrFun this i

end BallsShape
