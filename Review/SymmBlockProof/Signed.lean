module

public import Review.SymmBlockProof.Affine

@[expose] public section

/-! # The lemma on an affine map with many binary outputs -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset Module Matrix
open scoped Classical

variable {d n : ℕ}

theorem rank_add_le {l k : Type*} [Finite l] [Fintype k] (X Y : Matrix l k ℚ) :
    (X+Y).rank ≤ X.rank + Y.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- At most one nonzero entry in each column, equal to `1` or `-1`. -/
def IsSigned {l k : Type*} (P : Matrix l k ℚ) : Prop :=
  (∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) ∧ ∀ i i' j, P i j ≠ 0 → P i' j ≠ 0 → i = i'

/-- The first reduction: at most one nonzero entry in each column, of any size. -/
theorem first_approx {B : Matrix (Fin d) (Fin n) ℚ} {m : ℕ} {r₁ r₂ : Fin m → Fin d}
    {c : Fin m → Fin n} (h : Twin B m r₁ r₂ c)
    (hmax : ∀ r₁' r₂' c', ¬ Twin B (m+1) r₁' r₂' c') :
    ∃ P₀ : Matrix (Fin d) (Fin n) ℚ, (∀ i i' k, P₀ i k ≠ 0 → P₀ i' k ≠ 0 → i = i') ∧
      (B - P₀).rank ≤ 3*m := by
  let R : Finset (Fin d) := univ.image (Sum.elim r₁ r₂)
  have hR : R.card = 2*m := by
    rw [card_image_of_injective _ h.1, card_univ, Fintype.card_sum, Fintype.card_fin]; ring
  have m1 : ∀ j, r₁ j ∈ R := fun j => mem_image.2 ⟨Sum.inl j, mem_univ _, rfl⟩
  have m2 : ∀ j, r₂ j ∈ R := fun j => mem_image.2 ⟨Sum.inr j, mem_univ _, rfl⟩
  have cross : ∀ k i i', i ∉ R → i' ∉ R → i ≠ i' → residual B r₁ c i k ≠ 0 →
      residual B r₂ c i' k ≠ 0 → False := by
    intro k i i' hi hi' hne h1 h2
    refine hmax (Fin.snoc r₁ i) (Fin.snoc r₂ i') (Fin.snoc c k)
      ⟨?_, enlarge h.2.1 h1, enlarge h.2.2 h2⟩
    have a1 : Function.Injective r₁ := fun a b hab => Sum.inl_injective (h.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) hab)
    have a2 : Function.Injective r₂ := fun a b hab => Sum.inr_injective (h.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) hab)
    refine Function.Injective.sumElim ?_ ?_ ?_
    · intro a b
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · intro _; trivial
      · intro e; exact absurd (e ▸ m1 b) hi
      · intro e; exact absurd (e ▸ m1 a) hi
      · intro e; rw [a1 e]
    · intro a b
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · intro _; trivial
      · intro e; exact absurd (e ▸ m2 b) hi'
      · intro e; exact absurd (e ▸ m2 a) hi'
      · intro e; rw [a2 e]
    · intro a b
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · exact hne
      · intro e; exact hi (e ▸ m2 b)
      · intro e; exact hi' (e ▸ m1 a)
      · intro e; exact absurd (h.1 (a₁ := Sum.inl a) (a₂ := Sum.inr b) e) (by simp)
  have sel : ∀ k, ∃ r : Fin m → Fin d, (r = r₁ ∨ r = r₂) ∧
      ∀ i i', i ∉ R → i' ∉ R → residual B r c i k ≠ 0 → residual B r c i' k ≠ 0 → i = i' := by
    intro k
    by_cases hs : ∀ i i', i ∉ R → i' ∉ R → residual B r₁ c i k ≠ 0 → residual B r₁ c i' k ≠ 0 → i = i'
    · exact ⟨r₁, Or.inl rfl, hs⟩
    · push Not at hs
      obtain ⟨i, i', hi, hi', n1, n2, hne⟩ := hs
      refine ⟨r₂, Or.inr rfl, fun a a' ha ha' na na' => ?_⟩
      exfalso
      by_cases e : i = a
      · exact cross k i' a hi' ha (fun h => hne (e.trans h.symm)) n2 na
      · exact cross k i a hi ha e n1 na
  choose r hr hs using sel
  let P₀ : Matrix (Fin d) (Fin n) ℚ := Matrix.of fun i k => if i ∈ R then 0 else residual B (r k) c i k
  let G : Matrix (Fin m) (Fin n) ℚ := Matrix.of fun a k =>
    ((B.submatrix (r k) c)⁻¹ * B.submatrix (r k) id) a k
  let E : Matrix (Fin d) (Fin n) ℚ := Matrix.of fun i k => if i ∈ R then residual B (r k) c i k else 0
  have e : B - P₀ = B.submatrix id c * G + E := by
    ext i k
    have e1 : (B.submatrix id c * G) i k = B i k - residual B (r k) c i k := by
      rw [residual, Matrix.sub_apply, Matrix.mul_assoc, sub_sub_cancel]; rfl
    rw [Matrix.sub_apply, Matrix.add_apply, e1]
    by_cases hi : i ∈ R <;> simp [P₀, E, hi]
  refine ⟨P₀, ?_, ?_⟩
  · intro i i' k h1 h2
    simp only [P₀, of_apply] at h1 h2
    have hi : i ∉ R := fun hi => h1 (ite_eq_left hi)
    have hi' : i' ∉ R := fun hi => h2 (ite_eq_left hi)
    rw [ite_eq_right hi] at h1
    rw [ite_eq_right hi'] at h2
    exact hs k i i' hi hi' h1 h2
  · rw [e]
    refine (rank_add_le _ _).trans ?_
    have h1 : (B.submatrix id c * G).rank ≤ m :=
      (rank_mul_le_left _ _).trans (by simpa using (B.submatrix id c).rank_le_width)
    have h2 : E.rank ≤ R.card := by
      refine rank_le_card_of_support_subset E R ?_
      intro i hi
      by_contra hn
      refine hi (funext fun k => ?_)
      exact ite_eq_right hn
    omega

theorem vecMul_mem (A : Matrix (Fin d) (Fin n) ℚ) (v : Fin d → ℚ) :
    v ᵥ* A ∈ Submodule.span ℚ (Set.range A.row) := by
  have : v ᵥ* A = ∑ i, v i • A.row i := by
    ext k; simp [vecMul, dotProduct, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The values of the affine map after subtracting the approximation, and the inputs at the
rows with a coefficient other than `0, 1, -1`, are determined by few coordinates. -/
theorem good_le (B : Matrix (Fin d) (Fin n) ℚ) (b : Fin n → ℚ) (P₀ : Matrix (Fin d) (Fin n) ℚ)
    (hP : ∀ i i' k, P₀ i k ≠ 0 → P₀ i' k ≠ 0 → i = i') (L : Finset (Fin d))
    (hL : ∀ i ∈ L, ∃ k, P₀ i k ≠ 0 ∧ P₀ i k ≠ 1 ∧ P₀ i k ≠ -1) :
    (good B b).card ≤ 4^(B-P₀).rank * 2^(d - L.card) := by
  obtain ⟨J, hJ, hinj⟩ := SymmBias.coord_select (Submodule.span ℚ (Set.range (B-P₀).row))
  rw [finrank_span_range_row] at hJ
  let π : Fin n → Option (Fin d) := fun k => if h : ∃ i, P₀ i k ≠ 0 then some h.choose else none
  have hπ : ∀ (x : Fin d → Bool) k, (val x ᵥ* P₀) k =
      match π k with | none => 0 | some i => val x i * P₀ i k := by
    intro x k
    change ∑ i, val x i * P₀ i k = _
    by_cases h : ∃ i, P₀ i k ≠ 0
    · simp only [π, dif_pos h]
      refine sum_eq_single _ (fun i _ hi => ?_) (fun hi => absurd (mem_univ _) hi)
      by_contra h0
      exact hi (hP i _ k (right_ne_zero_of_mul h0) h.choose_spec)
    · simp only [π, dif_neg h]
      push Not at h
      exact sum_eq_zero fun i _ => by rw [h i, mul_zero]
  let bit : (Fin d → Bool) → Fin n → Bool := fun x k => match π k with | none => false | some i => x i
  have hbit : ∀ x y : Fin d → Bool, ∀ k, bit x k = bit y k → (val x ᵥ* P₀) k = (val y ᵥ* P₀) k := by
    intro x y k h
    rw [hπ, hπ]
    simp only [bit] at h
    cases hk : π k with
    | none => rfl
    | some i => rw [hk] at h; simp only at h ⊢; simp only [val, h]
  have card : (univ : Finset ((J → Bool × Bool) × ({i // i ∉ L} → Bool))).card =
      4^J.card * 2^(d - L.card) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have main : (good B b).card ≤ 4^J.card * 2^(d - L.card) := by
    rw [← card]
    refine card_le_card_of_injOn
      (fun x => (fun j => (decide ((val x ᵥ* B + b) j = 1), bit x j), fun i => x i)) (fun _ _ => mem_univ _) ?_
    intro x hx y hy hxy
    simp only [good, mem_coe, mem_filter, mem_univ, true_and] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hz : val x ᵥ* (B-P₀) - val y ᵥ* (B-P₀) = 0 := by
      refine hinj _ (Submodule.sub_mem _ ?_ ?_) ?_
      · exact vecMul_mem _ _
      · exact vecMul_mem _ _
      · intro j hj
        have h3 := congrFun h1 ⟨j, hj⟩
        simp only [Prod.mk.injEq] at h3
        have h4 : (val x ᵥ* B + b) j = (val y ᵥ* B + b) j := by
          have := h3.1
          rcases hx j with a | a <;> rcases hy j with a' | a' <;> rw [a, a'] at this ⊢ <;> simp at this
        have h5 := hbit x y j h3.2
        simp only [Pi.add_apply, add_left_inj] at h4
        rw [Pi.sub_apply, vecMul_sub, vecMul_sub, Pi.sub_apply, Pi.sub_apply, h4, h5, sub_self]
    funext i
    by_cases hi : i ∈ L
    · obtain ⟨k, k0, k1, k2⟩ := hL i hi
      have e : ∀ x : Fin d → Bool, (val x ᵥ* P₀) k = val x i * P₀ i k := by
        intro x
        change ∑ i, val x i * P₀ i k = _
        refine sum_eq_single i (fun i' _ hi' => ?_) (fun hi => absurd (mem_univ _) hi)
        by_contra h0
        exact hi' (hP _ _ k (right_ne_zero_of_mul h0) k0)
      have hzk := congrFun hz k
      rw [Pi.sub_apply, vecMul_sub, vecMul_sub, Pi.sub_apply, Pi.sub_apply, e, e] at hzk
      change _ = (0:ℚ) at hzk
      have hx' := hx k
      have hy' := hy k
      rw [Pi.add_apply] at hx' hy'
      have key : (val x ᵥ* B) k - (val y ᵥ* B) k = 0 ∨ (val x ᵥ* B) k - (val y ᵥ* B) k = 1 ∨
          (val x ᵥ* B) k - (val y ᵥ* B) k = -1 := by
        rcases hx' with a | a <;> rcases hy' with a' | a'
        · left; linarith
        · right; right; linarith
        · right; left; linarith
        · left; linarith
      by_contra hne
      have hv : val x i - val y i = 1 ∨ val x i - val y i = -1 := by
        simp only [val]
        revert hne
        cases x i <;> cases y i <;> simp
      have e3 : (val x ᵥ* B) k - (val y ᵥ* B) k = (val x i - val y i) * P₀ i k := by linarith
      rw [e3] at key
      rcases hv with hv | hv <;> rw [hv] at key <;> rcases key with a | a | a
      · exact k0 (by linarith)
      · exact k1 (by linarith)
      · exact k2 (by linarith)
      · exact k0 (by linarith)
      · exact k2 (by linarith)
      · exact k1 (by linarith)
    · exact congrFun h2 ⟨i, hi⟩
  exact main.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hJ))

/-- Lemma 7.8. -/
theorem affine_map {z : ℝ} (z0 : 0 ≤ z) (B : Matrix (Fin d) (Fin n) ℚ) (b : Fin n → ℚ)
    (hz : (2:ℝ)^((d:ℝ)-z) ≤ (good B b).card) :
    ∃ P : Matrix (Fin d) (Fin n) ℚ, IsSigned P ∧ ((B-P).rank:ℝ) ≤ 46*z := by
  obtain ⟨m, r₁, r₂, c, h, hmax⟩ := exists_max_twin B
  have hm := twin_le h hz
  obtain ⟨P₀, h1, h2⟩ := first_approx h hmax
  let L : Finset (Fin d) := univ.filter fun i => ∃ k, P₀ i k ≠ 0 ∧ P₀ i k ≠ 1 ∧ P₀ i k ≠ -1
  have hL := good_le B b P₀ h1 L fun i hi => (mem_filter.1 hi).2
  have hLd : L.card ≤ d := by simpa using card_le_univ L
  have hl : (L.card:ℝ) ≤ 6*m + z := by
    have e1 : (2:ℝ)^((d:ℝ)-z) ≤ (2:ℝ)^((6*m:ℝ) + (d - L.card)) := by
      refine hz.trans ?_
      calc ((good B b).card:ℝ) ≤ (4:ℝ)^(B-P₀).rank * 2^(d-L.card) := by exact_mod_cast hL
        _ ≤ (4:ℝ)^(3*m) * 2^(d-L.card) := by gcongr; norm_num
        _ = _ := by
          rw [Real.rpow_add (by norm_num), ← Nat.cast_sub hLd, Real.rpow_natCast]
          congr 1
          rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [Real.rpow_le_rpow_left_iff (by norm_num)] at e1
    linarith
  let P : Matrix (Fin d) (Fin n) ℚ := Matrix.of fun i k => if i ∈ L then 0 else P₀ i k
  refine ⟨P, ⟨fun i k => ?_, fun i i' k n1 n2 => ?_⟩, ?_⟩
  · by_cases hi : i ∈ L
    · left; exact ite_eq_left hi
    · have : P i k = P₀ i k := ite_eq_right hi
      rw [this]
      by_contra hcon
      push Not at hcon
      exact hi (mem_filter.2 ⟨mem_univ _, k, hcon⟩)
  · refine h1 i i' k ?_ ?_
    · intro h0; apply n1; simp only [P, of_apply, h0, ite_self]
    · intro h0; apply n2; simp only [P, of_apply, h0, ite_self]
  · have e : B - P = (B - P₀) + (P₀ - P) := by abel
    have r1 : (P₀ - P).rank ≤ L.card := by
      refine rank_le_card_of_support_subset _ L ?_
      intro i hi
      by_contra hn
      refine hi (funext fun k => ?_)
      have : P i k = P₀ i k := ite_eq_right hn
      change (P₀ - P) i k = 0
      rw [Matrix.sub_apply, this, sub_self]
    have r2 : (B-P).rank ≤ 3*m + L.card := by
      rw [e]; exact (rank_add_le _ _).trans (Nat.add_le_add h2 r1)
    have r3 : ((B-P).rank:ℝ) ≤ 3*m + L.card := by exact_mod_cast r2
    linarith

end FiniteMath.SymmBlock
