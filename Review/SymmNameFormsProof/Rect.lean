module

public import Review.SymmNameFormsProof.Rounding
public import Review.SymmNameFormsProof.Factor

@[expose] public section

/-! # Large constant rectangles in matrices with a fixed finite set of values -/

noncomputable section
namespace FiniteMath.SymmForms
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- `F` is a sum of `n` products of a function of the row and a function of the column. -/
def Fac (n : ℕ) (F : I → J → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : I → κ → ℝ) (b : κ → J → ℝ), Fintype.card κ ≤ n ∧
    ∀ i j, F i j = ∑ k, a i k * b k j

theorem Fac.one (c : ℝ) : Fac (I := I) (J := J) 1 fun _ _ => c :=
  ⟨Unit, inferInstance, fun _ _ => c, fun _ _ => 1, by simp, by simp⟩

theorem Fac.sub_const {n : ℕ} {F : I → J → ℝ} (h : Fac n F) (c : ℝ) : Fac (n+1) fun i j => F i j - c := by
  obtain ⟨κ, _, a, b, hc, hF⟩ := h
  refine ⟨Option κ, inferInstance, fun i k => k.elim (-c) (a i), fun k j => k.elim 1 (fun k => b k j),
    by simpa using hc, fun i j => ?_⟩
  dsimp only
  rw [Fintype.sum_option, hF]; simp; ring

theorem Fac.mul {n m : ℕ} {F G : I → J → ℝ} (h : Fac n F) (h' : Fac m G) :
    Fac (n*m) fun i j => F i j * G i j := by
  obtain ⟨κ, _, a, b, hc, hF⟩ := h
  obtain ⟨κ', _, a', b', hc', hG⟩ := h'
  refine ⟨κ × κ', inferInstance, fun i k => a i k.1 * a' i k.2, fun k j => b k.1 j * b' k.2 j,
    by rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hc', fun i j => ?_⟩
  dsimp only
  rw [hF, hG, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring

theorem Fac.poly {n : ℕ} {F : I → J → ℝ} (h : Fac n F) (T : Finset ℝ) :
    Fac ((n+1)^T.card) fun i j => ∏ c ∈ T, (F i j - c) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Fac.one (I := I) (J := J) 1
  | insert c T hc ih =>
    simp_rw [prod_insert hc]
    rw [card_insert_of_notMem hc, pow_succ, mul_comm]
    exact (h.sub_const c).mul ih

theorem fac_of_rank (M : Matrix I J ℝ) : Fac M.rank M := by
  classical
  obtain ⟨U, V, h, -⟩ := rank_factor M
  refine ⟨Fin M.rank, inferInstance, U, V, by simp, fun i j => ?_⟩
  conv_lhs => rw [h]
  rfl

/-- At most `n` rows determine the zero pattern: a column that vanishes in all of them vanishes. -/
theorem few_rows {n : ℕ} {Q : I → J → ℝ} (h : Fac n Q) (A : Finset I) :
    ∃ A₀ ⊆ A, A₀.card ≤ n ∧ ∀ j, (∀ i ∈ A₀, Q i j = 0) → ∀ i ∈ A, Q i j = 0 := by
  classical
  obtain ⟨κ, _, a, b, hc, hQ⟩ := h
  obtain ⟨s, hs, hspan, hind⟩ := exists_linearIndependent ℝ (a '' (A : Set I))
  have hsf : s.Finite := (A.finite_toSet.image a).subset hs
  have := hsf.fintype
  have hcard : Fintype.card s ≤ n := by
    have := hind.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card] at this
    exact this.trans hc
  have hch : ∀ u : s, ∃ i ∈ A, a i = u := fun u => by simpa using hs u.2
  choose f hfA hf using hch
  refine ⟨univ.image f, ?_, card_image_le.trans (by simpa using hcard), fun j hj i hi => ?_⟩
  · intro i hi; obtain ⟨u, -, rfl⟩ := mem_image.1 hi; exact hfA u
  · have key : ∀ w ∈ Submodule.span ℝ s, ∑ k, w k * b k j = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        have := hj (f ⟨w, hw⟩) (mem_image_of_mem _ (mem_univ _))
        rwa [hQ, hf] at this
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, sum_add_distrib, hx, hy, add_zero]
      | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hx, mul_zero]
    rw [hQ]
    refine key _ ?_
    rw [hspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- From a rectangle with few bad entries to one with none. -/
theorem clean {D : ℕ} (hD : 0 < D) {Q : I → J → ℝ} (h : Fac D Q) (A : Finset I) (B : Finset J)
    (hbad : 4 * D * ((A ×ˢ B).filter fun p => Q p.1 p.2 ≠ 0).card ≤ A.card * B.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A.card ≤ 2 * A'.card ∧ B.card ≤ 2 * B'.card ∧ ∀ i ∈ A', ∀ j ∈ B', Q i j = 0 := by
  classical
  let bad : I → Finset J := fun i => B.filter fun j => Q i j ≠ 0
  let A' := A.filter fun i => 2 * D * (bad i).card ≤ B.card
  have hsum : ((A ×ˢ B).filter fun p => Q p.1 p.2 ≠ 0).card = ∑ i ∈ A, (bad i).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun i _ => (card_filter _ _).symm
  rw [hsum] at hbad
  rcases Nat.eq_zero_or_pos B.card with hB0 | hB0
  · exact ⟨A, subset_rfl, B, subset_rfl, by omega, by omega, by
      rw [card_eq_zero.1 hB0]; simp⟩
  have hA' : A.card ≤ 2 * A'.card := by
    have h1 : (A \ A').card * B.card ≤ 2 * D * ∑ i ∈ A, (bad i).card := by
      rw [mul_sum]
      calc (A \ A').card * B.card = ∑ _i ∈ A \ A', B.card := by simp
        _ ≤ ∑ i ∈ A \ A', 2 * D * (bad i).card := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
          have : ¬ 2 * D * (bad i).card ≤ B.card := fun h => h2 (mem_filter.2 ⟨h1, h⟩)
          omega
        _ ≤ _ := sum_le_sum_of_subset sdiff_subset
    have h2 : 2 * ((A \ A').card * B.card) ≤ A.card * B.card := by
      refine le_trans ?_ hbad
      calc _ ≤ 2 * (2 * D * ∑ i ∈ A, (bad i).card) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have h3 : 2 * (A \ A').card ≤ A.card := by
      rw [← mul_assoc] at h2; exact Nat.le_of_mul_le_mul_right h2 hB0
    have h4 := card_sdiff_add_card_eq_card (filter_subset (fun i => 2 * D * (bad i).card ≤ B.card) A)
    change (A \ A').card + A'.card = A.card at h4
    omega
  obtain ⟨A₀, hA₀, hc, hdet⟩ := few_rows h A'
  let B' := B.filter fun j => ∀ i ∈ A₀, Q i j = 0
  refine ⟨A', filter_subset _ _, B', filter_subset _ _, hA', ?_, fun i hi j hj => hdet j (mem_filter.1 hj).2 i hi⟩
  have h1 : B \ B' ⊆ A₀.biUnion bad := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    have : ¬ ∀ i ∈ A₀, Q i j = 0 := fun h => h2 (mem_filter.2 ⟨h1, h⟩)
    push Not at this
    obtain ⟨i, hi, hne⟩ := this
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨h1, hne⟩⟩
  have h2 : 2 * D * (B \ B').card ≤ D * B.card := by
    calc 2 * D * (B \ B').card ≤ 2 * D * ∑ i ∈ A₀, (bad i).card :=
          Nat.mul_le_mul_left _ ((card_le_card h1).trans card_biUnion_le)
      _ = ∑ i ∈ A₀, 2 * D * (bad i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ A₀, B.card := sum_le_sum fun i hi => (mem_filter.1 (hA₀ hi)).2
      _ = A₀.card * B.card := by simp
      _ ≤ D * B.card := Nat.mul_le_mul_right _ hc
  have h3 : 2 * (B \ B').card ≤ B.card := by
    have h5 : D * (2 * (B \ B').card) ≤ D * B.card := by
      calc D * (2 * (B \ B').card) = 2 * D * (B \ B').card := by ring
        _ ≤ _ := h2
    exact Nat.le_of_mul_le_mul_left h5 hD
  have h4 := card_sdiff_add_card_eq_card (filter_subset (fun j => ∀ i ∈ A₀, Q i j = 0) B)
  change (B \ B').card + B'.card = B.card at h4
  omega

/-- One split. `M` is at least `c` on the marked entries (`Q = 0`), at most `-c` on the others. -/
theorem split [Nonempty I] [Nonempty J] (M : Matrix I J ℝ) (hM : ∀ i j, |M i j| ≤ 1) (hr : 0 < M.rank)
    {c : ℝ} (hc0 : 0 < c) (Q : I → J → ℝ) {D : ℕ} (hD : 0 < D) (hQ : Fac D Q)
    (h1 : ∀ i j, Q i j = 0 → c ≤ M i j) (h2 : ∀ i j, Q i j ≠ 0 → M i j ≤ -c)
    (hhalf : Fintype.card I * Fintype.card J ≤ 2 * ((univ ×ˢ univ).filter fun p : I × J => Q p.1 p.2 = 0).card)
    (m : ℕ) (hm : Real.log (16*D) ≤ m * (Real.exp (-1) * (c / Real.sqrt M.rank))) :
    ∃ (A : Finset I) (B : Finset J), (Fintype.card I : ℝ) ≤ 8 * 4^m * A.card ∧
      (Fintype.card J : ℝ) ≤ 8 * 4^m * B.card ∧ ∀ i ∈ A, ∀ j ∈ B, Q i j = 0 := by
  classical
  have hs : 0 < Real.sqrt M.rank := Real.sqrt_pos.2 (by exact_mod_cast hr)
  obtain ⟨x, y, hx, hy, hxy⟩ := john M hM hr
  set κ := Real.exp (-1) * (c / Real.sqrt M.rank) with hκ
  have hκ0 : 0 < κ := by positivity
  let pp := (1+κ)/4
  let W : I → J → ℝ := fun i j => if Q i j = 0 then 1 else -(4*D:ℝ)
  obtain ⟨A, B, hAB⟩ := rectangle x y hx hy m W
  have ip : ∀ i j, x i ⬝ᵥ y j = M i j / Real.sqrt M.rank := fun i j => by
    rw [hxy i j, mul_div_cancel_left₀ _ hs.ne']
  have hge : ∀ i j, Q i j = 0 → pp ≤ pr (x i ⬝ᵥ y j) := by
    intro i j h
    have a1 : c / Real.sqrt M.rank ≤ x i ⬝ᵥ y j := by
      rw [ip]; exact div_le_div_of_nonneg_right (h1 i j h) hs.le
    have a2 : c / Real.sqrt M.rank ≤ Real.sinh (x i ⬝ᵥ y j) :=
      a1.trans (Real.self_le_sinh_iff.2 ((by positivity : 0 ≤ c / Real.sqrt M.rank).trans a1))
    have a3 := mul_le_mul_of_nonneg_left a2 (Real.exp_pos (-1)).le
    simp only [pp, pr]; linarith
  have hle : ∀ i j, Q i j ≠ 0 → pr (x i ⬝ᵥ y j) ≤ (1-κ)/4 := by
    intro i j h
    have a1 : x i ⬝ᵥ y j ≤ -(c / Real.sqrt M.rank) := by
      rw [ip, ← neg_div]; exact div_le_div_of_nonneg_right (h2 i j h) hs.le
    have a2 : Real.sinh (x i ⬝ᵥ y j) ≤ -(c / Real.sqrt M.rank) :=
      (Real.sinh_le_self_iff.2 (a1.trans (neg_nonpos.2 (by positivity)))).trans a1
    have a3 := mul_le_mul_of_nonneg_left a2 (Real.exp_pos (-1)).le
    simp only [pr]; linarith
  have hprpos : ∀ i j, 0 ≤ pr (x i ⬝ᵥ y j) := by
    intro i j
    rw [← wt_mean]
    exact MeasureTheory.integral_nonneg fun g => mul_nonneg (wt_mem (hx i) g).1 (wt_mem (hy j) g).1
  have hpp : 1/4 ≤ pp := by simp only [pp]; linarith
  have hratio : 16 * D * (max ((1-κ)/4) 0)^m ≤ pp^m := by
    have b1 : max ((1-κ)/4) 0 ≤ Real.exp (-κ) * pp := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-κ)
      simp only [pp]
      nlinarith [mul_nonneg hκ0.le hκ0.le, Real.exp_pos (-κ)]
    calc 16 * D * (max ((1-κ)/4) 0)^m ≤ 16 * D * (Real.exp (-κ) * pp)^m := by gcongr
      _ = (16 * D * Real.exp (-κ)^m) * pp^m := by rw [mul_pow]; ring
      _ ≤ 1 * pp^m := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.exp_nat_mul]
        have hD' : (0:ℝ) < 16 * D := by positivity
        calc 16 * (D:ℝ) * Real.exp (m * -κ) = Real.exp (Real.log (16*D)) * Real.exp (m * -κ) := by
              rw [Real.exp_log hD']
          _ = Real.exp (Real.log (16*D) + m * -κ) := (Real.exp_add _ _).symm
          _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      _ = _ := one_mul _
  let g := ((univ ×ˢ univ).filter fun p : I × J => Q p.1 p.2 = 0).card
  let N : ℝ := (Fintype.card I : ℝ) * Fintype.card J
  have hN : 0 < N := by
    have a := Fintype.card_pos (α := I); have b := Fintype.card_pos (α := J)
    simp only [N]; positivity
  have hbn : (((univ ×ˢ univ).filter fun p : I × J => Q p.1 p.2 ≠ 0).card : ℝ) = N - g := by
    have := card_filter_add_card_filter_not (s := (univ ×ˢ univ : Finset (I × J))) (fun p => Q p.1 p.2 = 0)
    rw [card_product, card_univ, card_univ] at this
    have : ((g + ((univ ×ˢ univ).filter fun p : I × J => ¬ Q p.1 p.2 = 0).card : ℕ) : ℝ) =
      ((Fintype.card I * Fintype.card J : ℕ) : ℝ) := by rw [← this]
    push_cast at this
    simp only [N, Ne]; linarith
  have hlow : N * pp^m / 4 ≤ ∑ i, ∑ j, W i j * pr (x i ⬝ᵥ y j)^m := by
    have c1 : ∀ i j, (if Q i j = 0 then pp^m else 0) - (if Q i j ≠ 0 then pp^m/4 else 0) ≤ W i j * pr (x i ⬝ᵥ y j)^m := by
      intro i j
      by_cases h : Q i j = 0
      · simp only [W, h, ite_true, ne_eq, not_true, ite_false, sub_zero, one_mul]
        exact pow_le_pow_left₀ (by positivity) (hge i j h) m
      · simp only [W, h, ite_false, ne_eq, not_false_eq_true, ite_true, zero_sub]
        have : pr (x i ⬝ᵥ y j)^m ≤ (max ((1-κ)/4) 0)^m :=
          pow_le_pow_left₀ (hprpos i j) ((hle i j h).trans (le_max_left _ _)) m
        have d2 : 4*(D:ℝ) * pr (x i ⬝ᵥ y j)^m ≤ 4 * D * (max ((1-κ)/4) 0)^m := by gcongr
        linarith
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => c1 i j)
    simp only [sum_sub_distrib]
    have e1 : ∑ i, ∑ j, (if Q i j = 0 then pp^m else 0) = g * pp^m := by
      rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
    have e2 : ∑ i, ∑ j, (if Q i j ≠ 0 then pp^m/4 else 0) = (N - g) * (pp^m/4) := by
      rw [← hbn, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
    rw [e1, e2]
    have hg : N ≤ 2 * g := by simp only [N, g]; exact_mod_cast hhalf
    have : 0 < pp^m := by positivity
    nlinarith
  let g' := ((A ×ˢ B).filter fun p => Q p.1 p.2 = 0).card
  let b' := ((A ×ˢ B).filter fun p => Q p.1 p.2 ≠ 0).card
  have hWsum : ∑ i ∈ A, ∑ j ∈ B, W i j = g' - 4 * D * b' := by
    rw [← sum_product']
    simp only [W]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    simp only [g', b', Ne]; ring
  have hmain : N * pp^m / 4 ≤ g' - 4 * D * b' := by rw [← hWsum]; exact hlow.trans hAB
  have hgAB : g' ≤ A.card * B.card := (card_filter_le _ _).trans (by rw [card_product])
  have hgAB' : (g':ℝ) ≤ A.card * B.card := by exact_mod_cast hgAB
  have hb0 : (0:ℝ) ≤ 4 * D * b' := by positivity
  have hNpos : 0 < N * pp^m / 4 := by positivity
  have hbad : 4 * D * b' ≤ A.card * B.card := by
    have : (4:ℝ) * D * b' ≤ A.card * B.card := by linarith
    exact_mod_cast this
  obtain ⟨A', hA', B', hB', hA2, hB2, hz⟩ := clean hD hQ A B hbad
  have hlarge : N ≤ 4 * 4^m * (A.card * B.card) := by
    have f1 : (1/4:ℝ)^m ≤ pp^m := pow_le_pow_left₀ (by norm_num) hpp m
    have f2 : N * (1/4)^m / 4 ≤ A.card * B.card := by
      have : N * (1/4)^m ≤ N * pp^m := mul_le_mul_of_nonneg_left f1 hN.le
      linarith
    have f3 : (4:ℝ)^m * (1/4)^m = 1 := by rw [← mul_pow]; norm_num
    calc N = 4 * 4^m * (N * (1/4)^m / 4) := by linear_combination (-N) * f3
      _ ≤ _ := by gcongr
  have hI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hJ : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hAI : (A.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ A
  have hBJ : (B.card:ℝ) ≤ Fintype.card J := by exact_mod_cast card_le_univ B
  have hA2' : (A.card:ℝ) ≤ 2 * A'.card := by exact_mod_cast hA2
  have hB2' : (B.card:ℝ) ≤ 2 * B'.card := by exact_mod_cast hB2
  have p4 : (0:ℝ) < 4 * 4^m := by positivity
  refine ⟨A', B', ?_, ?_, hz⟩
  · have : (Fintype.card I : ℝ) * Fintype.card J ≤ (4 * 4^m * A.card) * Fintype.card J := by
      refine hlarge.trans ?_
      rw [← mul_assoc]; gcongr
    have := le_of_mul_le_mul_right this hJ
    nlinarith
  · have : (Fintype.card J : ℝ) * Fintype.card I ≤ (4 * 4^m * B.card) * Fintype.card I := by
      rw [mul_comm (Fintype.card J : ℝ)]
      refine hlarge.trans ?_
      calc 4 * 4^m * ((A.card:ℝ) * B.card) = (4 * 4^m * B.card) * A.card := by ring
        _ ≤ _ := by gcongr
    have := le_of_mul_le_mul_right this hI
    nlinarith

end FiniteMath.SymmForms
