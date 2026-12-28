module

public import Review.SymmWeightProof.Upper
public import Review.SymmRateProof.LowerFinal

@[expose] public section

/-! # From weights to the probability of low rank -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmWeight FiniteMath.SymmBias
open scoped Classical

variable {n : ℕ}

/-- The symmetric table read from the outcomes. -/
def tableOf (hol : Bool) (ω : Fin n → Fin n → Bool) : Board n := fun i j =>
  if i ≤ j then (if hol = true ∧ i = j then false else ω i j) else ω j i

theorem tableOf_symm (hol : Bool) (ω : Fin n → Fin n → Bool) (i j : Fin n) :
    tableOf hol ω i j = tableOf hol ω j i := by
  unfold tableOf
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, h.not_ge, h.ne]
  · rfl
  · simp [h.le, h.not_ge, h.ne]

theorem tableOf_real (hol : Bool) (ω : Fin n → Fin n → Bool) :
    mat (ent hol) n ω = Matrix.of fun i j => if tableOf hol ω i j then (1:ℝ) else 0 := by
  ext i j
  simp only [mat, of_apply, ent, tableOf]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, h.ne, Fin.val_ne_of_ne h.ne]
  · cases hol <;> simp
  · simp [h.not_ge, Fin.val_ne_of_ne h.ne]

/-- The rational rank is at most the real rank. -/
theorem rank_real (X : Board n) (hX : ∀ i j, X i j = X j i) :
    (rational X).rank ≤ (Matrix.of fun i j => if X i j then (1:ℝ) else 0).rank := by
  obtain ⟨I, c, hu, -⟩ := exists_pivot X hX rfl
  set f := I.orderEmbOfFin c
  have h1 : ((rational X).submatrix f f).det ≠ 0 := isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 hu)
  have e : (Matrix.of fun i j => if X i j then (1:ℝ) else 0).submatrix f f =
      ((rational X).submatrix f f).map (Rat.castHom ℝ) := by
    ext i j
    change (if X (f i) (f j) then (1:ℝ) else 0) = (Rat.castHom ℝ) (if X (f i) (f j) then (1:ℚ) else 0)
    split
    · exact (map_one _).symm
    · exact (map_zero _).symm
  have h2 : ((Matrix.of fun i j => if X i j then (1:ℝ) else 0).submatrix f f).det ≠ 0 := by
    have := (RingHom.map_det (Rat.castHom ℝ) ((rational X).submatrix f f)).symm
    rw [e]
    change ((Rat.castHom ℝ).mapMatrix _).det ≠ 0
    rw [this]
    simpa using h1
  have := rank_sub_le (Matrix.of fun i j => if X i j then (1:ℝ) else 0) f
  rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h2)), Fintype.card_fin] at this

/-- The weights of the biased model: probabilities divided by the larger one, off the diagonal. -/
def biasW (p : ℝ) (z : Sym2 (Fin n)) (b : Bool) : ℝ :=
  if z.IsDiag then 1 else bern p 0 0 b / max p (1-p)

theorem biasW_sym {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : IsSym (1/max p (1-p)) (biasW (n := n) p) := by
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  refine ⟨fun z b => ?_, fun z b => ?_, fun z hz => ?_⟩ <;> unfold biasW
  · split
    · norm_num
    · exact div_nonneg (bern_nonneg hp.le hp1.le _ _ _) q0.le
  · split
    · exact le_rfl
    · rw [div_le_one q0]
      cases b
      · exact le_max_right _ _
      · exact le_max_left _ _
  · rw [ite_eq_right hz, ite_eq_right hz, ← add_div]
    simp [bern]

/-- A product over unordered pairs, off the diagonal. -/
theorem pairs_prod (F : Sym2 (Fin n) → ℝ) (hF : ∀ z, z.IsDiag → F z = 1) :
    ∏ z, F z = ∏ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), F s(q.1, q.2) := by
  have inj : ∀ x ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
      ∀ y ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), s(x.1, x.2) = s(y.1, y.2) → x = y := by
    intro x hx y hy h
    have hx := (mem_filter.1 hx).2
    have hy := (mem_filter.1 hy).2
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hx; exact absurd hx hy.not_gt
  rw [← prod_image (f := F) (g := fun q : Fin n × Fin n => s(q.1, q.2)) inj]
  symm
  refine prod_subset (subset_univ _) fun z _ hz => hF z ?_
  by_contra hd
  induction z with
  | _ i j =>
    rw [Sym2.mk_isDiag_iff] at hd
    rcases lt_or_gt_of_ne hd with h | h
    · exact hz (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    · exact hz (mem_image.2 ⟨(j, i), mem_filter.2 ⟨mem_univ _, h⟩, Sym2.eq_swap⟩)

theorem pairs_card : ((univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)).card = n.choose 2 := by
  have h := pairs_prod (n := n) (fun z => if z.IsDiag then 1 else 2) (fun z hz => ite_eq_left hz)
  have h1 : ∏ z : Sym2 (Fin n), (if z.IsDiag then (1:ℝ) else 2) = 2^n.choose 2 := by
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    have := Sym2.card_subtype_not_diag (α := Fin n)
    rw [Fintype.card_fin, Fintype.card_subtype] at this
    convert this
  have h2 : ∏ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
      (if (s(q.1, q.2) : Sym2 (Fin n)).IsDiag then (1:ℝ) else 2) =
      2^((univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)).card := by
    rw [← prod_const]
    refine prod_congr rfl fun q hq => ite_eq_right ?_
    rw [Sym2.mk_isDiag_iff]; exact (mem_filter.1 hq).2.ne
  rw [h1, h2] at h
  exact (pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) h).symm

/-- The probability that all entries above the diagonal agree with `X`. -/
theorem agree_prob {p : ℝ} (hp : 0 < p) (X : Board n) (hX : ∀ i j, X i j = X j i) :
    ex (bern p) n (fun ω => ind (∀ i j : Fin n, i < j → ω i j = X i j)) =
      max p (1-p) ^ n.choose 2 * bwt (biasW p) X := by
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  have h1 := prob_box (n := n) p (fun i j => if i < j then {X i j} else univ)
    (fun ω => ∀ i j : Fin n, i < j → ω i j = X i j) (fun ω => by
      refine forall_congr' fun i => forall_congr' fun j => ?_
      by_cases h : i < j <;> simp [h])
  have h2 : prob (bits n p) (fun ω => ∀ i j : Fin n, i < j → ω i j = X i j) = _ := prob_ex (bern p) _
  rw [← h2, h1]
  have e1 : ∏ i : Fin n, ∏ j : Fin n, ∑ b ∈ (if i < j then {X i j} else univ : Finset Bool), (if b then p else 1-p) =
      ∏ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), bern p 0 0 (X q.1 q.2) := by
    rw [prod_filter, ← univ_product_univ, prod_product]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [h, if_true, sum_singleton]; rfl
    · simp [h]
  rw [e1]
  unfold bwt
  rw [pairs_prod (fun z => biasW p z (bitAt X z)) (fun z hz => ite_eq_left hz), ← pairs_card, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  unfold biasW
  rw [ite_eq_right (by rw [Sym2.mk_isDiag_iff]; exact (mem_filter.1 hq).2.ne), bitAt_mk hX]
  field_simp

theorem low_rank_prob {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hol : Bool) (t : ℕ) :
    ex (bern p) n (fun ω => ind ((mat (ent hol) n ω).rank ≤ t)) ≤
      max p (1-p) ^ n.choose 2 * ∑ X ∈ family n t hol false, bwt (biasW p) X := by
  have b0 := bern_nonneg hp.le hp1.le
  have key : ex (bern p) n (fun ω => ind ((mat (ent hol) n ω).rank ≤ t)) ≤
      ∑ X ∈ family n t hol false, ex (bern p) n (fun ω => ind (∀ i j : Fin n, i < j → ω i j = X i j)) := by
    unfold ex
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => b0 _ _ _)
    by_cases h : (mat (ent hol) n ω).rank ≤ t
    · have hm : tableOf hol ω ∈ family n t hol false := by
        refine mem_filter.2 ⟨mem_univ _, ⟨tableOf_symm hol ω, fun hh i => by simp [tableOf, hh]⟩, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        rw [tableOf_real] at h
        exact (rank_real _ (tableOf_symm hol ω)).trans h
      refine le_trans ?_ (single_le_sum (fun X _ => ind_nonneg _) hm)
      beta_reduce
      rw [ind_true h, ind_true fun i j hij => by simp [tableOf, hij.le, hij.ne]]
    · beta_reduce
      rw [ind_false h]; exact sum_nonneg fun X _ => ind_nonneg _
  refine key.trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun X hX => agree_prob hp X (mem_filter.1 hX).2.1.1

/-- The lower bound of Theorem 8.1 on the exponent with error `O_p(n t ω_t)`. -/
theorem rate_lower {c pr : ℕ} [Fact pr.Prime] (hc : CharBound pr c) (hN : Catalogues) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hol : Bool), 2 ≤ t → t ≤ n →
      ex (bern p) n (fun ω => ind ((mat (ent hol) n ω).rank ≤ t)) ≤
        (2:ℝ)^(-(Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) - K*((n:ℝ)*t*omega t))) := by
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  have q1 : max p (1-p) < 1 := max_lt hp1 (by linarith)
  set κ := Real.logb 2 (1/max p (1-p)) with hκ
  have κ0 : 0 < κ := Real.logb_pos one_lt_two ((one_lt_div q0).2 q1)
  have eκ : (2:ℝ)^κ = 1/max p (1-p) := Real.rpow_logb two_pos (by norm_num) (by positivity)
  obtain ⟨K, K0, hK⟩ := upper_mass hc hN κ0
  refine ⟨K, K0, fun n t hol ht hn => (low_rank_prob hp hp1 hol t).trans ?_⟩
  have h1 := hK n t hol (biasW p) (by rw [eκ]; exact biasW_sym hp hp1) ht hn
  have e : max p (1-p) ^ n.choose 2 = (2:ℝ)^(-(κ*((n:ℝ)*(n-1)/2))) := by
    have e1 : max p (1-p) = (2:ℝ)^(-κ) := by rw [Real.rpow_neg two_pos.le, eκ]; simp
    have e2 : ((n.choose 2 : ℕ):ℝ) = (n:ℝ)*(n-1)/2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
      rcases n with _ | n
      · simp
      · push_cast; simp
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, e2]; congr 1; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add two_pos]; congr 1; ring

end FiniteMath.SymmRate
