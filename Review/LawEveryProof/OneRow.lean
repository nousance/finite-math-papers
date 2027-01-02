module

public import Review.LawEveryProof.TwoSetsBound

@[expose] public section

/-!
# The display (44) and the product over the rows

Paper 1's `Corner.moment_step` and `Corner.mass_le` with weights of total mass one. The relation `E y x` between words will be
`Compat b V y x`. The last theorem is the estimate of the product of the factors `K + η^j`.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {t : ℕ}

/-- The words of `X` that are compatible with the row `y`. -/
def neighbors (E : (Fin t → ι) → (Fin t → ι) → Prop) (X : Finset (Fin t → ι)) (y : Fin t → ι) :
    Finset (Fin t → ι) := X.filter (E y)

/-- The words of `X` that are compatible with all rows of a list. -/
def common (E : (Fin t → ι) → (Fin t → ι) → Prop) {r : ℕ} (X : Finset (Fin t → ι)) (y : Fin r → Fin t → ι) :
    Finset (Fin t → ι) := X.filter fun x => ∀ i, E (y i) x

/-- The conclusion of Lemma 17.3 for the relation `E`. -/
def Incidence (w : ι → ℝ) (E : (Fin t → ι) → (Fin t → ι) → Prop) (η K : ℝ) : Prop :=
  ∀ X Y : Finset (Fin t → ι),
    η * weight w X * weight w Y < ∑ y ∈ Y, ∑ x ∈ X, (if E y x then word w y * word w x else 0) →
    weight w X * weight w Y ≤ K

theorem weight_univ (w : ι → ℝ) (hs : ∑ s, w s = 1) : weight w (univ : Finset (Fin t → ι)) = 1 := by
  unfold weight word
  rw [← Fintype.sum_pow, hs, one_pow]

omit [Fintype ι] in
theorem weight_mono (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {X Y : Finset (Fin t → ι)} (h : X ⊆ Y) : weight w X ≤ weight w Y :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => word_nonneg w hw x

theorem weight_le_one (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) (X : Finset (Fin t → ι)) : weight w X ≤ 1 :=
  (weight_mono w hw (subset_univ X)).trans_eq (weight_univ w hs)

/-- The display (44) with `j = n + 1`. -/
theorem one_row (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (E : (Fin t → ι) → (Fin t → ι) → Prop) (η K : ℝ)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence w E η K) (X : Finset (Fin t → ι)) (n : ℕ) :
    ∑ y, word w y * weight w (neighbors E X y) ^ (n + 1) ≤ weight w X ^ n * (K + η ^ (n + 1)) := by
  have hw0 (s) : 0 ≤ w s := (hw s).le
  have hX0 := weight_nonneg w hw0 X
  set Y := univ.filter fun y => η * weight w X < weight w (neighbors E X y) with hY
  have h1 : weight w X * weight w Y ≤ K := by
    rcases Y.eq_empty_or_nonempty with h0 | h0
    · rw [h0]
      simpa [weight] using hK
    · refine h X Y ?_
      calc η * weight w X * weight w Y = ∑ y ∈ Y, word w y * (η * weight w X) := by
            rw [← sum_mul, mul_comm]
            rfl
        _ < ∑ y ∈ Y, word w y * weight w (neighbors E X y) :=
            sum_lt_sum_of_nonempty h0 fun y hy => mul_lt_mul_of_pos_left (mem_filter.1 hy).2 (word_pos w hw y)
        _ = _ := by
            refine sum_congr rfl fun y _ => ?_
            rw [weight, neighbors, sum_filter, mul_sum]
            refine sum_congr rfl fun x _ => ?_
            split_ifs <;> simp
  rw [← sum_filter_add_sum_filter_not univ fun y => η * weight w X < weight w (neighbors E X y), mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ y ∈ Y, word w y * weight w X ^ (n + 1) := sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_nonneg w hw0 _) (weight_mono w hw0 (filter_subset _ _)) _)
            (word_nonneg w hw0 y)
      _ = weight w X ^ n * (weight w X * weight w Y) := by
          rw [← sum_mul, pow_succ]
          change weight w Y * _ = _
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg hX0 n)
  · calc _ ≤ ∑ y ∈ univ.filter (fun y => ¬η * weight w X < weight w (neighbors E X y)),
            word w y * (η * weight w X) ^ (n + 1) := sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_nonneg w hw0 _) (not_lt.1 (mem_filter.1 hy).2) _)
            (word_nonneg w hw0 y)
      _ = weight w (univ.filter (fun y => ¬η * weight w X < weight w (neighbors E X y))) * (η * weight w X) ^ (n + 1) := by
          rw [← sum_mul]
          rfl
      _ ≤ 1 * (η * weight w X) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (weight_le_one w hw0 hs _) (by positivity)
      _ = weight w X ^ n * (weight w X * η ^ (n + 1)) := by ring
      _ ≤ weight w X ^ n * (1 * η ^ (n + 1)) := by
          gcongr
          exact weight_le_one w hw0 hs X
      _ = _ := by rw [one_mul]

/-- Several rows, one after the other. -/
theorem many_rows (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (E : (Fin t → ι) → (Fin t → ι) → Prop) (η K : ℝ)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence w E η K) {R r : ℕ} (hr : r ≤ R) (X : Finset (Fin t → ι)) :
    ∑ y : Fin r → Fin t → ι, (∏ i, word w (y i)) * weight w (common E X y) ^ R ≤
      weight w X ^ (R - r) * ∏ i ∈ range r, (K + η ^ (R - i)) := by
  induction r generalizing X with
  | zero => simp [common]
  | succ r ih =>
    have hD : 0 ≤ ∏ i ∈ range r, (K + η ^ (R - i)) := prod_nonneg fun _ _ => by positivity
    have he : R - r = R - (r + 1) + 1 := by omega
    rw [sum_cons, prod_range_succ]
    calc _ = ∑ y, word w y * ∑ ys : Fin r → Fin t → ι, (∏ i, word w (ys i)) *
            weight w (common E (neighbors E X y) ys) ^ R := by
          refine Fintype.sum_congr _ _ fun y => ?_
          rw [mul_sum]
          refine Fintype.sum_congr _ _ fun ys => ?_
          have h1 : common E X (Fin.cons y ys : Fin (r + 1) → Fin t → ι) = common E (neighbors E X y) ys := by
            ext x
            simp [common, neighbors, Fin.forall_fin_succ, and_assoc]
          rw [h1, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
      _ ≤ ∑ y, word w y * (weight w (neighbors E X y) ^ (R - r) * ∏ i ∈ range r, (K + η ^ (R - i))) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih (by omega) _) (word_nonneg w (fun s => (hw s).le) y)
      _ = (∑ y, word w y * weight w (neighbors E X y) ^ (R - r)) * ∏ i ∈ range r, (K + η ^ (R - i)) := by
          rw [sum_mul]
          exact Fintype.sum_congr _ _ fun y => (mul_assoc _ _ _).symm
      _ ≤ weight w X ^ (R - (r + 1)) * (K + η ^ (R - r)) * ∏ i ∈ range r, (K + η ^ (R - i)) := by
          rw [he]
          exact mul_le_mul_of_nonneg_right (one_row w hw hs E η K hη hK h X _) hD
      _ = _ := by ring

/-- The probability that `R` independent rows and `R` independent columns are all compatible. -/
theorem pairs_le (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (E : (Fin t → ι) → (Fin t → ι) → Prop) (η K : ℝ)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence w E η K) (R : ℕ) :
    ∑ y : Fin R → Fin t → ι, ∑ x : Fin R → Fin t → ι,
      (if ∀ i j, E (y i) (x j) then (∏ i, word w (y i)) * ∏ j, word w (x j) else 0) ≤
        ∏ i ∈ range R, (K + η ^ (i + 1)) := by
  have h1 := many_rows w hw hs E η K hη hK h le_rfl (R := R) univ
  rw [Nat.sub_self, pow_zero, one_mul, ← prod_range_reflect] at h1
  refine (le_of_eq ?_).trans (h1.trans_eq (prod_congr rfl fun i hi => ?_))
  · refine Fintype.sum_congr _ _ fun y => ?_
    have h2 : weight w (common E univ y) ^ R = ∑ x : Fin R → Fin t → ι, if ∀ i j, E (y i) (x j) then
        ∏ j, word w (x j) else 0 := by
      have h3 : weight w (common E univ y) = ∑ x, if ∀ i, E (y i) x then word w x else 0 := by
        rw [weight, common, sum_filter]
      rw [h3, Fintype.sum_pow]
      refine Fintype.sum_congr _ _ fun x => ?_
      rw [prod_ite_zero]
      refine ite_iff ?_ _
      simp only [mem_univ, true_imp_iff]
      exact forall_comm
    rw [h2, mul_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    split_ifs <;> simp
  · have := mem_range.1 hi
    congr 2
    omega

/-- The product of the factors `K + η^j` for `K = C p^((1-γ)t)` and `η = p^(1/γ)`. -/
theorem factors_le (p C γ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hγ0 : 0 < γ) (hγ1 : γ < 1) (t R : ℕ) :
    ∏ i ∈ range R, (C * p ^ ((1 - γ) * t) + (p ^ (1 / γ)) ^ (i + 1)) ≤
      (C + 1) ^ R * p ^ ((t : ℝ) * ((1 - γ) * R - γ * t)) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : ∃ s : ℝ, 0 ≤ s ∧ (t : ℝ) * ((1 - γ) * R - γ * t) ≤ s ∧
      ∏ i ∈ range R, (C * p ^ ((1 - γ) * t) + (p ^ (1 / γ)) ^ (i + 1)) ≤ (C + 1) ^ R * p ^ s := by
    induction R with
    | zero =>
      refine ⟨0, le_rfl, ?_, by simp⟩
      have : 0 ≤ γ * ((t : ℝ) * t) := by positivity
      push_cast
      linarith
    | succ R ih =>
      obtain ⟨s, hs0, hs1, hs2⟩ := ih
      have ha : 0 ≤ (1 - γ) * (t : ℝ) := mul_nonneg (by linarith) ht
      have hf0 : 0 ≤ C * p ^ ((1 - γ) * t) + (p ^ (1 / γ)) ^ (R + 1) := by positivity
      by_cases h2 : γ * t ≤ R + 1
      · refine ⟨s + (1 - γ) * t, by linarith, ?_, ?_⟩
        · push_cast
          nlinarith
        · rw [prod_range_succ]
          have h3 : C * p ^ ((1 - γ) * t) + (p ^ (1 / γ)) ^ (R + 1) ≤ (C + 1) * p ^ ((1 - γ) * t) := by
            rw [add_mul, one_mul]
            refine add_le_add le_rfl ?_
            rw [← Real.rpow_mul_natCast hp0.le]
            refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1 ?_
            have h4 : (t : ℝ) ≤ 1 / γ * ((R + 1 : ℕ) : ℝ) := by
              rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hγ0]
              push_cast
              linarith
            nlinarith
          refine (mul_le_mul hs2 h3 hf0 (by positivity)).trans_eq ?_
          rw [Real.rpow_add hp0]
          ring
      · refine ⟨s, hs0, ?_, ?_⟩
        · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ht ?_) hs0
          have h3 : (0 : ℝ) ≤ γ * (R + 1) := by positivity
          push_cast
          linarith [not_le.1 h2]
        · rw [prod_range_succ]
          have h3 : C * p ^ ((1 - γ) * t) + (p ^ (1 / γ)) ^ (R + 1) ≤ C + 1 :=
            add_le_add (mul_le_of_le_one_right hC (Real.rpow_le_one hp0.le hp1 ha))
              (pow_le_one₀ (by positivity) (Real.rpow_le_one hp0.le hp1 (by positivity)))
          refine (mul_le_mul hs2 h3 hf0 (by positivity)).trans_eq ?_
          ring
  obtain ⟨s, -, hs1, hs2⟩ := h1
  exact hs2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hs1) (by positivity))

end FiniteMath.LawEvery
