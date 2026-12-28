module

public import FiniteMath.FiniteLaw.JSSMultiplicityFinal

@[expose] public section

/-!
# Finite likelihood-ratio transfer for nearby laws

The first moment is recomputed using the new weights and the original
event labels. It is not replaced by the symmetry count of the new law.
This distinction is essential when an exact symmetry of the reference
law is slightly broken.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Filter Matrix
open scoped Classical

theorem eventMass_change_of_measure {Ω : Type*} [Fintype Ω]
    (v w : Ω → ℝ) (A : ℝ) (hvw : ∀ x, v x ≤ A * w x) (E : Ω → Prop) :
    eventMass v E ≤ A * eventMass w E := by
  unfold eventMass
  rw [mul_sum]
  apply sum_le_sum
  intro x _hx
  by_cases hE : E x
  · simpa only [ite_eq_left hE] using hvw x
  · simp [hE]

/-- A per-letter likelihood bound lifts through all entries of a rectangle. -/
theorem matrix_weight_change_of_measure {ι : Type}
    (v w : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (R : ℝ)
    (hvw : ∀ i, v i ≤ R * w i) (m n : ℕ) (X : Matrix (Fin m) (Fin n) ι) :
    JSS.Sparse.weight v X ≤ R^(m*n) * JSS.Sparse.weight w X := by
  have hprod : (∏ i, ∏ j, v (X i j)) ≤ ∏ i, ∏ j, R * w (X i j) := by
    apply Finset.prod_le_prod₀
    · intro i _hi
      exact prod_nonneg (fun j _hj => hv (X i j))
    · intro i _hi
      apply Finset.prod_le_prod₀
      · intro j _hj
        exact hv (X i j)
      · intro j _hj
        exact hvw (X i j)
  calc
    JSS.Sparse.weight v X ≤ ∏ i, ∏ j, R * w (X i j) := hprod
    _ = R^(m*n) * JSS.Sparse.weight w X := by
      simp only [JSS.Sparse.weight, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin, ← pow_mul]
      rw [Nat.mul_comm n m]

theorem matrix_event_change_of_measure {ι : Type} [Fintype ι]
    (v w : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (R : ℝ)
    (hvw : ∀ i, v i ≤ R * w i) (m n : ℕ)
    (E : Matrix (Fin m) (Fin n) ι → Prop) :
    eventMass (JSS.Sparse.weight v) E ≤
      R^(m*n) * eventMass (JSS.Sparse.weight w) E :=
  eventMass_change_of_measure _ _ _
    (matrix_weight_change_of_measure v w hv R hvw m n) E

/-- Transfer the two nonnegative error contributions, not a signed remainder. -/
theorem finite_tail_error_change_of_measure
    {Ω L : Type*} [Fintype Ω] [Fintype L]
    (v w : Ω → ℝ) (hv : ∀ x, 0 ≤ v x) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hvw : ∀ x, v x ≤ A * w x)
    (E : L → Ω → Prop) (tail : Ω → Prop)
    (hp : ∀ l m, l ≠ m → eventMass w (fun x => E l x ∧ E m x) ≤ B)
    (hc : ∀ l x, E l x → tail x) :
    |eventMass v tail - ∑ l, eventMass v (E l)| ≤
      A * ((Fintype.card L : ℝ)^2 * B +
        eventMass w (fun x => tail x ∧ ¬∃ l, E l x)) := by
  have hp' (l m : L) (hlm : l ≠ m) :
      eventMass v (fun x => E l x ∧ E m x) ≤ A * B :=
    (eventMass_change_of_measure v w A hvw _).trans
      (mul_le_mul_of_nonneg_left (hp l m hlm) hA)
  calc
    |eventMass v tail - ∑ l, eventMass v (E l)| ≤
        (Fintype.card L : ℝ)^2 * (A * B) +
          eventMass v (fun x => tail x ∧ ¬∃ l, E l x) :=
      finite_tail_error v hv E tail (mul_nonneg hA hB) hp' hc
    _ ≤ (Fintype.card L : ℝ)^2 * (A * B) +
          A * eventMass w (fun x => tail x ∧ ¬∃ l, E l x) :=
      add_le_add le_rfl (eventMass_change_of_measure v w A hvw _)
    _ = _ := by ring

/-- The main base changes by at most the (k+1)-st power of a per-letter factor. -/
theorem base_change_of_measure {ι : Type} [Fintype ι] {F : Type*} [Field F]
    (a : ι → F) (v w : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    {R : ℝ} (hR : 1 ≤ R) (hvw : ∀ i, v i ≤ R * w i) (k : ℕ) :
    Exact.base a v k ≤ R^(k+1) * Exact.base a w k := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let zv : ℝ := ∑ i, if a i = 0 then v i else 0
  let zw : ℝ := ∑ i, if a i = 0 then w i else 0
  have hzv : 0 ≤ zv := sum_nonneg (fun i _ => by split <;> simp_all)
  have hzw : 0 ≤ zw := sum_nonneg (fun i _ => by split <;> simp_all)
  have hzero : zv ≤ R * zw := eventMass_change_of_measure v w R hvw (fun i => a i = 0)
  have hRpow : R^k ≤ R^(k+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hR0 k) hR
  change max (zv^k) (∑ i, v i^(k+1)) ≤ R^(k+1) * _
  apply max_le
  · calc
      zv^k ≤ (R*zw)^k := pow_le_pow_left₀ hzv hzero k
      _ = R^k * zw^k := mul_pow _ _ _
      _ ≤ R^(k+1) * zw^k := mul_le_mul_of_nonneg_right hRpow (pow_nonneg hzw k)
      _ ≤ R^(k+1) * Exact.base a w k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hR0 (k+1))
  · calc
      (∑ i, v i^(k+1)) ≤ ∑ i, (R*w i)^(k+1) :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ (hv i) (hvw i) (k+1))
      _ = R^(k+1) * ∑ i, w i^(k+1) := by simp only [mul_pow, mul_sum]
      _ ≤ R^(k+1) * Exact.base a w k :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hR0 (k+1))

/-- The precise scalar calculation underlying the 1/n stability window. -/
theorem perturbation_exponent_bound {d γ : ℝ} {k n : ℕ}
    (_hγ : 0 < γ) (hn : 0 < n) (hkn : k+1 ≤ n)
    (hd : 0 ≤ d) (hsmall : d ≤ γ / (4*n)) :
    -γ*n + ((n : ℝ)^2 + (k+1)*n)*d ≤ -(γ/2)*n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn' : (k+1 : ℝ) ≤ n := by exact_mod_cast hkn
  have hdn : d * (4*n) ≤ γ := (le_div_iff₀ (by positivity)).mp hsmall
  have hcoeff : (n : ℝ)^2 + (k+1)*n ≤ 2*(n : ℝ)^2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hcoeff hd
  have hscaled := mul_le_mul_of_nonneg_right hdn hn'.le
  nlinarith

/-- Absorb the three nonnegative error budgets before changing the law. -/
theorem absorb_label_error_budget
    {L : ℕ → Type*} [∀ n, Fintype (L n)]
    {θ T U M C A : ℝ} (hθ : 0 ≤ θ) (hθM : θ < M)
    (hT : 0 < T) (hTM : T < M) (hU : 0 < U) (hUM : U < M)
    (hC : 0 ≤ C) (d : ℕ)
    (hcard : ∀ n, (Fintype.card (L n) : ℝ) ≤ A * ((n : ℝ) + 1)^d) :
    ∃ B : ℝ, 0 < B ∧ B < M ∧ ∀ᶠ n : ℕ in atTop,
      (Fintype.card (L n) : ℝ)^2 * (C*θ^n) + T^n + U^n ≤ B^n := by
  let ρ := max θ (max T U)
  have hρ : 0 < ρ := hT.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hρM : ρ < M := max_lt hθM (max_lt hTM hUM)
  let f (n : ℕ) := (Fintype.card (L n) : ℝ)^2 * (C*θ^n) + T^n + U^n
  have hf0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  obtain ⟨B, hB, hBM, hbound⟩ := absorb_error
    (f := f) (L := fun _ => 0) hρ hρM
    (show 0 ≤ A^2*C+2 by positivity) (d*2) (by
      filter_upwards [] with n
      rw [sub_zero, abs_of_nonneg (hf0 n)]
      have hcard2 := pow_le_pow_left₀
        (Nat.cast_nonneg (α := ℝ) (Fintype.card (L n))) (hcard n) 2
      rw [mul_pow, ← pow_mul] at hcard2
      have hθn : θ^n ≤ ρ^n := pow_le_pow_left₀ hθ (le_max_left _ _) n
      have hTn : T^n ≤ ρ^n := pow_le_pow_left₀ hT.le
        ((le_max_left _ _).trans (le_max_right _ _)) n
      have hUn : U^n ≤ ρ^n := pow_le_pow_left₀ hU.le
        ((le_max_right _ _).trans (le_max_right _ _)) n
      have hP : (1 : ℝ) ≤ ((n : ℝ)+1)^(d*2) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpair : (Fintype.card (L n) : ℝ)^2 * (C*θ^n) ≤
          (A^2 * ((n : ℝ)+1)^(d*2)) * (C*ρ^n) :=
        mul_le_mul hcard2 (mul_le_mul_of_nonneg_left hθn hC)
          (mul_nonneg hC (pow_nonneg hθ n)) (by positivity)
      have hpρ : ρ^n ≤ ((n : ℝ)+1)^(d*2) * ρ^n :=
        le_mul_of_one_le_left (pow_nonneg hρ.le n) hP
      calc
        f n ≤ (A^2 * ((n : ℝ)+1)^(d*2)) * (C*ρ^n) +
            ((n : ℝ)+1)^(d*2) * ρ^n + ((n : ℝ)+1)^(d*2) * ρ^n :=
          add_le_add (add_le_add hpair (hTn.trans hpρ)) (hUn.trans hpρ)
        _ = (A^2*C+2) * ((n : ℝ)+1)^(d*2) * ρ^n := by ring)
  refine ⟨B, hB, hBM, ?_⟩
  filter_upwards [hbound] with n hn
  simpa only [sub_zero, abs_of_nonneg (hf0 n)] using hn

variable {ι : Type} [Fintype ι] [Nontrivial ι]
variable {F : Type*} [Field F] [Algebra ℚ F]

omit [Algebra ℚ F] [Nontrivial ι] in
theorem eventMass_rank_tail (a : ι → F) (v : ι → ℝ) (k n : ℕ) :
    eventMass (JSS.Sparse.weight v)
      (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank+k ≤ n) =
      Exact.tail a v k n := by
  unfold eventMass Exact.tail JSS.Sparse.weight
  apply sum_congr rfl
  intro X _
  by_cases h : (X.map a).rank+k ≤ n <;> simp [h]

omit [Algebra ℚ F] in
theorem injective_alphabet_has_nonzero (a : ι → F) (ha : Function.Injective a) :
    ∃ i, a i ≠ 0 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  by_contra! hall
  exact hij (ha ((hall i).trans (hall j).symm))

/-- The canonical first moment under v, retaining all labels of reference w. -/
def reference_first_moment (a : ι → F) (ha : Function.Injective a)
    (w v : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ l : Label (Shannon.Counting.lawScalars w a
      (injective_alphabet_has_nonzero a ha)) n k,
    eventMass (JSS.Sparse.weight v)
      (fun X : Matrix (Fin n) (Fin n) ι => labelEvent l (X.map a))

/-- A fully proved change-of-law endpoint. Every probabilistic error input
is supplied by the existing fixed-reference-law theorems. -/
theorem multiplicative_change_of_law (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → ∀ (R : ℝ), 0 ≤ R →
        (∀ i, v i ≤ R * w i) →
        |Exact.tail a v k n - reference_first_moment a ha w v k n| ≤ R^(n*n)*B^n ∧
        |Exact.mass a v k n - reference_first_moment a ha w v k n| ≤ R^(n*n)*B^n := by
  let hnz := injective_alphabet_has_nonzero a ha
  let G := Shannon.Counting.lawScalars w a hnz
  have hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t :=
    fun t ht => (Shannon.Counting.mem_lawScalars hnz t).mp ht
  obtain ⟨C, θ, hC, hθ, hθM, hpairs⟩ :=
    label_pair_original_uniform_base (G := G) hpos hsum ha hnu hG hk
  obtain ⟨T, hT, hTM, hoff⟩ := Shannon.off_dominant_exponential a ha w hpos hsum hnu k hk
  obtain ⟨U, hU, hUM, hnext⟩ := Exact.smaller_tail a ha w hpos hsum k
  obtain ⟨B, hB, hBM, hbudget⟩ := absorb_label_error_budget
    (L := fun n => Label G n k) hθ.le hθM hT hTM hU hUM hC
    (k+1) (fun n => label_card_polynomial G n k)
  let E (n : ℕ) (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) := labelEvent l (X.map a)
  let tail (n : ℕ) (X : Matrix (Fin n) (Fin n) ι) := (X.map a).rank + k ≤ n
  have hc (n : ℕ) (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) (h : E n l X) : tail n X :=
    dominant_rank ((Shannon.Counting.dominant_iff_labels hnz (X.map a)).mpr ⟨l, h⟩)
  have hr : ∀ᶠ n : ℕ in atTop,
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        tail n X ∧ ¬∃ l : Label G n k, E n l X) ≤ T^n := by
    filter_upwards [hoff] with n hn
    have he (X : Matrix (Fin n) (Fin n) ι) :
        (∃ l : Label G n k, E n l X) ↔
          dominant {t | Multipliers.IsLawMultiplier w a t} k (X.map a) :=
      (Shannon.Counting.dominant_iff_labels hnz (X.map a)).symm
    simpa only [eventMass, he, tail, JSS.Sparse.weight] using hn
  refine ⟨B, hB, hBM, ?_⟩
  filter_upwards [hpairs, hr, hnext, hbudget] with n hp hr' hn hb
  intro v hv R hR hvw
  let A := R^(n*n)
  have hA : 0 ≤ A := pow_nonneg hR _
  have hwv (X : Matrix (Fin n) (Fin n) ι) :
      0 ≤ JSS.Sparse.weight v X :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hv _).le
  have hweight (X : Matrix (Fin n) (Fin n) ι) :
      JSS.Sparse.weight v X ≤ A * JSS.Sparse.weight w X :=
    matrix_weight_change_of_measure v w (fun i => (hv i).le) R hvw n n X
  have ht := finite_tail_error_change_of_measure
    (JSS.Sparse.weight v) (JSS.Sparse.weight w) hwv hA
    (mul_nonneg hC (pow_nonneg hθ.le n)) hweight (E n) (tail n) hp (hc n)
  have ht' : |Exact.tail a v k n - reference_first_moment a ha w v k n| ≤
      A * ((Fintype.card (Label G n k) : ℝ)^2*(C*θ^n) + T^n) := by
    have h := ht.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hr') hA)
    have heq : eventMass (JSS.Sparse.weight v) (tail n) = Exact.tail a v k n :=
      eventMass_rank_tail a v k n
    rw [heq] at h
    exact h
  have hnv : Exact.tail a v (k+1) n ≤ A*U^n := by
    have hm := matrix_event_change_of_measure v w (fun i => (hv i).le)
      R hvw n n (fun X => (X.map a).rank+(k+1) ≤ n)
    rw [eventMass_rank_tail, eventMass_rank_tail] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hn hA)
  have hcommon : A*((Fintype.card (Label G n k) : ℝ)^2*(C*θ^n)+T^n+U^n) ≤ A*B^n :=
    mul_le_mul_of_nonneg_left hb hA
  constructor
  · exact ht'.trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg hU.le n)) hA).trans hcommon)
  · have hsplit := Exact.split_tail a v k n
    have hnonneg := Exact.tail_nonneg a hv (k+1) n
    have hid : Exact.mass a v k n - reference_first_moment a ha w v k n =
        (Exact.tail a v k n - reference_first_moment a ha w v k n) -
          Exact.tail a v (k+1) n := by linarith
    calc
      |Exact.mass a v k n - reference_first_moment a ha w v k n| =
          |(Exact.tail a v k n - reference_first_moment a ha w v k n) -
            Exact.tail a v (k+1) n| := congrArg abs hid
      _ ≤ |Exact.tail a v k n - reference_first_moment a ha w v k n| +
          |Exact.tail a v (k+1) n| := abs_sub _ _
      _ ≤ A * ((Fintype.card (Label G n k) : ℝ)^2*(C*θ^n)+T^n) + A*U^n := by
        rw [abs_of_nonneg hnonneg]
        exact add_le_add ht' hnv
      _ = A*((Fintype.card (Label G n k) : ℝ)^2*(C*θ^n)+T^n+U^n) := by ring
      _ ≤ A*B^n := hcommon

/-- Uniform nearby-law asymptotics on a 1/n logarithmic likelihood window.
The reference symmetry patterns are retained individually in the target.
The exponent and threshold depend only on the reference law and k. -/
theorem multiplicative_local_law_stability (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → ∀ (d : ℝ), 0 ≤ d → d ≤ γ/(4*n) →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n - reference_first_moment a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) ∧
        |Exact.mass a v k n - reference_first_moment a ha w v k n| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) := by
  obtain ⟨B, hB, hBM, hbound⟩ := multiplicative_change_of_law a ha w hpos hsum hnu k hk
  obtain ⟨γ, hγ, he⟩ := geometric_error_eq hB hBM
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (k+1)] with n hn hkn
  intro v hv d hd hsmall hvw hwv
  have hR : 0 ≤ Real.exp d := (Real.exp_pos d).le
  have hpair := hn v hv (Real.exp d) hR hvw
  have hbase := base_change_of_measure a w v (fun i => (hpos i).le)
    (fun i => (hv i).le) (Real.one_le_exp hd) hwv k
  have hbasepow := pow_le_pow_left₀ (Exact.base_pos a hpos k).le hbase n
  rw [mul_pow, ← pow_mul] at hbasepow
  have heq : (Real.exp d)^(n*n) *
        ((Real.exp d)^((k+1)*n) * (Exact.base a v k)^n * Real.exp (-γ*n)) =
      (Exact.base a v k)^n *
        Real.exp (-γ*n+((n:ℝ)^2+(k+1)*n)*d) := by
    rw [← Real.exp_mul_natCast, ← Real.exp_mul_natCast]
    calc
      Real.exp (d * ↑(n*n)) *
          (Real.exp (d * ↑((k+1)*n)) * (Exact.base a v k)^n * Real.exp (-γ*n)) =
        (Exact.base a v k)^n *
          (Real.exp (d * ↑(n*n)) * Real.exp (d * ↑((k+1)*n)) * Real.exp (-γ*n)) := by ring
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        push_cast
        ring
  have hscalar : (Real.exp d)^(n*n)*B^n ≤
      (Exact.base a v k)^n * Real.exp (-(γ/2)*n) := by
    rw [he n]
    calc
      (Real.exp d)^(n*n) * ((Exact.base a w k)^n * Real.exp (-γ*n)) ≤
          (Real.exp d)^(n*n) *
            ((Real.exp d)^((k+1)*n) * (Exact.base a v k)^n * Real.exp (-γ*n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbasepow (Real.exp_pos _).le) (pow_nonneg hR _)
      _ = (Exact.base a v k)^n *
          Real.exp (-γ*n+((n:ℝ)^2+(k+1)*n)*d) := heq
      _ ≤ (Exact.base a v k)^n * Real.exp (-(γ/2)*n) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (perturbation_exponent_bound hγ (by omega) hkn hd hsmall))
          (pow_nonneg (Exact.base_pos a hv k).le n)
  exact ⟨hpair.1.trans hscalar, hpair.2.trans hscalar⟩

omit [Algebra ℚ F] in
/-- When the exact scalar symmetry groups agree, the reference first moment
is precisely the original two displayed terms for the perturbed law. -/
theorem reference_first_moment_eq_mainTerm
    (a : ι → F) (ha : Function.Injective a) (w v : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hvs : ∑ i, v i = 1)
    (hsym : ∀ t, Multipliers.IsLawMultiplier w a t ↔ Multipliers.IsLawMultiplier v a t)
    (k n : ℕ) :
    reference_first_moment a ha w v k n =
      mainTerm n k (symmetryCount v a)
        (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1)) := by
  let hnz := injective_alphabet_has_nonzero a ha
  let G := Shannon.Counting.lawScalars w a hnz
  have hG : ∀ t ∈ G, Multipliers.IsLawMultiplier v a t :=
    fun t ht => (hsym t).mp ((Shannon.Counting.mem_lawScalars hnz t).mp ht)
  have hcount : symmetryCount w a = symmetryCount v a := by
    unfold symmetryCount
    congr 1
    exact Set.ext hsym
  change (∑ l : Label G n k, JSS.Sparse.mass v
    (fun X : Matrix (Fin n) (Fin n) ι => labelEvent l (X.map a))) = _
  rw [Shannon.Counting.label_first_moment hv hvs ha hG]
  exact congrArg (fun h => mainTerm n k h
    (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1)))
    ((lawScalars_card w a hnz).trans hcount)

/-- The original explicit two-term approximation is uniform over the 1/n
likelihood neighborhood restricted to the reference symmetry class. -/
theorem multiplicative_local_same_symmetry
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (v : ι → ℝ), (∀ i, 0 < v i) → (∑ i, v i = 1) →
        (∀ t, Multipliers.IsLawMultiplier w a t ↔ Multipliers.IsLawMultiplier v a t) →
        ∀ (d : ℝ), 0 ≤ d → d ≤ γ/(4*n) →
        (∀ i, v i ≤ Real.exp d * w i) →
        (∀ i, w i ≤ Real.exp d * v i) →
        |Exact.tail a v k n - mainTerm n k (symmetryCount v a)
          (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1))| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) ∧
        |Exact.mass a v k n - mainTerm n k (symmetryCount v a)
          (∑ i, if a i = 0 then v i else 0) (∑ i, v i^(k+1))| ≤
          (Exact.base a v k)^n * Real.exp (-(γ/2)*n) := by
  obtain ⟨γ, hγ, hbound⟩ := multiplicative_local_law_stability a ha w hpos hsum hnu k hk
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hbound] with n hn
  intro v hv hvs hsym d hd hsmall hvw hwv
  have h := hn v hv d hd hsmall hvw hwv
  rwa [reference_first_moment_eq_mainTerm a ha w v hv hvs hsym k n] at h

end JSS.Multiplicity
