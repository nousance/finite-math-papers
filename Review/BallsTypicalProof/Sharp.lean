module

public import Review.BallsTypicalProof.Integral

@[expose] public section

/-! # The sharp number of fillings with equal row sums -/

noncomputable section
namespace BallsTypical
open Finset BallsFill MeasureTheory
open scoped Classical

variable {H : Type} [Fintype H] {i0 : H}

/-- Frequencies extended by zero at i0. -/
def ext (i0 : H) (y : {i // i ≠ i0} → ℝ) (i : H) : ℝ := if h : i ≠ i0 then y ⟨i, h⟩ else 0

lemma ext_zero (y : {i // i ≠ i0} → ℝ) : ext i0 y i0 = 0 := by simp [ext]

lemma ext_sum (y : {i // i ≠ i0} → ℝ) (g : H → ℝ → ℝ) (g0 : ∀ i, g i 0 = 0) : ∑ i, g i (ext i0 y i) = ∑ k : {i // i ≠ i0}, g k (y k) := by
  rw [← add_sum_erase _ _ (mem_univ i0), ext_zero, g0, zero_add]
  rw [sum_subtype (univ.erase i0) (p := fun i => i ≠ i0) (fun i => by simp)]
  refine sum_congr rfl fun k _ => ?_
  unfold ext; rw [dif_pos k.2]

lemma ext_cont : Continuous (ext i0) := by
  refine continuous_pi fun i => ?_
  unfold ext
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

lemma psi_cont (t : ℕ) : Continuous (psi (H := H) t) := by
  unfold psi phase; fun_prop

variable {n : ℕ}

/-- The product of the character sums over all columns, expanded. -/
lemma prod_expand (t : Fin n → ℕ) (ht : ∀ j, t j ≤ Fintype.card H) {d : ℕ} (hd : ∑ j, t j = Fintype.card H * d) (y : {i // i ≠ i0} → ℝ) :
    (∏ j, psi (t j) (ext i0 y)) * (∏ j, (#(words H (t j)) : ℂ)) =
      ∑ w ∈ Fintype.piFinset fun j => words H (t j), Complex.exp ((∑ k : {i // i ≠ i0}, y k * ((∑ j, BallsFill.val (w j k) - d : ℤ) : ℝ) : ℝ) * Complex.I) := by
  have hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i0⟩
  rw [← prod_mul_distrib, prod_congr rfl fun j _ => show psi (t j) (ext i0 y) * (#(words H (t j)) : ℂ) =
    ∑ x ∈ words H (t j), Complex.exp (phase (t j) (ext i0 y) x * Complex.I) by
      unfold psi; exact div_mul_cancel₀ _ (by exact_mod_cast (words_pos (ht j)).ne'), prod_univ_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum]
  congr 3
  have : ∑ k : {i // i ≠ i0}, y k * ((∑ j, BallsFill.val (w j k) - d : ℤ) : ℝ) = ∑ i, ext i0 y i * ((∑ j, BallsFill.val (w j i) - d : ℤ) : ℝ) :=
    (ext_sum y (fun i x => x * ((∑ j, BallsFill.val (w j i) - d : ℤ) : ℝ)) fun i => zero_mul _).symm
  rw [this]; unfold phase
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← sum_div]
  congr 1; push_cast; congr 1
  have : (∑ j, (t j : ℝ)) = Fintype.card H * d := by exact_mod_cast hd
  rw [this]; field_simp

/-- Fourier inversion. -/
lemma inversion (t : Fin n → ℕ) (ht : ∀ j, t j ≤ Fintype.card H) {d : ℕ} (hd : ∑ j, t j = Fintype.card H * d) :
    ∫ y, ∏ j, psi (t j) (ext i0 y) ∂(box {i // i ≠ i0}) =
      ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card {i // i ≠ i0} * (cnt (H := H) t fun _ => (d : ℤ)) / ∏ j, (#(words H (t j)) : ℂ) := by
  have p0 : (∏ j, (#(words H (t j)) : ℂ)) ≠ 0 := prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (words_pos (ht j)).ne'
  rw [eq_div_iff p0, ← integral_mul_const]
  simp only [prod_expand t ht hd]
  haveI : IsFiniteMeasure (box {i // i ≠ i0}) := by unfold box; infer_instance
  rw [integral_finsetSum _ fun w _ => ?_]
  · simp only [orth_box]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold cnt
    congr 1
    refine filter_congr fun w hw => ?_
    constructor
    · intro h i
      by_cases q : i = i0
      · have tot : ∑ i, ∑ j, BallsFill.val (w j i) = Fintype.card H * d := by
          rw [sum_comm, sum_congr rfl fun j _ => (sum_val (w j)).trans (by rw [mem_words.1 (Fintype.mem_piFinset.1 hw j)])]
          exact_mod_cast hd
        rw [← add_sum_erase _ _ (mem_univ i0), sum_congr rfl fun i hi => show ∑ j, BallsFill.val (w j i) = d from
          sub_eq_zero.1 (h ⟨i, (mem_erase.1 hi).1⟩), sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
          Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i0⟩)] at tot
        rw [q]; push_cast at tot; linarith
      · exact sub_eq_zero.1 (h ⟨i, q⟩)
    · exact fun h k => sub_eq_zero.2 (h k)
  · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

/-- The sharp count: the relative error is at most K/n, when a fraction rho of the columns has a
single one to place. -/
theorem sharp_count {h : ℕ} (h2 : 2 ≤ h) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧ ∀ (H : Type) [Fintype H], Fintype.card H = h →
    ∀ (n d : ℕ) (t : Fin n → ℕ), 0 < n → (∀ j, t j ≤ h) → ∑ j, t j = h * d → ρ * n ≤ #{j | t j = 1} →
      |(cnt (H := H) t fun _ => (d : ℤ)) / (∏ j, (h.choose (t j) : ℝ)) * (Real.sqrt (2 * Real.pi * variance h t) ^ (h - 1) / Real.sqrt h) - 1| ≤ K / n := by
  obtain ⟨K, c, K0, c0, P⟩ := pointwise h2 hρ
  refine ⟨K * Real.sqrt (1 / (2 * c)) ^ (h - 1), by positivity, ?_⟩
  intro H _ hH n d t hn ht hd hone
  have hne : Nonempty H := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i0⟩ := hne
  have pp := Real.pi_pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cK : Fintype.card {i // i ≠ i0} = h - 1 := by rw [Fintype.card_subtype_compl, hH]; simp
  have hh : (h : ℝ) = Fintype.card {i // i ≠ i0} + 1 := by rw [cK, Nat.cast_sub (by omega)]; push_cast; ring
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have P := P H (Fin n) hH (by rw [Fintype.card_fin]; exact hn) t ht (by rw [Fintype.card_fin]; exact hone) i0
  rw [Fintype.card_fin] at P
  obtain ⟨V0, V1⟩ := variance_bounds (H := H) (by rw [hH]; exact h2) (t := t) (by rw [hH]; exact ht) (ρ := ρ) (by rw [Fintype.card_fin]; exact hone)
  rw [hH, Fintype.card_fin] at V0 V1
  set V := variance h t with hV
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  set f : ({i // i ≠ i0} → ℝ) → ℂ := fun y => ∏ j, psi (t j) (ext i0 y) with hf
  set G : ({i // i ≠ i0} → ℝ) → ℝ := fun y => Real.exp (-(V * (∑ k, y k ^ 2 - (∑ k, y k) ^ 2 / h) / 2)) with hG
  have quadE : ∀ y, quad (ext i0 y) = ∑ k, y k ^ 2 - (∑ k, y k) ^ 2 / h := fun y => by
    unfold quad; rw [ext_sum y (fun _ x => x ^ 2) (by simp), ext_sum y (fun _ x => x) (by simp), hH]
  have sqE : ∀ y, ∑ i, ext i0 y i ^ 2 = ∑ k, y k ^ 2 := fun y => ext_sum y (fun _ x => x ^ 2) (by simp)
  have inv := inversion (i0 := i0) t (by rw [hH]; exact ht) (by rw [hH]; exact hd)
  have gf := gauss_form (K := {i // i ≠ i0}) Vp hh
  haveI : IsFiniteMeasure (box {i // i ≠ i0}) := by unfold box; infer_instance
  have fc : Continuous f := by
    refine continuous_finsetProd _ fun j _ => (psi_cont (t j)).comp ext_cont
  have fi : Integrable f (box {i // i ≠ i0}) := by
    refine Integrable.of_bound fc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [hf, norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => psi_le_one _ _
  set E : ({i // i ≠ i0} → ℝ) → ℝ := fun y => K / n * Real.exp (-(c * n * ∑ k, y k ^ 2)) with hE
  obtain ⟨Ei, Ev⟩ := gauss_int (K := {i // i ≠ i0}) (by positivity : 0 < c * n)
  have Ei : Integrable E := Ei.const_mul _
  have Gi : Integrable G := by
    by_contra q
    rw [integral_undef q] at gf
    have : 0 < Real.sqrt (2 * Real.pi / V) ^ Fintype.card {i // i ≠ i0} * Real.sqrt h := by positivity
    linarith
  set B : Set ({i // i ≠ i0} → ℝ) := Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi with hB
  have Bm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have on : ∀ y ∈ B, |(f y).re - G y| ≤ E y := fun y hy => by
    have := (P (ext i0 y) (ext_zero y)).1 fun i => by
      unfold ext; split_ifs with q
      · have := hy ⟨i, q⟩ (Set.mem_univ _); exact abs_le.2 ⟨this.1.le, this.2⟩
      · simpa using pp.le
    rw [quadE, sqE] at this
    refine this.trans (le_of_eq ?_); simp only [hE]; congr 3; ring
  have off : ∀ y ∈ Bᶜ, |G y| ≤ E y := fun y hy => by
    have : ∃ i, Real.pi ≤ |ext i0 y i| := by
      rw [Set.mem_compl_iff, hB, Set.mem_univ_pi] at hy
      push Not at hy
      obtain ⟨k, hk⟩ := hy
      refine ⟨k, ?_⟩
      unfold ext; rw [dif_pos k.2]
      by_contra q; push Not at q
      exact hk ⟨(abs_lt.1 q).1, (abs_lt.1 q).2.le⟩
    have := (P (ext i0 y) (ext_zero y)).2 this
    rw [quadE, sqE] at this
    rw [abs_of_pos (Real.exp_pos _)]
    refine this.trans (le_of_eq ?_); simp only [hE]; congr 3; ring
  have re : ∫ y in B, (f y).re = (∫ y, f y ∂(box {i // i ≠ i0})).re := by
    rw [box_eq] at fi ⊢
    exact integral_re fi
  have reI : IntegrableOn (fun y => (f y).re) B := by rw [box_eq] at fi; exact fi.re
  have main : |(∫ y in B, (f y).re) - ∫ y, G y| ≤ ∫ y, E y := by
    rw [← integral_add_compl Bm Gi, ← integral_add_compl Bm Ei, ← sub_sub, ← integral_sub reI Gi.integrableOn]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_ Ei.integrableOn Bm on)
      exact (reI.sub Gi.integrableOn).abs
    · exact (abs_integral_le_integral_abs).trans (setIntegral_mono_on Gi.integrableOn.abs Ei.integrableOn Bm.compl off)
  have Ev' : ∫ y, E y = K / n * Real.sqrt (Real.pi / (c * n)) ^ (h - 1) := by
    simp only [hE]; rw [integral_const_mul, Ev, cK]
  set W : ℝ := ∏ j, (h.choose (t j) : ℝ) with hW
  have W0 : 0 < W := prod_pos fun j _ => by exact_mod_cast Nat.choose_pos (ht j)
  set N : ℝ := ((cnt (H := H) t fun _ => (d : ℤ) : ℕ) : ℝ) with hN
  have reV : (∫ y, f y ∂(box {i // i ≠ i0})).re = (2 * Real.pi) ^ (h - 1) * N / W := by
    have : (∏ j, (#(words H (t j)) : ℂ)) = ((W : ℝ) : ℂ) := by
      rw [hW]; push_cast; exact prod_congr rfl fun j _ => by rw [card_words, hH]
    rw [inv, this, cK]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [re, reV, gf, Ev', cK] at main
  set M : ℝ := Real.sqrt (2 * Real.pi / V) ^ (h - 1) * Real.sqrt h with hM
  have M0 : 0 < M := by positivity
  have id1 : N / W * (Real.sqrt (2 * Real.pi * V) ^ (h - 1) / Real.sqrt h) = (2 * Real.pi) ^ (h - 1) * N / W / M := by
    have : Real.sqrt (2 * Real.pi * V) * Real.sqrt (2 * Real.pi / V) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * V * (2 * Real.pi / V) = (2 * Real.pi) ^ 2 by have := Vp.ne'; field_simp, Real.sqrt_sq (by positivity)]
    have k : (2 * Real.pi) ^ (h - 1) = Real.sqrt (2 * Real.pi * V) ^ (h - 1) * Real.sqrt (2 * Real.pi / V) ^ (h - 1) := by rw [← mul_pow, this]
    rw [k, hM]
    have : 0 < Real.sqrt (2 * Real.pi / V) := by positivity
    have : 0 < Real.sqrt h := by positivity
    field_simp
  rw [id1]
  have e : (2 * Real.pi) ^ (h - 1) * N / W / M - 1 = ((2 * Real.pi) ^ (h - 1) * N / W - M) / M := by field_simp
  rw [e, abs_div, abs_of_pos M0, div_le_iff₀ M0]
  refine main.trans ?_
  have rt : Real.sqrt (Real.pi / (c * n)) ≤ Real.sqrt (1 / (2 * c)) * Real.sqrt (2 * Real.pi / V) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [show 1 / (2 * c) * (2 * Real.pi / V) = Real.pi / (c * V) by field_simp]
    exact div_le_div_of_nonneg_left pp.le (by positivity) (mul_le_mul_of_nonneg_left V1 c0.le)
  have s1 : 1 ≤ Real.sqrt h := Real.one_le_sqrt.2 (by linarith)
  calc K / n * Real.sqrt (Real.pi / (c * n)) ^ (h - 1) ≤ K / n * (Real.sqrt (1 / (2 * c)) * Real.sqrt (2 * Real.pi / V)) ^ (h - 1) := by gcongr
    _ = K * Real.sqrt (1 / (2 * c)) ^ (h - 1) / n * (Real.sqrt (2 * Real.pi / V) ^ (h - 1) * 1) := by rw [mul_pow]; ring
    _ ≤ _ := by rw [hM]; gcongr

end BallsTypical
