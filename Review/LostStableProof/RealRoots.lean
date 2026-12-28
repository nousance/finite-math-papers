module

public import Review.LostStableProof.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

/-!
# Numbers in [0,1] whose elementary symmetric polynomials are close
-/

noncomputable section
open Finset
open scoped Classical
namespace LostStable

variable {s : ℕ}

/-- The real numbers as complex ones. -/
def cx (x : Fin s → ℝ) : Fin s → ℂ := fun i => (x i : ℂ)

/-- A cut c away from the numbers x has as many of the numbers y above it. -/
theorem cut_count {x y : Fin s → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (H : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖pr (cx x) z - pr (cx y) z‖ < r^s)
    {c : ℝ} (hc : ∀ j, r ≤ |c - x j|) :
    (univ.filter fun j => c < x j).card = (univ.filter fun j => c < y j).card := by
  let V : Set ℂ := {z | c < z.re} ∩ Metric.ball 0 2
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have nx {x : Fin s → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (i) : ‖cx x i‖ ≤ 1 := by
    rw [cx, Complex.norm_real, Real.norm_of_nonneg (hx i).1]
    exact (hx i).2
  have key := same_count (nx hx) (nx hy) hV fun t ht z hz h0 => by
    have h1 : z ∈ closure V := frontier_subset_closure hz
    have h2 : z ∉ V := by rw [hV.frontier_eq] at hz; exact hz.2
    have h3 : ‖z‖ ≤ 2 := by
      have := closure_mono (Set.inter_subset_right : V ⊆ _) h1
      simpa using Metric.closure_ball_subset_closedBall this
    have h4 : c ≤ z.re := by
      have := closure_mono (Set.inter_subset_left : V ⊆ _) h1
      have sub : {z : ℂ | c < z.re} ⊆ {z : ℂ | c ≤ z.re} := by
        intro w hw
        simp only [Set.mem_ofPred_eq] at hw ⊢
        exact hw.le
      exact closure_minimal sub (isClosed_le continuous_const Complex.continuous_re) this
    have h5 (j) : r ≤ ‖z - cx x j‖ := by
      by_cases h : ‖z‖ < 2
      · have : z.re = c := le_antisymm (not_lt.mp fun k => h2 ⟨k, by simpa using h⟩) h4
        refine (hc j).trans ?_
        have e : c - x j = (z - cx x j).re := by simp [cx, this]
        rw [e]
        exact Complex.abs_re_le_norm _
      · have := norm_sub_norm_le z (cx x j)
        have := nx hx j
        linarith [not_lt.mp h]
    have h6 : r^s ≤ ‖pr (cx x) z‖ := by
      rw [pr, norm_prod]
      calc r^s = ∏ _j : Fin s, r := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => r0.le) fun j _ => h5 j
    have h7 : pr (cx x) z = t * (pr (cx x) z - pr (cx y) z) := by linear_combination h0
    have h8 : ‖pr (cx x) z‖ ≤ ‖pr (cx x) z - pr (cx y) z‖ := by
      conv_lhs => rw [h7]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact absurd (h6.trans h8) (not_le.mpr (H z h3))
  have cn {x : Fin s → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
      cnt V (cx x) = (univ.filter fun j => c < x j).card := by
    unfold cnt
    congr 1
    ext i
    have : ‖cx x i‖ < 2 := lt_of_le_of_lt (nx hx i) one_lt_two
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, Set.mem_inter_iff,
      Set.mem_ofPred_eq, mem_ball_zero_iff, this, and_true]
    simp [cx]
  rw [← cn hx, ← cn hy, key]

/-- A place away from finitely many numbers, near one of them. -/
theorem exists_away (x : Fin s → ℝ) (i : Fin s) {r : ℝ} (r0 : 0 < r) {q : ℝ} (hq : |q| = 1) :
    ∃ u : ℝ, 0 < u ∧ u < 2*s*r ∧ ∀ j, r ≤ |x i + q*u - x j| := by
  by_contra! H
  -- candidates r(2k+1)
  have cand (k : Fin s) : ∃ j, |x i + q*(r*(2*k+1)) - x j| < r := by
    refine H _ (by positivity) ?_
    have : (k:ℝ) + 1 ≤ s := by exact_mod_cast k.2
    nlinarith
  choose f hf using cand
  have inj : Function.Injective f := by
    intro k l h
    by_contra ne
    have h1 := hf k
    have h2 := hf l
    rw [← h] at h2
    have h3 : |q * (r*(2*((k:ℝ)-l)))| < 2*r := by
      have : q * (r*(2*((k:ℝ)-l))) = (x i + q*(r*(2*k+1)) - x (f k)) -
          (x i + q*(r*(2*l+1)) - x (f k)) := by ring
      rw [this]
      refine (abs_sub _ _).trans_lt ?_
      linarith
    rw [abs_mul, hq, one_mul, abs_mul, abs_of_pos r0, abs_mul, abs_of_pos two_pos] at h3
    have h4 : (1:ℝ) ≤ |(k:ℝ)-l| := by
      have : (1:ℤ) ≤ |(k:ℤ)-l| := by
        rw [← Int.sub_nonneg]
        have : (k:ℤ) - l ≠ 0 := fun h => ne (Fin.ext (by omega))
        have := abs_pos.mpr this
        omega
      exact_mod_cast this
    nlinarith
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp inj) i
  have := hf k
  rw [hk, add_sub_cancel_left, abs_mul, hq, one_mul, abs_of_pos (by positivity)] at this
  have : (0:ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

theorem sorted_close {x y : Fin s → ℝ} (mx : Monotone x) (my : Monotone y)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (H : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖pr (cx x) z - pr (cx y) z‖ < r^s) (i : Fin s) :
    |x i - y i| ≤ 2*s*r := by
  by_contra! h
  have above {x y : Fin s → ℝ} (mx : Monotone x) (my : Monotone y) {c : ℝ} (h1 : x i < c)
      (h2 : c < y i) :
      (univ.filter fun j => c < x j).card < (univ.filter fun j => c < y j).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun e => ?_⟩)
    · have hj := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans_le (my ?_)⟩
      by_contra! k
      exact absurd (mx k.le) (not_le.mpr (h1.trans hj))
    · have : i ∈ univ.filter fun j => c < x j := by
        rw [e]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      exact absurd (Finset.mem_filter.mp this).2 (not_lt.mpr h1.le)
  rcases le_total (x i) (y i) with le | le
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)] at h
    obtain ⟨u, u0, u1, hu⟩ := exists_away x i r0 (q := 1) (by simp)
    have := cut_count hx hy r0 r1 H hu
    exact absurd this (above mx my (by linarith) (by linarith)).ne
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at h
    obtain ⟨u, u0, u1, hu⟩ := exists_away x i r0 (q := -1) (by simp)
    have := cut_count hx hy r0 r1 H hu
    exact absurd this (above my mx (by linarith) (by linarith)).ne'

/-- Numbers with close products can be matched. -/
theorem match_close {x y : Fin s → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (H : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖pr (cx x) z - pr (cx y) z‖ < r^s) :
    ∃ σ : Equiv.Perm (Fin s), ∀ i, |x i - y (σ i)| ≤ 2*s*r := by
  have re (x : Fin s → ℝ) (σ : Equiv.Perm (Fin s)) (z) : pr (cx (x ∘ σ)) z = pr (cx x) z :=
    Equiv.prod_comp σ fun i => z - cx x i
  have := sorted_close (Tuple.monotone_sort x) (Tuple.monotone_sort y) (fun i => hx _)
    (fun i => hy _) r0 r1 (fun z hz => by rw [re, re]; exact H z hz)
  refine ⟨(Tuple.sort x).symm.trans (Tuple.sort y), fun i => ?_⟩
  simpa using this ((Tuple.sort x).symm i)

variable {ι : Type*}

/-- The elementary symmetric polynomial of degree j in the entries in B. -/
def esymm (B : Finset ι) (j : ℕ) (p : ι → ℝ) : ℝ := ∑ t ∈ B.powersetCard j, ∏ i ∈ t, p i

theorem prod_expand (B : Finset ι) (p : ι → ℝ) (z : ℂ) :
    ∏ i ∈ B, (z - (p i : ℂ)) = ∑ j ∈ range (B.card + 1), (-1)^j * z^(B.card - j) * (esymm B j p : ℂ) := by
  have : ∏ i ∈ B, (z - (p i : ℂ)) = ∏ i ∈ B, (-(p i : ℂ) + z) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [this, Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := range (B.card + 1)) fun t ht => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp ht)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.powersetCard_eq_filter]
  rw [esymm, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨tB, ct⟩ := Finset.mem_powersetCard.mp ht
  rw [Finset.prod_const, Finset.card_sdiff_of_subset tB, ct, Finset.prod_neg, ct, Complex.ofReal_prod]
  ring

theorem prod_close (B : Finset ι) {p q : ι → ℝ} {η : ℝ} (hη : 0 < η)
    (h : ∀ j, 1 ≤ j → j ≤ B.card → |esymm B j p - esymm B j q| ≤ η) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖∏ i ∈ B, (z - (p i : ℂ)) - ∏ i ∈ B, (z - (q i : ℂ))‖ < 2^B.card * η := by
  rw [prod_expand, prod_expand, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have z0 : (-1:ℂ)^0 * z^(B.card - 0) * (esymm B 0 p : ℂ) - (-1)^0 * z^(B.card - 0) * (esymm B 0 q : ℂ) = 0 := by
    simp [esymm]
  rw [z0, add_zero]
  have b (j) (hj : j ∈ range B.card) : ‖(-1:ℂ)^(j+1) * z^(B.card - (j+1)) * (esymm B (j+1) p : ℂ) -
      (-1)^(j+1) * z^(B.card - (j+1)) * (esymm B (j+1) q : ℂ)‖ ≤ 2^(B.card - 1 - j) * η := by
    have hj := Finset.mem_range.mp hj
    rw [← mul_sub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      ← Complex.ofReal_sub, Complex.norm_real]
    refine mul_le_mul ?_ (h (j+1) (by omega) (by omega)) (norm_nonneg _) (by positivity)
    rw [show B.card - (j+1) = B.card - 1 - j by omega]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum b).trans_lt ?_)
  rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => (2:ℝ)^j) B.card]
  refine mul_lt_mul_of_pos_right ?_ hη
  rw [geom_sum_eq (by norm_num)]
  norm_num

theorem block_close_pos (B : Finset ι) {b : ℕ} (hb : 0 < b) (hB : B.card ≤ b) {p q : ι → ℝ}
    (hp : ∀ i ∈ B, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i ∈ B, q i ∈ Set.Icc (0:ℝ) 1) {η : ℝ} (hη : 0 < η)
    (h : ∀ j, 1 ≤ j → j ≤ B.card → |esymm B j p - esymm B j q| ≤ η) :
    ∃ σ : Equiv.Perm B, ∀ i : B, |p i - q (σ i)| ≤ 4*b*η^(1/(b:ℝ)) := by
  set r := 2*η^(1/(b:ℝ)) with hr
  have r0 : 0 < r := by positivity
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have rb : r^b = 2^b*η := by
    rw [hr, mul_pow, ← Real.rpow_natCast (η^(1/(b:ℝ))), ← Real.rpow_mul hη.le,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  by_cases r1 : r ≤ 1
  swap
  · refine ⟨1, fun i => ?_⟩
    have h1 := hp i i.2
    have h2 := hq i i.2
    have : |p i - q i| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine this.trans ?_
    push Not at r1
    nlinarith
  let e : Fin B.card ≃ B := B.equivFin.symm
  have pe (p : ι → ℝ) (z : ℂ) : pr (cx fun j => p (e j)) z = ∏ i ∈ B, (z - (p i : ℂ)) := by
    rw [← Finset.prod_coe_sort]
    exact Equiv.prod_comp e fun i : B => z - (p i : ℂ)
  obtain ⟨σ, hσ⟩ := match_close (x := fun j => p (e j)) (y := fun j => q (e j))
    (fun j => hp _ (e j).2) (fun j => hq _ (e j).2) r0 r1 fun z hz => by
      rw [pe, pe]
      refine (prod_close B hη h hz).trans_le ?_
      calc 2^B.card*η ≤ 2^b*η :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hB) hη.le
        _ = r^b := rb.symm
        _ ≤ r^B.card := pow_le_pow_of_le_one r0.le r1 hB
  refine ⟨(e.symm.trans σ).trans e, fun i => ?_⟩
  have := hσ (e.symm i)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  have : (B.card:ℝ) ≤ b := by exact_mod_cast hB
  nlinarith

/-- Lemma on roots for one block. -/
theorem block_close (B : Finset ι) {b : ℕ} (hb : 0 < b) (hB : B.card ≤ b) {p q : ι → ℝ}
    (hp : ∀ i ∈ B, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i ∈ B, q i ∈ Set.Icc (0:ℝ) 1) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ j, 1 ≤ j → j ≤ B.card → |esymm B j p - esymm B j q| ≤ η) :
    ∃ σ : Equiv.Perm B, ∀ i : B, |p i - q (σ i)| ≤ 4*b*η^(1/(b:ℝ)) := by
  by_contra! H
  choose i hi using H
  have cont : Filter.Tendsto (fun x : ℝ => 4*b*x^(1/(b:ℝ))) (nhdsWithin η (Set.Ioi η))
      (nhds (4*b*η^(1/(b:ℝ)))) :=
    ((Real.continuous_rpow_const (by positivity)).const_mul (4*(b:ℝ))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have ev : ∀ᶠ x in nhdsWithin η (Set.Ioi η), ∀ σ, 4*b*x^(1/(b:ℝ)) < |p (i σ) - q (σ (i σ))| :=
    Filter.eventually_all.mpr fun σ => cont.eventually (gt_mem_nhds (hi σ))
  obtain ⟨x, hx, hx'⟩ := (ev.and self_mem_nhdsWithin).exists
  have hx' : η < x := hx'
  obtain ⟨σ, hσ⟩ := block_close_pos B hb hB hp hq (hη.trans_lt hx')
    fun j h1 h2 => (h j h1 h2).trans hx'.le
  exact absurd (hσ (i σ)) (not_le.mpr (hx σ))

end LostStable
