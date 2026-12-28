module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paper 2, the common invariant set in Lemma 24.6

Replacing two entries by their geometric mean bounds the change under
each multiplier. One empty interval in the powered weights then supplies
a common invariant set. The alphabet may include letters of weight zero.
-/

noncomputable section
namespace FiniteMath.LawLemmas
open Finset

section

variable {ι α : Type*} {I : Finset ι} {a b : ι}

/-- Ordinary AM–GM when the product is already presented as a power. -/
private theorem card_mul_le_sum_of_prod_eq_pow (hI : I.Nonempty) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) {p : ℝ} (hp : 0 ≤ p) (hprod : ∏ i ∈ I, w i = p ^ I.card) :
    (I.card : ℝ) * p ≤ ∑ i ∈ I, w i := by
  have hn := card_pos.mpr hI
  have hpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hn
  have h := Real.geom_mean_le_arith_mean I (fun _ => 1) w (fun _ _ => zero_le_one)
    (by simpa using hpos) hw
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, hprod,
    Real.pow_rpow_inv_natCast hp hn.ne'] at h
  exact (le_div_iff₀' hpos).mp h

/-- The AM–GM deficit controls the squared difference between any two
square roots of the powered entries. -/
theorem sq_sqrt_sub_le_amgm_deficit (ha : a ∈ I) (hb : b ∈ I) (u : ι → ℝ)
    (hu : ∀ i ∈ I, 0 ≤ u i) :
    (Real.sqrt (u a ^ I.card) - Real.sqrt (u b ^ I.card)) ^ 2 ≤
      (∑ i ∈ I, u i ^ I.card) - (I.card : ℝ) * ∏ i ∈ I, u i := by
  classical
  let w (i : ι) := u i ^ I.card
  have hw : ∀ i ∈ I, 0 ≤ w i := fun i hi => pow_nonneg (hu i hi) _
  have hp := prod_nonneg hu
  have hprod : ∏ i ∈ I, w i = (∏ i ∈ I, u i) ^ I.card := prod_pow I I.card u
  change (Real.sqrt (w a) - Real.sqrt (w b)) ^ 2 ≤
    (∑ i ∈ I, w i) - (I.card : ℝ) * ∏ i ∈ I, u i
  by_cases hba : b = a
  · subst b
    rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sub_nonneg.mpr (card_mul_le_sum_of_prod_eq_pow ⟨a, ha⟩ w hw hp hprod)
  -- Replace the two entries by copies of their geometric mean.
  have hb' : b ∈ I \ {a} := mem_sdiff.mpr ⟨hb, by simp [hba]⟩
  let m := Real.sqrt (w a) * Real.sqrt (w b)
  let v := Function.update (Function.update w b m) a m
  have hm : 0 ≤ m := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hv : ∀ i ∈ I, 0 ≤ v i := by
    intro i hi
    by_cases hia : i = a
    · simpa [v, hia] using hm
    by_cases hib : i = b
    · simpa [v, hia, hib, hba] using hm
    simpa [v, hia, hib] using hw i hi
  have hvprod : ∏ i ∈ I, v i = (∏ i ∈ I, u i) ^ I.card := by
    unfold v
    rw [prod_update_of_mem ha, prod_update_of_mem hb', ← hprod,
      prod_eq_mul_prod_sdiff_singleton_of_mem ha w,
      prod_eq_mul_prod_sdiff_singleton_of_mem hb' w, ← mul_assoc, ← sq]
    unfold m
    rw [mul_pow, Real.sq_sqrt (hw a ha), Real.sq_sqrt (hw b hb), mul_assoc]
  have hvsum : ∑ i ∈ I, v i = (∑ i ∈ I, w i) - (Real.sqrt (w a) - Real.sqrt (w b)) ^ 2 := by
    unfold v
    rw [sum_update_of_mem ha, sum_update_of_mem hb',
      sum_eq_add_sum_sdiff_singleton_of_mem ha w,
      sum_eq_add_sum_sdiff_singleton_of_mem hb' w,
      sub_sq, Real.sq_sqrt (hw a ha), Real.sq_sqrt (hw b hb)]
    unfold m
    ring
  rw [le_sub_comm, ← hvsum]
  exact card_mul_le_sum_of_prod_eq_pow ⟨a, ha⟩ v hv hp hvprod

/-- Sum the two-coordinate estimate on any finite common domain on which
each column has the same moment of order `I.card`. -/
theorem sum_sq_sqrt_sub_le_amgm_deficit (ha : a ∈ I) (hb : b ∈ I)
    (X : Finset α) (u : ι → α → ℝ) (hu : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ u i x)
    {c : ℝ} (hc : ∀ i ∈ I, ∑ x ∈ X, u i x ^ I.card = c) :
    ∑ x ∈ X, (Real.sqrt (u a x ^ I.card) - Real.sqrt (u b x ^ I.card)) ^ 2 ≤
      (I.card : ℝ) * (c - ∑ x ∈ X, ∏ i ∈ I, u i x) := by
  calc
    _ ≤ ∑ x ∈ X, ((∑ i ∈ I, u i x ^ I.card) - (I.card : ℝ) * ∏ i ∈ I, u i x) :=
      sum_le_sum fun x hx => sq_sqrt_sub_le_amgm_deficit ha hb (fun i => u i x)
        (fun i hi => hu i hi x hx)
    _ = _ := by
      rw [sum_sub_distrib, sum_comm, sum_congr rfl hc, sum_const, nsmul_eq_mul,
        ← mul_sum, mul_sub]

/-- For a finitely supported law, each nonzero multiplier preserves the
moment on the union of the inverse images of the support. This is the
anchor estimate with `s = I.card` and `r = g b`. -/
theorem sum_sq_rpow_sub_mul_le_amgm_deficit [GroupWithZero α] [DecidableEq α]
    (ha : a ∈ I) (hb : b ∈ I) (g : ι → α) (hg : ∀ i ∈ I, g i ≠ 0)
    (hanchor : g a = 1) (A : Finset α) (μ : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ A → μ x = 0) :
    let X := I.biUnion fun i => A.image ((g i)⁻¹ * ·)
    let f := fun x => μ x ^ ((I.card : ℝ) / 2)
    ∑ x ∈ X, (f x - f (g b * x)) ^ 2 ≤
      (I.card : ℝ) * ((∑ y ∈ A, μ y ^ I.card) - ∑ x ∈ X, ∏ i ∈ I, μ (g i * x)) := by
  intro X f
  have hc (i : ι) (hi : i ∈ I) :
      ∑ x ∈ X, μ (g i * x) ^ I.card = ∑ y ∈ A, μ y ^ I.card := by
    have hsub : A ⊆ X.image (g i * ·) := by
      intro y hy
      refine mem_image.mpr ⟨(g i)⁻¹ * y, ?_, mul_inv_cancel_left₀ (hg i hi) y⟩
      exact mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hy⟩
    calc
      _ = ∑ y ∈ X.image (g i * ·), μ y ^ I.card :=
        (sum_image (mul_right_injective₀ (hg i hi)).injOn).symm
      _ = _ := by
        refine (sum_subset hsub ?_).symm
        intro y _ hy
        rw [hsupp y hy, zero_pow (card_pos.mpr ⟨a, ha⟩).ne']
  have hf (x : α) : Real.sqrt (μ x ^ I.card) = f x := by
    unfold f
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (hμ x), ← mul_div_assoc, mul_one]
  have h := sum_sq_sqrt_sub_le_amgm_deficit ha hb X (fun i x => μ (g i * x))
    (fun _ _ _ _ => hμ _) hc
  simpa only [hanchor, one_mul, hf] using h

end

section

variable {α : Type*} [GroupWithZero α] [DecidableEq α]

/-- A sufficiently large moment away from zero gives a starting point
whose powered weight exceeds all `A.card` thresholds. -/
theorem exists_nonzero_card_mul_lt_rpow (A : Finset α) (μ : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ A → μ x = 0)
    (j : ℕ) {t : ℝ} (ht : 0 < t)
    (hmoment : (A.card : ℝ) ^ 3 * t ^ 2 < (∑ y ∈ A, μ y ^ (j + 1)) - μ 0 ^ (j + 1)) :
    let f := fun x => μ x ^ (((j + 1 : ℕ) : ℝ) / 2)
    ∃ x₀, x₀ ≠ 0 ∧ (A.card : ℝ) * t < f x₀ := by
  intro f
  have hsum : ∑ _y ∈ A.erase 0, ((A.card : ℝ) * t) ^ 2 <
      ∑ y ∈ A.erase 0, μ y ^ (j + 1) := by
    calc
      _ = ((A.erase 0).card : ℝ) * ((A.card : ℝ) * t) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * ((A.card : ℝ) * t) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (sq_nonneg _)
      _ = (A.card : ℝ) ^ 3 * t ^ 2 := by ring
      _ < _ := hmoment
      _ = _ := by
        by_cases h0 : (0 : α) ∈ A
        · exact (sum_erase_eq_sub (f := fun y => μ y ^ (j + 1)) h0).symm
        · rw [erase_eq_of_notMem h0, hsupp 0 h0, zero_pow (Nat.succ_ne_zero _), sub_zero]
  obtain ⟨x, hx, hweight⟩ := exists_lt_of_sum_lt hsum
  refine ⟨x, ne_of_mem_erase hx, ?_⟩
  have h := (Real.lt_sqrt (mul_nonneg (Nat.cast_nonneg A.card) ht.le)).mpr hweight
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (hμ x), ← mul_div_assoc, mul_one] at h
  exact h

/-- A small anchored deficit bounds the change in powered weight at every
point of the ambient group with zero, including points outside `A`. -/
theorem abs_rpow_mul_sub_le_of_deficit (A : Finset α) (μ : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ A → μ x = 0)
    (j : ℕ) {t : ℝ} (ht : 0 < t)
    (g : Fin (j + 1) → α) (hg : ∀ i, g i ≠ 0) (hanchor : g 0 = 1)
    (hdef : ((j + 1 : ℕ) : ℝ) *
      ((∑ y ∈ A, μ y ^ (j + 1)) - ∑ x ∈ A, ∏ i, μ (g i * x)) ≤ t ^ 2) :
    let f := fun x => μ x ^ (((j + 1 : ℕ) : ℝ) / 2)
    ∀ i x, |f (g i * x) - f x| ≤ t := by
  intro f
  let X := univ.biUnion fun i => A.image ((g i)⁻¹ * ·)
  have hmem (i : Fin (j + 1)) {x : α} (hx : g i * x ∈ A) : x ∈ X :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨_, hx, inv_mul_cancel_left₀ (hg i) x⟩⟩
  have hsub : A ⊆ X := fun x hx => hmem 0 (by simpa only [hanchor, one_mul] using hx)
  -- The identity factor kills the product on X outside A.
  have hprod : ∑ x ∈ X, ∏ i, μ (g i * x) = ∑ x ∈ A, ∏ i, μ (g i * x) := by
    refine (sum_subset hsub ?_).symm
    intro x _ hx
    exact prod_eq_zero (mem_univ 0) (by rw [hanchor, one_mul, hsupp x hx])
  intro i x
  by_cases hx : x ∈ X
  · have hsum : ∑ y ∈ X, (f y - f (g i * y)) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) *
        ((∑ y ∈ A, μ y ^ (j + 1)) - ∑ y ∈ X, ∏ k, μ (g k * y)) := by
      simpa only [card_univ, Fintype.card_fin] using
        sum_sq_rpow_sub_mul_le_amgm_deficit (mem_univ 0) (mem_univ i)
          g (fun k _ => hg k) hanchor A μ hμ hsupp
    rw [hprod] at hsum
    rw [abs_sub_comm, ← abs_of_pos ht, ← sq_le_sq]
    exact (single_le_sum (fun y _ => sq_nonneg (f y - f (g i * y))) hx).trans
      (hsum.trans hdef)
  · have hzero (y : α) (hy : y ∉ A) : f y = 0 := by
      unfold f
      rw [hsupp y hy, Real.zero_rpow (by positivity)]
    rw [hzero _ (fun hy => hx (hmem i hy)), hzero x (fun hy => hx (hsub hy)),
      sub_self, abs_zero]
    exact ht.le

end

section

variable {α : Type*}

private theorem strip_endpoint_le {i j : ℕ} (hij : i < j) {t : ℝ} (ht : 0 < t) :
    ((i : ℝ) + 1) * t ≤ (j : ℝ) * t := by
  rw [← Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ht.le

/-- Some strip `(i t, (i + 1) t]` contains no value of `f` on `A`.
Otherwise the strips give `A.card` distinct letters besides `x₀`. -/
private theorem exists_empty_strip [DecidableEq α] (A : Finset α) (f : α → ℝ)
    {t : ℝ} (ht : 0 < t) {x₀ : α} (hx₀ : x₀ ∈ A) (hhigh : (A.card : ℝ) * t < f x₀) :
    ∃ i : Fin A.card, ∀ x ∈ A, (i.val : ℝ) * t < f x → ((i.val : ℝ) + 1) * t < f x := by
  by_contra! h
  choose z hz hlo hhi using h
  have hmono : StrictMono (fun i => f (z i)) := by
    intro i j hij
    exact ((hhi i).trans (strip_endpoint_le (show i.val < j.val from hij) ht)).trans_lt (hlo j)
  have hmap : Set.MapsTo z (univ : Finset (Fin A.card)) (A.erase x₀) := by
    intro i _
    have hlt := ((hhi i).trans (strip_endpoint_le i.isLt ht)).trans_lt hhigh
    exact mem_erase.mpr ⟨fun heq => hlt.ne (congrArg f heq), hz i⟩
  have hinj : Function.Injective z := fun _ _ heq => hmono.injective (congrArg f heq)
  have hle := card_le_card_of_injOn z hmap hinj.injOn
  rw [Finset.card_fin] at hle
  exact (card_erase_lt_of_mem hx₀).not_ge hle

/-- All the multipliers satisfying the same uniform error bound preserve one
common nonempty finite subset of the nonzero letters. -/
theorem exists_invariant_letters [GroupWithZero α] [DecidableEq α]
    (A : Finset α) (f : α → ℝ) (hsupp : ∀ x, x ∉ A → f x = 0)
    {t : ℝ} (ht : 0 < t) {x₀ : α} (hx₀ : x₀ ≠ 0) (hhigh : (A.card : ℝ) * t < f x₀) :
    ∃ U : Finset α, U.Nonempty ∧ U ⊆ A ∧ 0 ∉ U ∧
      ∀ r : α, r ≠ 0 → (∀ x, |f (r * x) - f x| ≤ t) → U.image (r * ·) = U := by
  have hmem {x : α} (hpos : 0 < f x) : x ∈ A := by
    by_contra h
    exact hpos.ne' (hsupp x h)
  have hxA := hmem ((mul_nonneg (Nat.cast_nonneg _) ht.le).trans_lt hhigh)
  obtain ⟨i, hgap⟩ := exists_empty_strip A f ht hxA hhigh
  let U := A.filter fun x => x ≠ 0 ∧ ((i.val : ℝ) + 1) * t < f x
  have hxU : x₀ ∈ U :=
    mem_filter.mpr ⟨hxA, hx₀, (strip_endpoint_le i.isLt ht).trans_lt hhigh⟩
  refine ⟨U, ⟨x₀, hxU⟩, filter_subset _ _, fun h => (mem_filter.mp h).2.1 rfl, ?_⟩
  intro r hr hmove
  apply eq_of_subset_of_card_le _ (card_image_of_injective U (mul_right_injective₀ hr)).ge
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨_, hxne, hxhi⟩ := mem_filter.mp hx
  have hdiff : f x - f (r * x) ≤ t := by
    apply (le_abs_self _).trans
    rw [abs_sub_comm]
    exact hmove x
  rw [add_mul, one_mul] at hxhi
  have hlo := lt_of_add_lt_add_right (hxhi.trans_le (sub_le_iff_le_add'.mp hdiff))
  have hyA := hmem ((mul_nonneg (Nat.cast_nonneg _) ht.le).trans_lt hlo)
  exact mem_filter.mpr ⟨hyA, mul_ne_zero hr hxne, hgap _ hyA hlo⟩

/-- A real multiplier permuting a nonempty finite set of nonzero letters
has absolute value one, by looking at a largest absolute value and its preimage. -/
theorem eq_one_or_eq_neg_one_of_image_mul_eq {U : Finset ℝ} (hU : U.Nonempty)
    (h0 : 0 ∉ U) {r : ℝ} (hr : U.image (r * ·) = U) : r = 1 ∨ r = -1 := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image U (fun x => |x|) hU
  have hpos : 0 < |x| := abs_pos.mpr (fun heq => h0 (heq ▸ hx))
  have hle : |r| ≤ 1 := by
    have hrx : r * x ∈ U := by
      rw [← hr]
      exact mem_image_of_mem _ hx
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [one_mul, ← abs_mul]
    exact hmax _ hrx
  have hge : 1 ≤ |r| := by
    have hx' : x ∈ U.image (r * ·) := by rwa [hr]
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hx'
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      1 * |x| = |r * y| := by rw [one_mul, hxy]
      _ ≤ |r| * |x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmax y hy) (abs_nonneg _)
  exact (abs_eq (zero_le_one' ℝ)).mp (le_antisymm hle hge)

end

/-- All nearly optimal labels of a given length permute a common nonempty set of nonzero letters. -/
theorem near_multipliers {α : Type*} [GroupWithZero α] [DecidableEq α]
    (A : Finset α) (μ : α → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ A → μ x = 0)
    (j : ℕ) (t : ℝ) (ht : 0 < t)
    (hmoment : (A.card : ℝ) ^ 3 * t ^ 2 < (∑ y ∈ A, μ y ^ (j + 1)) - μ 0 ^ (j + 1)) :
    ∃ U : Finset α, U.Nonempty ∧ U ⊆ A ∧ 0 ∉ U ∧
      ∀ g : Fin (j + 1) → α, (∀ i, g i ≠ 0) → g 0 = 1 →
        ((j + 1 : ℕ) : ℝ) *
          ((∑ y ∈ A, μ y ^ (j + 1)) - ∑ x ∈ A, ∏ i, μ (g i * x)) ≤ t ^ 2 →
        ∀ i, U.image (g i * ·) = U := by
  let f := fun x => μ x ^ (((j + 1 : ℕ) : ℝ) / 2)
  have hf (x : α) (hx : x ∉ A) : f x = 0 := by
    unfold f
    rw [hsupp x hx, Real.zero_rpow (by positivity)]
  obtain ⟨x₀, hne, hhigh⟩ := exists_nonzero_card_mul_lt_rpow A μ hμ hsupp j ht hmoment
  obtain ⟨U, hU, hsub, h0, hperm⟩ := exists_invariant_letters A f hf ht hne hhigh
  refine ⟨U, hU, hsub, h0, ?_⟩
  intro g hg hanchor hdef i
  exact hperm (g i) (hg i) (abs_rpow_mul_sub_le_of_deficit A μ hμ hsupp j ht g hg hanchor hdef i)

/-- For real letters every multiplier of a nearly optimal label is a sign. -/
theorem near_signs (A : Finset ℝ) (μ : ℝ → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ A → μ x = 0)
    (j : ℕ) (t : ℝ) (ht : 0 < t)
    (hmoment : (A.card : ℝ) ^ 3 * t ^ 2 < (∑ y ∈ A, μ y ^ (j + 1)) - μ 0 ^ (j + 1))
    (g : Fin (j + 1) → ℝ) (hg : ∀ i, g i ≠ 0) (hanchor : g 0 = 1)
    (hdef : ((j + 1 : ℕ) : ℝ) *
      ((∑ y ∈ A, μ y ^ (j + 1)) - ∑ x ∈ A, ∏ i, μ (g i * x)) ≤ t ^ 2) :
    ∀ i, g i = 1 ∨ g i = -1 := by
  obtain ⟨U, hU, _, h0, hperm⟩ := near_multipliers A μ hμ hsupp j t ht hmoment
  exact fun i => eq_one_or_eq_neg_one_of_image_mul_eq hU h0 (hperm g hg hanchor hdef i)

end FiniteMath.LawLemmas
