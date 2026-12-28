module

public import Review.NearFair.Compressible.SmallBall

@[expose] public section

/-!
# The net-point estimates in Lemma 4.2

Both classes are defined by the actual coordinate threshold and tail norm.
The class-II proof uses the closed Rogozin estimate, so it introduces no
Berry--Esseen or other analytic premise.
-/

namespace NearFair.Compressible

open Finset Tikhomirov TailSmallBall

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restrictTo (S : Finset ι) (y : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S then y i else 0

def largeCoords (K ν : ℝ) (y : ι → ℝ) : Finset ι :=
  univ.filter fun i => 46 * K * ν ≤ |y i|

def ClassI (K ν : ℝ) (y : ι → ℝ) : Prop :=
  3 ≤ (largeCoords K ν y).card

def ClassII (K κ ν : ℝ) (y : ι → ℝ) : Prop :=
  (largeCoords K ν y).card ≤ 2 ∧ κ ≤ l2norm (restrictTo (largeCoords K ν y)ᶜ y)

omit [DecidableEq ι] in
theorem abs_coord_le_l2norm (y : ι → ℝ) (i : ι) : |y i| ≤ l2norm y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i)

theorem l2norm_restrict_le (S : Finset ι) (y : ι → ℝ) :
    l2norm (restrictTo S y) ≤ l2norm y := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp [restrictTo, hi]
  · simp only [restrictTo, ite_eq_right hi, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

omit [Fintype ι] in
theorem restrictTo_sub (S : Finset ι) (y y' : ι → ℝ) :
    restrictTo S (y - y') = restrictTo S y - restrictTo S y' := by
  funext i
  by_cases hi : i ∈ S <;> simp [restrictTo, hi]

theorem signLevy_le_restrict {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : ι → ℝ) (S : Finset ι) (t : ℝ) :
    signLevy p y t ≤ signLevy p (restrictTo S y) t := by
  have hf : bsum (restrictTo S y) = fun v : ι → Bool => ∑ i ∈ S, bit (v i) * y i := by
    funext v
    simp [bsum, restrictTo, mul_ite, sum_ite_mem]
  rw [signLevy_eq_bernLevy, signLevy_eq_bernLevy]
  simpa only [bernLevy, hf] using bernLevy_le_levy_sum_subset hp0 hp1 y (t / 2) S

theorem nearFair_numeric_bounds {p : ℝ} (hp0 : (99 : ℝ) / 200 ≤ p)
    (hp1 : p ≤ (101 : ℝ) / 200) :
    (1 / 4 : ℝ) ≤ 3 * (max p (1 - p)) ^ 3 ∧
      3 * (max p (1 - p)) ^ 3 < (483 : ℝ) / 1250 ∧
      (483 : ℝ) / 1250 ≤ max p (1 - p) := by
  have hhalf : (1 : ℝ) / 2 ≤ max p (1 - p) := by
    have h1 := le_max_left p (1 - p)
    have h2 := le_max_right p (1 - p)
    linarith
  have hupper : max p (1 - p) ≤ (101 : ℝ) / 200 := max_le hp1 (by linarith)
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 3
  have hhi := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ max p (1 - p)) hupper 3
  constructor
  · norm_num at hlo
    linarith
  · constructor
    · norm_num at hhi
      linarith
    · linarith

theorem classI_net_point {p K ν : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (hν : 0 < ν) (y y' : ι → ℝ)
    (hd : l2norm (y - y') ≤ 2 * ν) (hy : ClassI K ν y) :
    signLevy p y' (22 * K * ν) ≤ 3 * (max p (1 - p)) ^ 3 := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hy
  apply signLevy_le_of_three_large hp0 hp1 (le_max_left _ _) (le_max_right _ _) y' S hcard
  intro i hi
  have hlarge : 46 * K * ν ≤ |y i| := (mem_filter.mp (hS hi)).2
  have hclose : |y i - y' i| ≤ 2 * ν := (abs_coord_le_l2norm (y - y') i).trans hd
  have htri := abs_add_le (y i - y' i) (y' i)
  rw [sub_add_cancel] at htri
  have hKν : ν ≤ K * ν := by simpa using mul_le_mul_of_nonneg_right hK hν.le
  nlinarith

theorem classII_net_point {p K κ ν : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hν : ν = κ / (4000 * K))
    (y y' : ι → ℝ) (hd : l2norm (y - y') ≤ 2 * ν) (hy : ClassII K κ ν y) :
    signLevy p y' (22 * K * ν) ≤ 1 / 4 := by
  have hK0 : 0 < K := by linarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hKν : ν ≤ K * ν := by simpa using mul_le_mul_of_nonneg_right hK hν0.le
  let S := (largeCoords K ν y)ᶜ
  let w := restrictTo S y'
  have hw : ∀ i, |w i| ≤ 48 * K * ν := by
    intro i
    by_cases hi : i ∈ S
    · have hnot : i ∉ largeCoords K ν y := mem_compl.mp hi
      have hsmall : |y i| < 46 * K * ν := by simpa [largeCoords] using hnot
      have hclose : |y i - y' i| ≤ 2 * ν := (abs_coord_le_l2norm (y - y') i).trans hd
      have htri := abs_sub (y i) (y i - y' i)
      rw [sub_sub_cancel] at htri
      dsimp [w]
      rw [restrictTo, ite_eq_left hi]
      nlinarith
    · simp only [w, restrictTo, ite_eq_right hi, abs_zero]
      positivity
  have hnorm : κ - 2 * ν ≤ l2norm w := by
    have hdiff : l2norm (restrictTo S y - restrictTo S y') ≤ 2 * ν := by
      rw [← restrictTo_sub]
      exact (l2norm_restrict_le S (y - y')).trans hd
    have habs := Tikhomirov.Compressible.abs_l2norm_sub_le (restrictTo S y) (restrictTo S y')
    have hlow := (abs_le.mp (habs.trans hdiff)).2
    have hy' : κ ≤ l2norm (restrictTo S y) := hy.2
    dsimp [w]
    linarith
  exact (signLevy_le_restrict (by linarith) (by linarith) y' S (22 * K * ν)).trans
    (classII_tail_le_quarter hp0 hp1 hK hκ hν w hw hnorm)

/-- The first bound of Lemma 4.2, for the actual coordinate-defined classes. -/
theorem classI_or_II_net_point {p K κ ν : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hν : ν = κ / (4000 * K))
    (y y' : ι → ℝ) (hd : l2norm (y - y') ≤ 2 * ν)
    (hy : ClassI K ν y ∨ ClassII K κ ν y) :
    signLevy p y' (22 * K * ν) ≤ 3 * (max p (1 - p)) ^ 3 := by
  have hν0 : 0 < ν := by
    rw [hν]
    have : 0 < K := by linarith
    positivity
  rcases hy with hI | hII
  · exact classI_net_point (by linarith) (by linarith) hK hν0 y y' hd hI
  · exact (classII_net_point hp0 hp1 hK hκ hν y y' hd hII).trans
      (nearFair_numeric_bounds hp0 hp1).1

/-- The coarse bound of Lemma 4.2 for every net point near a unit vector.
This direct large-coordinate/tail split does not need the nearly-two-sparse
classification or a special choice of its largest coordinate. -/
theorem unit_net_point {p K κ ν : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hν : ν = κ / (4000 * K))
    (y y' : ι → ℝ) (hy : l2norm y = 1) (hd : l2norm (y - y') ≤ 2 * ν) :
    signLevy p y' (22 * K * ν) ≤ max p (1 - p) := by
  have hK0 : 0 < K := by linarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  by_cases hlarge : ∃ i, 22 * K * ν < |y' i|
  · obtain ⟨i, hi⟩ := hlarge
    exact signLevy_le_of_one_large (by linarith) (by linarith)
      (le_max_left _ _) (le_max_right _ _) y' i hi
  · push Not at hlarge
    have hbound : ∀ i, |y' i| ≤ 48 * K * ν := by
      intro i
      have hi := hlarge i
      nlinarith [mul_pos hK0 hν0]
    have hnorm : κ - 2 * ν ≤ l2norm y' := by
      have habs := (Tikhomirov.Compressible.abs_l2norm_sub_le y y').trans hd
      rw [hy] at habs
      have hdiff := (abs_le.mp habs).2
      linarith
    exact (classII_tail_le_quarter hp0 hp1 hK hκ hν y' hbound hnorm).trans
      ((nearFair_numeric_bounds hp0 hp1).1.trans (nearFair_numeric_bounds hp0 hp1).2.1.le |>.trans
        (nearFair_numeric_bounds hp0 hp1).2.2)

end

end NearFair.Compressible
