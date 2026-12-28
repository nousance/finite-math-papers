module

public import Review.LostNearProof.Near
public import Review.LostRandomProof.Grid

@[expose] public section

/-!
# A polynomial that vanishes on a full grid, and one that vanishes on part of it
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostRandom

variable {r : ℕ}

/-- The second derivatives of L²R at a zero of L. -/
theorem square_second (L R : Poly r) (z : Fin r → ℝ) (h : MvPolynomial.eval z L = 0) (i j : Fin r) :
    MvPolynomial.eval z (MvPolynomial.pderiv j (MvPolynomial.pderiv i (L^2*R))) =
      2 * MvPolynomial.eval z (MvPolynomial.pderiv i L) *
        MvPolynomial.eval z (MvPolynomial.pderiv j L) * MvPolynomial.eval z R := by
  simp only [pow_two, MvPolynomial.pderiv_mul, map_add, map_mul, h]
  ring

theorem square_first (L R : Poly r) (z : Fin r → ℝ) (h : MvPolynomial.eval z L = 0) (i : Fin r) :
    MvPolynomial.eval z (MvPolynomial.pderiv i (L^2*R)) = 0 := by
  simp only [pow_two, MvPolynomial.pderiv_mul, map_add, map_mul, h]
  ring

variable (α : Fin r → ℕ → ℝ) (κ : ℕ)

/-- The grid point with number q. -/
def spot (q : Fin r → ℕ) : Fin r → ℝ := fun i => α i (q i)

/-- The product of the first a i factors in each coordinate. -/
def stair (a : Fin r → ℕ) : Poly r :=
  ∏ i, ∏ j ∈ range (a i), (MvPolynomial.X i - MvPolynomial.C (α i j))

/-- The sum over the coordinates of the squared products over the grid values. -/
def full : Poly r := ∑ i, ∏ j ∈ range κ, (MvPolynomial.X i - MvPolynomial.C (α i j))^2

theorem factor_degree (i : Fin r) (c : ℝ) :
    (MvPolynomial.X i - MvPolynomial.C c : Poly r).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  simp

theorem stair_degree (a : Fin r → ℕ) : (stair α a).totalDegree ≤ ∑ i, a i := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => factor_degree i _).trans ?_
  simp

theorem full_degree : (full α κ).totalDegree ≤ 2*κ := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (MvPolynomial.totalDegree_pow _ 2).trans
    (Nat.mul_le_mul_left 2 (factor_degree i _))).trans ?_
  simp [mul_comm]

theorem stair_eval (a : Fin r → ℕ) (z : Fin r → ℝ) :
    MvPolynomial.eval z (stair α a) = ∏ i, ∏ j ∈ range (a i), (z i - α i j) := by
  simp [stair, map_prod]

theorem full_eval (z : Fin r → ℝ) :
    MvPolynomial.eval z (full α κ) = ∑ i, ∏ j ∈ range κ, (z i - α i j)^2 := by
  simp [full, map_prod]

theorem full_nonneg (z : Fin r → ℝ) : 0 ≤ MvPolynomial.eval z (full α κ) := by
  rw [full_eval]
  exact Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem full_zero (z : Fin r → ℝ) (h : MvPolynomial.eval z (full α κ) = 0) :
    ∃ q : Fin r → Fin κ, z = spot α fun i => q i := by
  rw [full_eval] at h
  have := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.prod_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
  have k (i) : ∃ j : Fin κ, z i = α i j := by
    obtain ⟨j, hj, e⟩ := Finset.prod_eq_zero_iff.mp (this i)
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e)⟩
  choose q hq using k
  exact ⟨q, funext hq⟩

/-- The other factors in coordinate i. -/
def others (q : Fin r → ℕ) (i : Fin r) : Poly r :=
  ∏ j ∈ (range κ).erase (q i), (MvPolynomial.X i - MvPolynomial.C (α i j))^2

def slope (q : Fin r → ℕ) (i : Fin r) : ℝ := 2 * MvPolynomial.eval (spot α q) (others α κ q i)

theorem slope_pos (hα : ∀ i, Function.Injective (α i)) (q : Fin r → ℕ) (i : Fin r) :
    0 < slope α κ q i := by
  refine mul_pos two_pos ?_
  simp only [others, map_prod, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, spot]
  refine Finset.prod_pos fun j hj => ?_
  have : α i (q i) - α i j ≠ 0 := sub_ne_zero.mpr fun e => (Finset.ne_of_mem_erase hj) (hα i e).symm
  positivity

theorem full_split (q : Fin r → ℕ) (hq : ∀ i, q i < κ) : full α κ =
    ∑ i, (MvPolynomial.X i - MvPolynomial.C (α i (q i)))^2 * others α κ q i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [others, Finset.mul_prod_erase _ (fun j => (MvPolynomial.X i - MvPolynomial.C (α i j) : Poly r)^2)
    (Finset.mem_range.mpr (hq i))]

theorem full_spot (q : Fin r → ℕ) (hq : ∀ i, q i < κ) :
    MvPolynomial.eval (spot α q) (full α κ) = 0 := by
  rw [full_split α κ q hq]
  simp [spot]

theorem full_first (q : Fin r → ℕ) (hq : ∀ i, q i < κ) (i : Fin r) :
    MvPolynomial.eval (spot α q) (MvPolynomial.pderiv i (full α κ)) = 0 := by
  rw [full_split α κ q hq, map_sum, map_sum]
  exact Finset.sum_eq_zero fun k _ => square_first _ _ _ (by simp [spot]) i

theorem full_second (q : Fin r → ℕ) (hq : ∀ i, q i < κ) (i j : Fin r) :
    MvPolynomial.eval (spot α q) (MvPolynomial.pderiv j (MvPolynomial.pderiv i (full α κ))) =
      if i = j then slope α κ q i else 0 := by
  rw [full_split α κ q hq, map_sum, map_sum, map_sum]
  have (k : Fin r) := square_second (MvPolynomial.X k - MvPolynomial.C (α k (q k)))
    (others α κ q k) (spot α q) (by simp [spot]) i j
  simp only [this, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, sub_zero]
  rw [Finset.sum_eq_single i]
  · by_cases c : i = j
    · subst c; simp [slope]
    · simp [c, Pi.single_apply, Ne.symm c]
  · intro k _ ne
    simp [Pi.single_apply, ne, Ne.symm ne]
  · simp

theorem full_bend (hα : ∀ i, Function.Injective (α i)) (q : Fin r → ℕ) (hq : ∀ i, q i < κ)
    (v : Fin r → ℝ) (hv : v ≠ 0) : 0 < bend (full α κ) (spot α q) v := by
  have : bend (full α κ) (spot α q) v = ∑ i, v i * v i * slope α κ q i := by
    simp only [bend, full_second α κ q hq, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  rw [this]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => mul_nonneg (mul_self_nonneg _) (slope_pos α κ hα q i).le)
    ⟨i, Finset.mem_univ i, mul_pos (mul_self_pos.mpr hi) (slope_pos α κ hα q i)⟩

/-- The numbers of the points that shall remain. -/
def inX (n : ℕ) (q : Fin r → ℕ) : Prop := ∑ i, q i + univ.sup q + 1 ≤ n

theorem inX_down {n : ℕ} {a q : Fin r → ℕ} (h : a ≤ q) (hq : inX n q) : inX n a := by
  have h1 : ∑ i, a i ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => h i
  have h2 : univ.sup a ≤ univ.sup q := Finset.sup_mono_fun fun i _ => h i
  unfold inX at *; omega

theorem inX_bound {n : ℕ} {q : Fin r → ℕ} (hq : inX n q) (i : Fin r) : 2 * q i + 1 ≤ n := by
  have h1 := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := q) (Finset.mem_univ i)
  unfold inX at hq; omega

theorem below (n : ℕ) : ∀ (k : ℕ) (q : Fin r → ℕ), ∑ i, q i = n + k →
    ∃ a ≤ q, ∑ i, a i = n := by
  intro k
  induction k with
  | zero => exact fun q hq => ⟨q, le_rfl, hq⟩
  | succ k ih =>
    intro q hq
    obtain ⟨i, _, hi⟩ : ∃ i ∈ univ, q i ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hq
      omega
    have e := Finset.add_sum_erase univ q (Finset.mem_univ i)
    have e' := Finset.add_sum_erase univ (Function.update q i (q i - 1)) (Finset.mem_univ i)
    rw [Function.update_self, Finset.sum_congr rfl fun j hj =>
      Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _] at e'
    obtain ⟨a, ha, s⟩ := ih (Function.update q i (q i - 1)) (by omega)
    refine ⟨a, ha.trans fun j => ?_, s⟩
    by_cases c : j = i
    · subst c; simp
    · rw [Function.update_of_ne c]

/-- The sum of the staircase products that vanish on the remaining points. -/
def extra (n : ℕ) : Poly r :=
  ∑ a ∈ (Fintype.piFinset fun _ : Fin r => range (n+1)) with ∑ i, a i ≤ n ∧ ¬ inX n a, stair α a

theorem extra_degree (n : ℕ) : (extra α n).totalDegree ≤ n :=
  MvPolynomial.totalDegree_finsetSum_le fun a ha =>
    (stair_degree α a).trans (Finset.mem_filter.mp ha).2.1

theorem stair_spot_zero {a q : Fin r → ℕ} (h : ¬ a ≤ q) :
    MvPolynomial.eval (spot α q) (stair α a) = 0 := by
  rw [stair_eval]
  obtain ⟨i, hi⟩ : ∃ i, q i < a i := by
    by_contra! H; exact h H
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [spot]))

theorem stair_spot_pos (hα : ∀ i, StrictMono (α i)) {a q : Fin r → ℕ} (h : a ≤ q) :
    0 < MvPolynomial.eval (spot α q) (stair α a) := by
  rw [stair_eval]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr (hα i ?_)
  exact (Finset.mem_range.mp hj).trans_le (h i)

theorem extra_zero {n : ℕ} {q : Fin r → ℕ} (hq : inX n q) :
    MvPolynomial.eval (spot α q) (extra α n) = 0 := by
  rw [extra, map_sum]
  exact Finset.sum_eq_zero fun a ha => stair_spot_zero α fun h =>
    (Finset.mem_filter.mp ha).2.2 (inX_down h hq)

theorem extra_pos (hα : ∀ i, StrictMono (α i)) {n : ℕ} {q : Fin r → ℕ} (hq : ¬ inX n q) :
    0 < MvPolynomial.eval (spot α q) (extra α n) := by
  obtain ⟨a, ha, sa, na⟩ : ∃ a ≤ q, ∑ i, a i ≤ n ∧ ¬ inX n a := by
    rcases le_total (∑ i, q i) n with h | h
    · exact ⟨q, le_rfl, h, hq⟩
    · obtain ⟨a, ha, s⟩ := below n (∑ i, q i - n) q (by omega)
      exact ⟨a, ha, s.le, fun k => by unfold inX at k; omega⟩
  rw [extra, map_sum]
  refine Finset.sum_pos' (fun a _ => ?_) ⟨a, ?_, stair_spot_pos α hα ha⟩
  · by_cases k : a ≤ q
    · exact (stair_spot_pos α hα k).le
    · rw [stair_spot_zero α k]
  · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, sa, na⟩
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_range.mpr (by omega)

/-- A polynomial of degree at most n grows at most like the n-th power. -/
theorem growth {n : ℕ} {Q : Poly r} (hQ : Q.totalDegree ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin r → ℝ, 1 ≤ ‖z‖ → |MvPolynomial.eval z Q| ≤ C * ‖z‖^n := by
  refine ⟨∑ m ∈ Q.support, |Q.coeff m|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z hz => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : ∏ i, |z i ^ m i| ≤ ∏ i, ‖z‖ ^ m i := by
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) _
  refine h1.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ hz ?_
  refine le_trans (le_of_eq ?_) ((MvPolynomial.le_totalDegree hm).trans hQ)
  exact (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm

/-- The first polynomial grows like the power 2κ. -/
theorem full_growth : ∃ R : ℝ, 1 ≤ R ∧ ∀ z : Fin r → ℝ, R ≤ ‖z‖ →
    (‖z‖/2)^(2*κ) ≤ MvPolynomial.eval z (full α κ) := by
  let M : ℝ := ∑ i, ∑ j ∈ range κ, |α i j|
  have hM (i) (j) (hj : j ∈ range κ) : |α i j| ≤ M :=
    (Finset.single_le_sum (f := fun j => |α i j|) (fun _ _ => abs_nonneg _) hj).trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ range κ, |α i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨max 1 (2*M), le_max_left _ _, fun z hz => ?_⟩
  have z1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have z2 : 2*M ≤ ‖z‖ := (le_max_right _ _).trans hz
  obtain ⟨i, hi⟩ : ∃ i, ‖z‖ ≤ |z i| := by
    by_contra! H
    exact lt_irrefl _ ((pi_norm_lt_iff (by linarith)).mpr H)
  rw [full_eval]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∏ j ∈ range κ, (z i - α i j)^2)
    (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have : (‖z‖/2)^(2*κ) = ∏ j ∈ range κ, (‖z‖/2)^2 := by
    rw [Finset.prod_const, Finset.card_range, pow_mul]
  rw [this]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
  rw [← sq_abs (z i - α i j)]
  refine pow_le_pow_left₀ (by linarith) ?_ 2
  have := abs_sub_abs_le_abs_sub (z i) (α i j)
  have := hM i j hj
  linarith

end FiniteMath.LostRandom
