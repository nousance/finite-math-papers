module

public import Review.CliqueCountProof.CliqueUpper

@[expose] public section
/-!
# A generating function for the missing subsets of the exterior

A histogram stores a multiplicity for every possible subset. We count
the histograms of bounded total cost, including the zero-cost entries.
The weight of a subset of cost c is (1/2)^c. Specializing the product
of geometric sums at 1/2 bounds the number of descriptions at once.
-/
noncomputable section
namespace CliqueCounts.Window
open Finset Real
open scoped Classical

lemma exp_budget (k : ℕ) : exp k ≤ (2 : ℝ)^(2*k) := by
  have h : exp (1/2) ≤ 2 := by
    apply (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  rw [show (k:ℝ) = ((2*k:ℕ):ℝ) * (1/2) by push_cast; ring, exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

private lemma geometric (x : ℝ) (hx : 0 ≤ x) (hle : x ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range (n+1), x^i ≤ 1 + 2*x := by
  rw [geom_sum_eq (by linarith : x ≠ 1), div_le_iff_of_neg (by linarith : x - 1 < 0)]
  nlinarith [pow_nonneg hx (n+1), mul_le_mul_of_nonneg_right hle hx]

private lemma one_factor {n b : ℕ} (hn : n+1 ≤ 2^b) (hb : 2 ≤ b) (c : ℕ) :
    ∑ i ∈ range (n+1), ((1/2:ℝ)^c)^i ≤ exp (b * (1/2:ℝ)^c) := by
  by_cases hz : c = 0
  · simp only [hz, pow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    rw [← mul_one (b:ℝ), exp_natCast_mul]
    exact (show ((n+1:ℕ):ℝ) ≤ (2:ℝ)^b by exact_mod_cast hn).trans
      (pow_le_pow_left₀ (by norm_num) h _)
  have h : (1/2:ℝ)^c ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num) (show 1 ≤ c by omega)
  apply (geometric _ (by positivity) h n).trans
  rw [add_comm]
  apply le_trans _ (add_one_le_exp _)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)) _

variable {I : Type*} [Fintype I]

def histograms (c : I → ℕ) (n F : ℕ) :=
  (Fintype.piFinset (fun _ : I => range (n+1))).filter fun a => ∑ i, c i * a i ≤ F

theorem mem_histograms {n F : ℕ} {c a : I → ℕ}
    (h : ∀ i, a i ≤ n) (hs : ∑ i, c i * a i ≤ F) : a ∈ histograms c n F :=
  mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (h i)),hs⟩

theorem histogram_count {n b F t : ℕ} (hn : n+1 ≤ 2^b) (hb : 2 ≤ b)
    (c : I → ℕ) (mass : ∑ i, (1/2:ℝ)^c i ≤ t) :
    #(histograms c n F) ≤ 2^(F+2*(b*t)) := by
  let x := fun i => (1/2:ℝ)^c i
  have h : (#(histograms c n F):ℝ) * (1/2:ℝ)^F ≤ (2:ℝ)^(2*(b*t)) := by
    calc
      _ = ∑ _ ∈ histograms c n F, (1/2:ℝ)^F := by simp
      _ ≤ ∑ a ∈ histograms c n F, ∏ i, x i ^ a i := by
        refine sum_le_sum fun a ha => ?_
        simp only [x, ←pow_mul, prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp ha).2
      _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : I => range (n+1)), ∏ i, x i ^ a i := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro a _ _
        exact prod_nonneg fun _ _ => by dsimp [x]; positivity
      _ = ∏ i, ∑ j ∈ range (n+1), x i ^ j := (prod_univ_sum (fun _ : I => range (n+1))
        (fun i j => x i ^ j)).symm
      _ ≤ ∏ i, exp (b * x i) := by
        refine prod_le_prod₀ ?_ (fun i _ => one_factor hn hb (c i))
        exact fun _ _ => sum_nonneg fun _ _ => by dsimp [x]; positivity
      _ ≤ exp (↑(b*t:ℕ)) := by
        rw [← exp_sum, ← mul_sum, Nat.cast_mul]
        exact exp_le_exp_of_le (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg b))
      _ ≤ _ := exp_budget _
  rw [one_div_pow, ←div_eq_mul_one_div, div_le_iff₀ (by positivity),mul_comm,←pow_add] at h
  exact_mod_cast h

variable {V : Type*}

/-- No more than m free vertices. The weights of the rest have small total. -/
def Cheap (X : Finset V) (p : V → ℕ) (m K : ℕ) : Prop :=
  #{v ∈ X | p v = 0} ≤ m ∧
    ∑ v ∈ X with ¬ p v = 0, (1/2:ℝ)^p v ≤ K

def cost (X : Finset V) (p : V → ℕ) (A : ↥X.powerset) : ℕ := ∑ v ∈ A.val, p v

theorem subset_mass {X : Finset V} {p : V → ℕ} {m K : ℕ} (h : Cheap X p m K) :
    ∑ A, (1/2:ℝ)^cost X p A ≤ (2:ℝ)^(m+2*K) := by
  unfold cost
  rw [← sum_subtype X.powerset (p := fun A => A ∈ X.powerset) (by intro _; rfl)
    (fun A => (1/2:ℝ)^(∑ v ∈ A, p v))]
  simp_rw [←prod_pow_eq_pow_sum]
  rw [←prod_one_add,←prod_filter_mul_prod_filter_not X (fun v => p v = 0),pow_add]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => by positivity) (by positivity)
  · have e : ∏ v ∈ X with p v = 0, (1+(1/2:ℝ)^p v) = 2^#{v ∈ X | p v = 0} := by
      rw [← prod_const]
      exact prod_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]; norm_num
    rw [e]
    exact pow_le_pow_right₀ (by norm_num) h.1
  · apply le_trans _ (exp_budget K)
    apply le_trans _ (exp_le_exp_of_le h.2)
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => by
      rw [add_comm]
      exact add_one_le_exp _

end CliqueCounts.Window
