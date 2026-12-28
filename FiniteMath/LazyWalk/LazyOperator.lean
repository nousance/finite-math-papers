module

public import FiniteMath.LazyWalk.LazyPhase

@[expose] public section

/-!
# A product of involutive translations

The averaged fair-bit operator is simultaneously tested on all translates
of a function. We sum without normalization until the last cardinality
comparison. A uniform translate supplies exactly the squared norm needed
to use the pair estimate.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

variable {R H : Type} [Fintype R] [AddCommGroup H]

def bitSum (a : R → H) (x : R → Bit) : H := ∑ i, (x i).val • a i

def phase (z : R → ℂ) (x : R → Bit) : ℂ := ∏ i, z i ^ (x i).val

lemma phase_norm {z : R → ℂ} (hz : ∀ i, ‖z i‖ = 1) (x : R → Bit) :
    ‖phase z x‖ = 1 := by
  simp [phase, norm_prod, norm_pow, hz]

/-- The complement of the index set is still summed over, including at the empty set. -/
def walk (s : Finset R) (a : R → H) (z : R → ℂ) (g : H → ℂ) (t : H) : ℂ :=
  ∑ x : R → Bit, (∏ i ∈ s, z i ^ (x i).val) * g (t + ∑ i ∈ s, (x i).val • a i)

lemma walk_insert (s : Finset R) (a : R → H) (z : R → ℂ) (g : H → ℂ) (t : H)
    {i : R} (hi : i ∉ s) :
    2 * walk (insert i s) a z g t = walk s a z g t + z i * walk s a z g (t + a i) := by
  let e := Equiv.addRight (Pi.single i (1 : Bit) : R → Bit)
  have hei (x : R → Bit) : e x i = x i + 1 := by simp [e]
  have hef (x : R → Bit) (j : R) (hj : j ∈ s) : e x j = x j := by
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [e, hji]
  let F := fun (x : R → Bit) =>
    (∏ j ∈ insert i s, z j ^ (x j).val) * g (t + ∑ j ∈ insert i s, (x j).val • a j)
  have hsum : 2 * walk (insert i s) a z g t = ∑ x, (F x + F (e x)) := by
    rw [sum_add_distrib, Equiv.sum_comp e F, two_mul]
    rfl
  rw [hsum, walk, walk, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have heprod : (∏ j ∈ s, z j ^ (e x j).val) = ∏ j ∈ s, z j ^ (x j).val :=
    prod_congr rfl fun j hj => by rw [hef x j hj]
  have hesum : (∑ j ∈ s, (e x j).val • a j) = ∑ j ∈ s, (x j).val • a j :=
    sum_congr rfl fun j hj => by rw [hef x j hj]
  simp only [F, prod_insert hi, sum_insert hi, heprod, hesum, hei, ← add_assoc]
  rcases bit_cases (x i) with hx | hx <;>
    simp [hx, bit_add_self, show (1 : Bit).val = 1 by decide, mul_assoc, add_comm]

variable [Fintype H] {p : ℝ} {z : R → ℂ}

/-- The two occurrences of each point in the pair sum cancel the factor two. -/
private lemma walk_step (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (s : Finset R) (a : R → H) (g : H → ℂ) {i : R} (hi : i ∉ s)
    (hz : ‖z i‖ = 1) (ha : a i + a i = 0) :
    ∑ t, ‖walk (insert i s) a z g t‖ ^ 2 ≤
      kernel p (z i) ^ 2 * ∑ t, ‖walk s a z g t‖ ^ 2 := by
  have hpair (t : H) :
      ‖walk (insert i s) a z g t‖ ^ 2 + ‖walk (insert i s) a z g (t + a i)‖ ^ 2 ≤
        kernel p (z i) ^ 2 * (‖walk s a z g t‖ ^ 2 + ‖walk s a z g (t + a i)‖ ^ 2) := by
    have h := kernel_pair hp hle hz (walk s a z g t) (walk s a z g (t+a i))
    have he := walk_insert s a z g (t + a i) hi
    rw [add_assoc, ha, add_zero] at he
    rw [← walk_insert s a z g t hi, ← he, norm_mul, norm_mul, Complex.norm_ofNat] at h
    nlinarith only [h]
  have h := sum_le_sum (s := univ) (fun t _ => hpair t)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at h
  have hshift (u : Finset R) :
      ∑ t, ‖walk u a z g (t+a i)‖ ^ 2 = ∑ t, ‖walk u a z g t‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (a i)) (fun t => ‖walk u a z g t‖ ^ 2)
  rw [hshift, hshift] at h
  linarith

private lemma square_sum_le_card {U : Type} [Fintype U] {f : U → ℂ}
    (hf : ∀ t, ‖f t‖ ≤ 1) : ∑ t, ‖f t‖ ^ 2 ≤ (Fintype.card U : ℝ) := by
  calc
    _ ≤ ∑ _ : U, (1 : ℝ) := sum_le_sum fun t _ => pow_le_one₀ (norm_nonneg _) (hf t)
    _ = _ := by simp

lemma walk_energy (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (s : Finset R)
    (a : R → H) (ha : ∀ i, a i + a i = 0)
    (hz : ∀ i, ‖z i‖ = 1) {g : H → ℂ} (hg : ∀ t, ‖g t‖ ≤ 1) :
    (∑ t, ‖walk s a z g t‖ ^ 2) ≤
      (Fintype.card H : ℝ) * ((Fintype.card (R → Bit) : ℝ) * ∏ i ∈ s, kernel p (z i)) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    have he (t : H) : ‖walk (∅ : Finset R) a z g t‖ =
        (Fintype.card (R → Bit) : ℝ) * ‖g t‖ := by
      simp [walk, nsmul_eq_mul]
    simp_rw [he, mul_pow]
    rw [← mul_sum, prod_empty, one_pow, mul_one]
    rw [mul_comm (Fintype.card H : ℝ)]
    exact mul_le_mul_of_nonneg_left (square_sum_le_card hg) (sq_nonneg _)
  | @insert i s hi ih =>
    refine (walk_step hp hle s a g hi (hz i) (ha i)).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_
    rw [prod_insert hi]
    ring

/-- Uniform averaging of the second basis controls an arbitrary bounded phase on the first. -/
theorem walk_bound (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (a : R → H) (ha : ∀ i, a i + a i = 0) (hz : ∀ i, ‖z i‖ = 1)
    {f g : H → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) :
    ‖∑ t : H, ∑ x : R → Bit, f t * (phase z x * g (t + bitSum a x))‖ ≤
      (Fintype.card H : ℝ) * ((Fintype.card (R → Bit) : ℝ) * ∏ i, kernel p (z i)) := by
  simp_rw [← mul_sum]
  change ‖∑ t, f t * walk univ a z g t‖ ≤ _
  have hk : 0 ≤ ∏ i, kernel p (z i) := prod_nonneg fun i _ => kernel_nonneg hp hle _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun t => ‖f t‖)
    (fun t => ‖walk univ a z g t‖)).trans ?_
  refine (mul_le_mul (square_sum_le_card hf) (walk_energy hp hle univ a ha hz hg)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  ring

end LazyWalk
