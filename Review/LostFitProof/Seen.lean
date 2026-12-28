module

public import Review.LostFitProof.Mean
public import Review.LostMoveProof.Batches

@[expose] public section

/-!
# The observed proportions of one group are close to its type
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

theorem count_total {n : ℕ} (x : Fin n → ι) : ∑ i, LostTypes.count x i = n := by
  have := Finset.card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ) fun _ _ => by simp
  simpa [LostTypes.count] using this.symm

/-- Observed proportions. -/
def share {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ι) : Simplex ι :=
  ⟨fun i => (LostTypes.count x i : ℝ)/n, fun i => by positivity, by
    rw [← Finset.sum_div, ← Nat.cast_sum, count_total]
    exact div_self (by exact_mod_cast (by omega : n ≠ 0))⟩

theorem share_alike {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → ι} (h : alike G x y) :
    typeOf G (share hn x) = typeOf G (share hn y) := by
  obtain ⟨σ, hσ, e⟩ := h
  exact Quotient.sound ⟨σ, hσ, fun i => by simp only [share, e]⟩

/-- The type of the observed proportions. -/
def seen (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (hn : 1 ≤ n) (r : Quotient (reportSetoid G n)) : Types G :=
  typeOf G (share hn r.out)

theorem share_error {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ι) (p : Simplex ι) (i : ι) :
    (share hn y).1 i - p.1 i = error p.1 (fun j => if j = i then 1 else 0) y := by
  simp [share, error, LostTypes.count, Finset.sum_boole]

/-- Sums over the reports of a type through single results. -/
theorem chance_sum {n : ℕ} (hn : 1 ≤ n) (p : Simplex ι) (F : Types G → ℝ) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out (typeOf G p) * F (seen G hn r) =
      ∑ y : Fin n → ι, draws p.1 y * F (typeOf G (share hn y)) := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x : Fin n → ι => Quotient.mk (reportSetoid G n) x)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have c (x : Fin n → ι) : Quotient.mk (reportSetoid G n) x = r ↔ alike G r.out x :=
    ⟨fun h => Quotient.exact (r.out_eq.trans h.symm), fun h => (Quotient.sound h).symm.trans r.out_eq⟩
  simp only [c]
  change (∑ y : Fin n → ι with alike G r.out y, ∏ j, p.1 (y j)) * _ = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← share_alike hn (Finset.mem_filter.mp hy).2]
  rfl

omit [Fintype ι] in
theorem box (i : ι) (x y : ι) : (if x = i then (1:ℝ) else 0) - (if y = i then 1 else 0) ≤ 1 := by
  split_ifs <;> norm_num

/-- Large deviations of the observed proportions. -/
theorem seen_far {n : ℕ} (hn : 1 ≤ n) (t : Types G) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t * (if ρ < typeDist G (seen G hn r) t then 1 else 0) ≤
      Fintype.card ι * (2 * Real.exp (-2*n*ρ^2)) := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have P0 := p.2.1
  have P1 := p.2.2
  rw [chance_sum hn p fun s => if ρ < typeDist G s (typeOf G p) then 1 else 0]
  calc _ ≤ ∑ y : Fin n → ι, draws p.1 y *
        ∑ i, (if ρ < |error p.1 (fun j => if j = i then 1 else 0) y| then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (draws_nonneg P0 y)
        have nn : ∀ i ∈ (univ : Finset ι), (0:ℝ) ≤ if ρ < |error p.1 (fun j => if j = i then 1 else 0) y|
            then (1:ℝ) else 0 := fun i _ => by split_ifs <;> norm_num
        by_cases h : ρ < typeDist G (typeOf G (share hn y)) (typeOf G p)
        · rw [ite_eq_left h]
          have h2 := h.trans_le (typeDist_le _ _)
          obtain ⟨i, hi⟩ : ∃ i, ρ < |(share hn y).1 i - p.1 i| := by
            by_contra! k
            exact absurd ((dist_pi_le_iff hρ.le).mpr fun i => by rw [Real.dist_eq]; exact k i) (not_le.mpr h2)
          rw [share_error] at hi
          have := Finset.single_le_sum nn (Finset.mem_univ i)
          rwa [ite_eq_left hi] at this
        · rw [ite_eq_right h]
          exact Finset.sum_nonneg nn
    _ = ∑ i, ∑ y : Fin n → ι with ρ < |error p.1 (fun j => if j = i then 1 else 0) y|, draws p.1 y := by
        simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
    _ ≤ ∑ _i : ι, 2 * Real.exp (-2*n*ρ^2) :=
        Finset.sum_le_sum fun i _ => deviation P0 P1 (box i) hn hρ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Mean square distance of the observed proportions. -/
theorem seen_square {n : ℕ} (hn : 1 ≤ n) (t : Types G) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t * typeDist G (seen G hn r) t ^ 2 ≤
      Fintype.card ι * (1/n) := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have P0 := p.2.1
  have P1 := p.2.2
  rw [chance_sum hn p fun s => typeDist G s (typeOf G p) ^ 2]
  calc _ ≤ ∑ y : Fin n → ι, draws p.1 y *
        ∑ i, (error p.1 (fun j => if j = i then 1 else 0) y)^2 := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (draws_nonneg P0 y)
        have nn : ∀ i ∈ (univ : Finset ι), (0:ℝ) ≤ (error p.1 (fun j => if j = i then 1 else 0) y)^2 :=
          fun i _ => sq_nonneg _
        refine Real.le_sqrt (typeDist_nonneg _ _) (Finset.sum_nonneg nn) |>.mp ?_
        refine (typeDist_le _ _).trans ((dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun i => ?_)
        rw [Real.dist_eq, share_error]
        exact Real.abs_le_sqrt (Finset.single_le_sum nn (Finset.mem_univ i))
    _ = ∑ i, ∑ y : Fin n → ι, draws p.1 y * (error p.1 (fun j => if j = i then 1 else 0) y)^2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ _i : ι, (1/n : ℝ) := Finset.sum_le_sum fun i _ => second_moment P0 P1 (box i) hn
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem chance_total {n : ℕ} (hn : 1 ≤ n) (t : Types G) :
    ∑ r : Quotient (reportSetoid G n), chance G r.out t = 1 := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have := chance_sum (G := G) hn p fun _ => 1
  simp only [mul_one] at this
  rw [this, draws_total p.2.2]

end LostFit
