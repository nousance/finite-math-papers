module

public import Review.MarginGainProof.Integral
public import Review.MarginGainProof.Square
public import Review.MarginCostProof.Inversion

@[expose] public section

/-! # Dyadic slices of regular squares

The coordinate at none is the common target. We use the unnormalized transform of the
admitted words. Its n-th absolute moment bounds the number of tables, and multiplying
the moment by g^n cancels the factor b^n in the comparison with the regular law. -/

noncomputable section
namespace MarginPoly
open Finset MarginCost MarginGood MarginLowRank MarginGain MeasureTheory
open scoped Classical ComplexConjugate

abbrev Point (n s : ℕ) := Option (Fin n) → ZMod (2 ^ s)
abbrev Lift (n : ℕ) := Option (Fin n) → OddQ

variable {n d s : ℕ}

def reduce (s : ℕ) (w : Lift n) : Point n s := fun i => red s (w i)

def hyperplane (n d : ℕ) : Submodule ℚ (Option (Fin n) → ℚ) where
  carrier := {v | (n : ℚ) * v none = d * ∑ i, v (some i)}
  zero_mem' := by simp
  add_mem' := by
    intro v u hv hu
    simp only [Set.mem_ofPred_eq, Pi.add_apply, sum_add_distrib, mul_add] at *
    rw [hv, hu]
  smul_mem' := by
    intro a v hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← mul_sum] at *
    rw [mul_left_comm, hv, mul_left_comm]

def plane (n d s : ℕ) : Finset (Point n s) := points s (hyperplane n d)

/-- The reduced rational equation already cancels the common divisor of n and d. -/
theorem plane_card (hn : 0 < n) (d s : ℕ) : #(plane n d s) ≤ (2 ^ s) ^ n := by
  apply points_card
  have lt : hyperplane n d < ⊤ := by
    refine lt_top_iff_ne_top.2 fun ht => ?_
    have h : (fun i : Option (Fin n) => if i = none then (1 : ℚ) else 0) ∈ hyperplane n d :=
      ht.symm ▸ Submodule.mem_top
    simp [hyperplane, hn.ne'] at h
  have h := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top, Module.finrank_pi, Fintype.card_option, Fintype.card_fin] at h
  omega

/-- The equation for one column. -/
def admits (u : Point n s) (x : Fin n → Bool) : Prop :=
  ∑ i, (if x i then u (some i) else 0) = u none

def slice (d : ℕ) (u : Point n s) : Finset (Table n n) :=
  {X | Reg d d X ∧ ∀ j, admits u (fun i => X i j)}

def total (n d : ℕ) : ℝ := (#{X : Table n n | Reg d d X} : ℝ)

lemma total_nonneg (n d : ℕ) : 0 ≤ total n d := by unfold total; positivity

/-- The absolute n-th moment on the n-dimensional torus. -/
def moment (d : ℕ) (u : Point n s) : ℝ :=
  ∫ y : Fin n → T, ‖transform (fun x => if ∑ i, (x i).toNat = d then
    (if admits u x then 1 else 0) else 0) y‖ ^ n

/-- Fourier inversion in the row sums, with the column weight imposed exactly. -/
theorem slice_integral (d : ℕ) (u : Point n s) : (#(slice d u) : ℝ) ≤ moment d u := by
  let w : (Fin n → Bool) → ℝ := fun x => if admits u x then 1 else 0
  let r : Fin n → ℕ := fun _ => d
  have cnt : (#(slice d u) : ℝ) = restricted (fun _ => w) r r := by
    unfold slice restricted
    rw [card_filter, Nat.cast_sum]
    let tr : Table n n ≃ Table n n :=
      ⟨fun X i j => X j i, fun X i j => X j i, fun _ => rfl, fun _ => rfl⟩
    rw [← tr.sum_comp (fun Z => if (∀ i, ∑ j, (Z j i).toNat = r i) ∧
      (∀ j, ∑ i, (Z j i).toNat = r j) then ∏ j, w (Z j) else 0)]
    apply sum_congr rfl
    intro X _
    by_cases h : Reg d d X
    · rw [ite_eq_left (show (∀ i, ∑ j, (tr X j i).toNat = r i) ∧ (∀ j, ∑ i, (tr X j i).toNat = r j) from h)]
      by_cases h' : ∀ j, admits u (fun i => X i j)
      · rw [ite_eq_left ⟨h, h'⟩, Nat.cast_one]
        exact (prod_eq_one fun j _ => ite_eq_left (h' j)).symm
      · rw [ite_eq_right fun hc => h' hc.2, Nat.cast_zero]
        push Not at h'
        obtain ⟨j, hj⟩ := h'
        exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
    · rw [ite_eq_right (show ¬((∀ i, ∑ j, (tr X j i).toNat = r i) ∧ (∀ j, ∑ i, (tr X j i).toNat = r j)) from h)]
      simp [h]
  rw [cnt]
  have inv := inversion (fun _ => w) r r
  simp_rw [column_select] at inv
  refine (show restricted (fun _ => w) r r ≤ ‖(restricted (fun _ => w) r r : ℂ)‖ from
    by rw [Complex.norm_real]; exact le_abs_self _).trans ?_
  rw [inv]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold moment
  congr 1
  funext y
  simp only [norm_mul, norm_prod, norm_pow, RCLike.norm_conj, e_norm, one_pow, prod_const_one,
    one_mul, prod_const, card_univ, Fintype.card_fin, w, r]

/-- The estimate I_n ≤ C written without division, with g = 2^s. -/
def Small (C : ℝ) (d : ℕ) (u : Point n s) : Prop :=
  ((2 : ℝ) ^ s) ^ n * moment d u ≤
    C * (2 : ℝ) ^ s * total n d

lemma small_count {C : ℝ} {u : Point n s} (h : Small C d u) :
    ((2 : ℝ) ^ s) ^ n * #(slice d u) ≤ C * (2 : ℝ) ^ s * total n d :=
  (mul_le_mul_of_nonneg_left (slice_integral d u) (by positivity)).trans h

end MarginPoly
