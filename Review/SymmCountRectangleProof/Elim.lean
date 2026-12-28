module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Review.SymmCountRectangleProof.Cramer

@[expose] public section

/-! # Integral factorisations over the `p`-adic numbers -/

set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Finite X] [Finite Y] {p : ℕ} [Fact p.Prime]

/-- Minors of an integral table are integral. -/
theorem minor_integral (C : X → Y → ℚ_[p]) (t : ℝ) (h0 : 0 ≤ t) {n : ℕ} (I : Fin n → X)
    (J : Fin n → Y) (h : ∀ i j, ‖C (I i) (J j)‖ ≤ t) : ‖minor C I J‖ ≤ t^n := by
  rw [minor, Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  have : ‖(Equiv.Perm.sign σ) • ∏ i, (Matrix.of fun i j => C (I i) (J j)) (σ i) i‖ =
      ‖∏ i, C (I (σ i)) (J i)‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [this, norm_prod]
  calc _ ≤ ∏ _i : Fin n, t := by gcongr; exact h _ _
    _ = t^n := by simp

/-- Exact elimination: a table of rank at most `r` is an integral combination of
at most `r` of its rows, and these rows carry a nonzero minor. -/
theorem exact_elim (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) :
    ∃ n ≤ r, ∃ (I : Fin n → X) (J : Fin n → Y) (u : X → Fin n → ℚ_[p]),
      minor C I J ≠ 0 ∧ (∀ x i, ‖u x i‖ ≤ 1) ∧ ∀ x y, C x y = ∑ i, u x i * C (I i) y := by
  let S : Set ℕ := {n | ∃ (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0}
  have hS : S.Nonempty := ⟨0, Fin.elim0, Fin.elim0, by simp [minor]⟩
  have hb : BddAbove S := ⟨r, fun n ⟨I, J, h⟩ => hr n I J h⟩
  obtain ⟨n, ⟨I₀, J₀, h₀⟩, hmax⟩ : ∃ n ∈ S, ∀ m ∈ S, m ≤ n :=
    ⟨sSup S, Nat.sSup_mem hS hb, fun m hm => le_csSup hb hm⟩
  haveI : Nonempty ((Fin n → X) × (Fin n → Y)) := ⟨(I₀, J₀)⟩
  obtain ⟨⟨I, J⟩, hIJ⟩ := Finite.exists_max fun q : (Fin n → X) × (Fin n → Y) => ‖minor C q.1 q.2‖
  have h : minor C I J ≠ 0 := by
    have := hIJ (I₀, J₀)
    exact norm_pos_iff.1 (lt_of_lt_of_le (norm_pos_iff.2 h₀) this)
  refine ⟨n, hr n I J h, I, J, coeff C I J, h, fun x i => ?_, fun x y => ?_⟩
  · rw [coeff, norm_div]
    exact div_le_one_of_le₀ (hIJ (Function.update I i x, J)) (norm_nonneg _)
  · obtain ⟨I', J', e⟩ := residual C I J h x y
    by_contra hne
    have h1 : minor C I' J' ≠ 0 := by
      rw [e]; exact mul_ne_zero h (sub_ne_zero.2 hne)
    have := hmax (n+1) ⟨I', J', h1⟩
    omega

/-- Elimination down to a level: `t` is the allowed size of the residual table. The number
of rows used is small because each contributes a factor larger than `t` to one minor. -/
theorem level_elim (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) (t : ℝ) (ht : 0 < t) :
    ∃ n, ∃ (I : Fin n → X) (J : Fin n → Y) (u : X → Fin n → ℚ_[p]),
      t^n ≤ ‖minor C I J‖ ∧ (∀ x i, ‖u x i‖ ≤ 1) ∧
      ∀ x y, ‖C x y - ∑ i, u x i * C (I i) y‖ ≤ t := by
  let F : (Σ n : Fin (r+1), (Fin n → X) × (Fin n → Y)) → ℝ := fun q => ‖minor C q.2.1 q.2.2‖ / t^(q.1:ℕ)
  haveI : Nonempty (Σ n : Fin (r+1), (Fin n → X) × (Fin n → Y)) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  obtain ⟨⟨n, I, J⟩, hmax⟩ := Finite.exists_max F
  have h1 : 1 ≤ F ⟨n, I, J⟩ := by
    refine le_trans (le_of_eq ?_) (hmax ⟨0, Fin.elim0, Fin.elim0⟩)
    have : minor C (Fin.elim0 : Fin 0 → X) (Fin.elim0 : Fin 0 → Y) = 1 := Matrix.det_fin_zero
    change 1 = ‖minor C (Fin.elim0 : Fin 0 → X) (Fin.elim0 : Fin 0 → Y)‖ / t^0
    rw [this, norm_one, pow_zero, div_one]
  have tn : 0 < t^(n:ℕ) := by positivity
  have h2 : t^(n:ℕ) ≤ ‖minor C I J‖ := by
    simp only [F] at h1; rwa [le_div_iff₀ tn, one_mul] at h1
  have h3 : 0 < ‖minor C I J‖ := lt_of_lt_of_le tn h2
  have h : minor C I J ≠ 0 := norm_pos_iff.1 h3
  refine ⟨n, I, J, coeff C I J, h2, fun x i => ?_, fun x y => ?_⟩
  · rw [coeff, norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have := hmax ⟨n, Function.update I i x, J⟩
    simp only [F] at this
    exact (div_le_div_iff_of_pos_right tn).1 this
  · obtain ⟨I', J', e⟩ := residual C I J h x y
    by_cases h0 : minor C I' J' = 0
    · rw [h0, eq_comm, mul_eq_zero, or_iff_right h] at e
      rw [e, norm_zero]; exact ht.le
    · have hn : (n:ℕ)+1 < r+1 := Nat.lt_succ_of_le (hr _ I' J' h0)
      have := hmax ⟨⟨n+1, hn⟩, I', J'⟩
      simp only [F] at this
      rw [e, norm_mul, pow_succ, div_le_div_iff₀ (by positivity) tn] at this
      have hh : (‖minor C I J‖ * t^(n:ℕ)) * ‖C x y - ∑ i, coeff C I J x i * C (I i) y‖ ≤
          (‖minor C I J‖ * t^(n:ℕ)) * t := by linarith
      exact le_of_mul_le_mul_left hh (by positivity)

end FiniteMath.SymmCount
