module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Functions of a random permutation

If a transposition changes f by at most c, then f has the exponential moments of a variable with N independent steps. The
partner of one element is revealed at a time. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset
open scoped Nat

/-- Centered values of size at most c. -/
lemma centered {ι : Type} [Fintype ι] {z : ι → ℝ} (z0 : ∑ i, z i = 0) {c : ℝ} (hz : ∀ i, |z i| ≤ c) :
    ∑ i, Real.exp (z i) ≤ Fintype.card ι * Real.exp (c ^ 2 / 2) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i0⟩⟩
  · simp
  have c0 : 0 ≤ c := (abs_nonneg _).trans (hz i0)
  rcases c0.eq_or_lt with rfl | c0
  · have : ∀ i, z i = 0 := fun i => abs_nonpos_iff.1 (hz i)
    simp [this]
  have pt : ∀ i, Real.exp (z i) ≤ Real.cosh c + z i * ((Real.exp c - Real.exp (-c)) / (2 * c)) := by
    intro i
    obtain ⟨h1, h2⟩ := abs_le.1 (hz i)
    have := convexOn_exp.2 (Set.mem_univ (-c)) (Set.mem_univ c) (show 0 ≤ (c - z i) / (2 * c) by apply div_nonneg <;> linarith)
      (show 0 ≤ (c + z i) / (2 * c) by apply div_nonneg <;> linarith) (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (c - z i) / (2 * c) * -c + (c + z i) / (2 * c) * c = z i by field_simp; ring] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.cosh_eq]; field_simp; ring
  refine (sum_le_sum fun i _ => pt i).trans ?_
  rw [sum_add_distrib, ← sum_mul, z0, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq c) (Nat.cast_nonneg _)

/-- The mean of f. -/
def avg {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

lemma avg_sub {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ∑ i, (f i - avg f) = 0 := by
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, avg]; field_simp; ring

lemma decompose_mul {N : ℕ} (p : Fin (N + 1)) (i j : Fin N) (e : Equiv.Perm (Fin N)) :
    Equiv.Perm.decomposeFin.symm (p, Equiv.swap i j * e) =
      Equiv.swap (Equiv.swap 0 p i.succ) (Equiv.swap 0 p j.succ) * Equiv.Perm.decomposeFin.symm (p, e) := by
  ext x
  refine congrArg Fin.val ?_
  refine Fin.cases ?_ (fun x => ?_) x
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
    symm
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; have := congrArg (Equiv.swap 0 p) h; simp at this; exact absurd this.symm (Fin.succ_ne_zero _)
    · intro h; have := congrArg (Equiv.swap 0 p) h; simp at this; exact absurd this.symm (Fin.succ_ne_zero _)
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_apply (Equiv.swap 0 p), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_self]
    congr 1
    rcases eq_or_ne (e x) i with h | h
    · simp [h]
    · rcases eq_or_ne (e x) j with h' | h'
      · simp [h']
      · rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne (fun a => h (Fin.succ_injective _ a)) fun a => h' (Fin.succ_injective _ a)]

theorem shuffle_fin : ∀ (N : ℕ) (f : Equiv.Perm (Fin N) → ℝ) {c : ℝ}, 0 ≤ c → (∀ σ i j, |f (Equiv.swap i j * σ) - f σ| ≤ c) →
    ∑ σ, Real.exp (f σ - avg f) ≤ (N ! : ℝ) * Real.exp (2 * N * c ^ 2) := by
  intro N
  induction N with
  | zero =>
    intro f c _ _
    have : ∀ σ : Equiv.Perm (Fin 0), f σ - avg f = 0 := by
      intro σ; unfold avg
      have : ∀ τ : Equiv.Perm (Fin 0), f τ = f σ := fun τ => by rw [Subsingleton.elim τ σ]
      simp [this]
    simp [this]
  | succ N ih =>
    intro f c c0 hf
    let D := Equiv.Perm.decomposeFin (n := N)
    let g : Fin (N + 1) → Equiv.Perm (Fin N) → ℝ := fun p e => f (D.symm (p, e))
    have gl : ∀ p σ i j, |g p (Equiv.swap i j * σ) - g p σ| ≤ c := by
      intro p σ i j; simp only [g, D]; rw [decompose_mul]; exact hf _ _ _
    have re : ∀ h : Equiv.Perm (Fin (N + 1)) → ℝ, ∑ σ, h σ = ∑ p, ∑ e, h (D.symm (p, e)) := by
      intro h; rw [← Equiv.sum_comp D.symm, Fintype.sum_prod_type]
    have N0 : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
    have cardN : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℝ) = N ! := by rw [Fintype.card_perm, Fintype.card_fin]
    have av : avg f = avg fun p => avg (g p) := by
      unfold avg
      rw [re, ← sum_div, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]
      push_cast; field_simp; rfl
    have near : ∀ p q, |avg (g p) - avg (g q)| ≤ 2 * c := by
      intro p q
      have : ∀ e, |g p e - g q e| ≤ 2 * c := by
        intro e
        have h0 : ∀ p, D.symm (p, e) = Equiv.swap 0 p * D.symm (0, e) := by
          intro p; ext x; refine congrArg Fin.val ?_
          refine Fin.cases ?_ (fun x => ?_) x <;> simp [D, Equiv.Perm.decomposeFin_symm_apply_succ]
        have h1 := hf (D.symm (0, e)) 0 p
        have h2 := hf (D.symm (0, e)) 0 q
        rw [← h0] at h1 h2
        simp only [g]
        rw [abs_le] at *
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      unfold avg
      rw [← sub_div, ← sum_sub_distrib, abs_div, cardN, abs_of_pos N0, div_le_iff₀ N0]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => this e).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul, cardN]; ring
    have z : ∀ p, |avg (g p) - avg f| ≤ 2 * c := by
      intro p
      have M0 : (0 : ℝ) < Fintype.card (Fin (N + 1)) := by simp; positivity
      have : avg (g p) - avg f = (∑ q, (avg (g p) - avg (g q))) / Fintype.card (Fin (N + 1)) := by
        rw [av, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        unfold avg; field_simp
      rw [this, abs_div, abs_of_pos M0, div_le_iff₀ M0]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => near p q).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
    have cen := centered (z := fun p => avg (g p) - avg f) (by rw [av]; exact avg_sub _) z
    rw [re]
    calc _ = ∑ p, Real.exp (avg (g p) - avg f) * ∑ e, Real.exp (g p e - avg (g p)) := by
          apply sum_congr rfl; intro p _
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by rw [← Real.exp_add]; congr 1; simp only [g]; ring
      _ ≤ ∑ p, Real.exp (avg (g p) - avg f) * (N ! * Real.exp (2 * N * c ^ 2)) :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ih (g p) c0 (gl p)) (Real.exp_pos _).le
      _ ≤ (Fintype.card (Fin (N + 1)) * Real.exp ((2 * c) ^ 2 / 2)) * (N ! * Real.exp (2 * N * c ^ 2)) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right cen (by positivity)
      _ = _ := by
          have : Real.exp (2 * ((N + 1 : ℕ) : ℝ) * c ^ 2) = Real.exp ((2 * c) ^ 2 / 2) * Real.exp (2 * N * c ^ 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [this, Nat.factorial_succ, Fintype.card_fin]; push_cast; ring

/-- The same for bijections between two finite types. -/
theorem shuffle {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] (e0 : β ≃ γ) (f : (β ≃ γ) → ℝ) {c : ℝ} (c0 : 0 ≤ c)
    (hf : ∀ (e : β ≃ γ) i j, |f (e.trans (Equiv.swap i j)) - f e| ≤ c) :
    ∑ e, Real.exp (f e - avg f) ≤ Fintype.card (β ≃ γ) * Real.exp (2 * Fintype.card γ * c ^ 2) := by
  set N := Fintype.card γ
  let a : γ ≃ Fin N := Fintype.equivFin γ
  let E : Equiv.Perm (Fin N) ≃ (β ≃ γ) := Equiv.equivCongr (a.symm.trans e0.symm) a.symm
  have ap : ∀ σ x, E σ x = a.symm (σ (a (e0 x))) := by intro σ x; simp [E, Equiv.equivCongr]
  have h := shuffle_fin N (fun σ => f (E σ)) c0 (by
    intro σ i j
    have : E (Equiv.swap i j * σ) = (E σ).trans (Equiv.swap (a.symm i) (a.symm j)) := by
      ext x
      rw [Equiv.trans_apply, ap, ap, Equiv.Perm.mul_apply]
      generalize σ (a (e0 x)) = z
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [EmbeddingLike.apply_eq_iff_eq]
      split_ifs <;> rfl
    rw [this]; exact hf _ _ _)
  have cd : (Fintype.card (β ≃ γ) : ℝ) = N ! := by rw [← Fintype.card_congr E, Fintype.card_perm, Fintype.card_fin]
  have av : avg (fun σ => f (E σ)) = avg f := by
    unfold avg; rw [Equiv.sum_comp E f, Fintype.card_congr E]
  rw [av, Equiv.sum_comp E fun e => Real.exp (f e - avg f)] at h
  rw [cd]; exact h

end DiagonalFourth
