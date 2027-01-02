module

public import Review.DiagonalWideProof.Edges
public import Review.DiagonalWideProof.Sequences

@[expose] public section

/-! # The limit law of |U|^2 / γ for m fixed -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset Filter Topology
open scoped Classical

variable {m : ℕ}

/-- The sign as an integer. -/
def si (x : Bal m) (i : Fin m) : ℤ := if x.1 i then 1 else -1

theorem si_cast (x : Bal m) (i : Fin m) : ((si x i : ℤ) : ℝ) = sg x i := by unfold si sg; split_ifs <;> simp

/-- The count vectors with total zero that keep all row sums zero. -/
def Lam (m : ℕ) : Submodule ℤ (Bal m → ℤ) where
  carrier := {h | ∑ x, h x = 0 ∧ ∀ i, ∑ x, si x i * h x = 0}
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by simp [sum_add_distrib, a1, b1], fun i => by simp [mul_add, sum_add_distrib, a2, b2]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨a1, a2⟩
    exact ⟨by simp [← mul_sum, a1], fun i => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]; rw [← mul_sum, a2, mul_zero]⟩

/-- The complementary column. -/
def fl2 (hm : Even m) : Bal m ≃ Bal m :=
  have h : ∀ x : Bal m, #{i | (!x.1 i) = true} = m / 2 := fun x => by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (p := fun i => x.1 i = true)
    rw [x.2, card_univ, Fintype.card_fin] at this
    obtain ⟨q, rfl⟩ := hm
    have e : (univ.filter fun i => (!x.1 i) = true) = univ.filter fun i => ¬ x.1 i = true := by ext i; simp
    rw [e]; omega
  { toFun := fun x => ⟨fun i => !x.1 i, h x⟩, invFun := fun x => ⟨fun i => !x.1 i, h x⟩,
    left_inv := fun x => by ext i; simp, right_inv := fun x => by ext i; simp }

theorem si_flip (hm : Even m) (x : Bal m) (i : Fin m) : si (fl2 hm x) i = -si x i := by
  change (if (!x.1 i) = true then (1 : ℤ) else -1) = _
  unfold si; cases x.1 i <;> simp

theorem odd_sum (hm : Even m) (f : Bal m → ℤ) (hf : ∀ x, f (fl2 hm x) = -f x) : ∑ x, f x = 0 := by
  have := (fl2 hm).sum_comp f
  simp only [hf, sum_neg_distrib] at this; omega

theorem Xe_sum (hm : Even m) (h2 : 4 ≤ m) (i j : Fin m) : ∑ x : Bal m, Xe i j x = 0 := by
  by_cases h : i = j
  · simp [Xe, h]
  · simp only [Xe, if_neg h]; rw [sum_add_distrib, two hm h2 h]
    have : (m : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ m := by exact_mod_cast h2
                                 linarith
    simp [Nb]; field_simp; ring

theorem Xe_span (hm : Even m) (h2 : 4 ≤ m) (i j : Fin m) :
    (Xe i j : Bal m → ℝ) ∈ Submodule.span ℝ ((fun h x => ((h x : ℤ) : ℝ)) '' (Lam m : Set (Bal m → ℤ))) := by
  by_cases h : i = j
  · have : (Xe i j : Bal m → ℝ) = 0 := by funext x; simp [Xe, h]
    rw [this]; exact Submodule.zero_mem _
  have m1 : (m : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ m := by exact_mod_cast h2
                                  linarith
  set hz : Bal m → ℤ := fun x => (m - 1) * (si x i * si x j) + 1 with hhz
  have e : ∀ x, ((hz x : ℤ) : ℝ) = (m - 1) * Xe i j x := fun x => by
    rw [hhz, Xe, if_neg h]; push_cast; rw [si_cast, si_cast]; field_simp
  have mem : hz ∈ Lam m := by
    refine ⟨?_, fun k => ?_⟩
    · have : ((∑ x, hz x : ℤ) : ℝ) = 0 := by push_cast; simp only [e]; rw [← mul_sum, Xe_sum hm h2, mul_zero]
      exact_mod_cast this
    · refine odd_sum hm _ fun x => ?_
      simp only [hhz, si_flip]; ring
  have : (Xe i j : Bal m → ℝ) = (1 / ((m : ℝ) - 1)) • fun x => ((hz x : ℤ) : ℝ) := by
    funext x; rw [Pi.smul_apply, smul_eq_mul, e]; field_simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hz, mem, rfl⟩)

/-- |U|^2 = Σ_(i<j) U_ij^2 with U_ij = n^(-1/2) Σ_l X_ij(c_l), as half the sum over ordered pairs. -/
def normU {n : ℕ} (c : Fin n → Bal m) : ℝ := (∑ i, ∑ j, (∑ l, Xe i j (c l)) ^ 2) / (2 * n)

theorem chi_law (hm : Even m) (h2 : 4 ≤ m) [Nonempty (Bal m)] {ψ : ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ t, |ψ t| ≤ M) :
    Tendsto (fun k : ℕ => (∑ c ∈ seqs (Lam m) (k + 1), ψ (normU c / gam m)) / #(seqs (Lam m) (k + 1))) atTop (𝓝 (chi (m * (m - 3) / 2) ψ)) := by
  have N0 : 0 < Nb m := by unfold Nb; exact_mod_cast Fintype.card_pos
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h2
  have g0 : 0 < gam m := by
    rw [gam]; have : (0 : ℝ) < m - 1 := by linarith
    have : (0 : ℝ) < m - 2 := by linarith
    have : (0 : ℝ) < m - 3 := by linarith
    positivity
  obtain ⟨o, orth, sp, fr⟩ := edges hm h2 N0
  have mem : ∀ i, o i ∈ Submodule.span ℝ ((fun h x => ((h x : ℤ) : ℝ)) '' (Lam m : Set (Bal m → ℤ))) := fun i => by
    refine (Submodule.span_le.mpr ?_) (sp i)
    rintro _ ⟨e, rfl⟩; exact Xe_span hm h2 _ _
  have t := seq_limit (Λ := Lam m) (fun h hh => hh.1) o orth mem hψ hM
  refine t.congr fun k => ?_
  congr 1
  refine sum_congr rfl fun c _ => ?_
  congr 1
  have s2 : sq (Bal m) (k + 1) ^ 2 = ((Fintype.card (Bal m) * (k + 1) : ℕ) : ℝ) := by
    rw [sq, Real.sq_sqrt (by positivity)]; push_cast; ring
  have f := fr fun x => (dev (k + 1) c x : ℝ) / sq (Bal m) (k + 1)
  have u : ∀ i j, ∑ x, Xe i j x * ((dev (k + 1) c x : ℝ) / sq (Bal m) (k + 1)) = (∑ l, Xe i j (c l)) / sq (Bal m) (k + 1) := by
    intro i j
    have a1 : ∑ l, Xe i j (c l) = ∑ x, (cnt c x : ℝ) * Xe i j x := by
      rw [← sum_fiberwise univ c]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2], sum_const, nsmul_eq_mul]
      unfold cnt; congr
    have a2 : ∑ x, (cnt c x : ℝ) * Xe i j x = ∑ x, Xe i j x * (dev (k + 1) c x : ℝ) := by
      have : ∀ x, Xe i j x * (dev (k + 1) c x : ℝ) = (cnt c x : ℝ) * Xe i j x - ((k + 1 : ℕ) : ℝ) * Xe i j x := fun x => by rw [dev]; push_cast; ring
      simp only [this]; rw [sum_sub_distrib, ← mul_sum, Xe_sum hm h2, mul_zero, sub_zero]
    rw [a1, a2, sum_div]; exact sum_congr rfl fun x _ => by ring
  simp only [u, div_pow, s2, ← sum_div] at f
  rw [normU]
  change Nb m * _ = _
  have := g0.ne'
  have n0 : (0 : ℝ) < ((Fintype.card (Bal m) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos Fintype.card_pos k.succ_pos
  rw [div_div, eq_div_iff (by positivity)]
  rw [div_eq_iff n0.ne'] at f
  rw [f]; ring

end DiagonalWide
