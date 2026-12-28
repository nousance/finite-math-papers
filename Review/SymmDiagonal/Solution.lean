module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# Reaching exact rank by changing the diagonal

Section 8 of Paper 11. The argument of Lemma 2.4 of OpenAI's 3 October 2026
preprint on symmetric Bernoulli matrices extends to arbitrary target rank.
Here the diagonal choices can vary with the position and the base matrix.
-/

noncomputable section

open scoped Classical
open Matrix Finset

namespace FiniteMath.Verification.SymmDiagonal

variable {n : ℕ} {K : Type} [Field K]

private theorem rank_add_nullity (M : Matrix (Fin n) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi, Fintype.card_fin]

/-- A nonzero change at a diagonal position seen by a kernel vector raises rank by one. -/
theorem rank_add_single (M : Matrix (Fin n) (Fin n) K) (hM : M.IsSymm)
    {v : Fin n → K} (hv : M *ᵥ v = 0) {i : Fin n} (hi : v i ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (M + Matrix.single i i c).rank = M.rank + 1 := by
  let U := LinearMap.ker M.mulVecLin
  let p : Module.Dual K U := (LinearMap.proj i).comp U.subtype
  have hp : p ≠ 0 := fun he => hi (DFunLike.congr_fun he (⟨v, hv⟩ : U))
  have hker : LinearMap.ker (M + Matrix.single i i c).mulVecLin =
      (LinearMap.ker p).map U.subtype := by
    unfold p
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
    ext w
    change (M + Matrix.single i i c) *ᵥ w = 0 ↔ M *ᵥ w = 0 ∧ w i = 0
    rw [add_mulVec, single_mulVec_eq]
    constructor
    · intro hw
      -- Pair the new kernel equation with v. Symmetry kills the contribution of M.
      have hz := congrArg (fun z => v ⬝ᵥ z) hw
      simp only [dotProduct_add, hM.dotProduct_mulVec_comm (x := v), hv, dotProduct_zero,
        zero_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul] at hz
      have hwi := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)).resolve_left hc
      exact ⟨by simpa [hwi] using hw, hwi⟩
    · rintro ⟨hw, hwi⟩
      simp [hw, hwi]
  have hnew := rank_add_nullity (M + Matrix.single i i c)
  rw [hker, Submodule.finrank_map_subtype_eq] at hnew
  have hdim : Module.finrank K (LinearMap.ker p) + 1 = Module.finrank K (LinearMap.ker M.mulVecLin) :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hp
  have hold := rank_add_nullity M
  omega

/-- Starting at any choice of rank at most t, one can reach rank t by diagonal choices. -/
theorem choose_diagonal {n : ℕ} {K : Type} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm)
    (f : Fin n → Bool → K) (hf : ∀ i, f i false ≠ f i true)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ n)
    (low : (A + Matrix.diagonal (fun i => f i (x i))).rank ≤ t) :
    ∃ y : Fin n → Bool, (A + Matrix.diagonal (fun i => f i (y i))).rank = t := by
  induction t, low using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ t _ ih =>
    obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le ht)
    let M := A + Matrix.diagonal (fun i => f i (y i))
    change M.rank = t at hy
    have hU : LinearMap.ker M.mulVecLin ≠ ⊥ := by
      apply Submodule.one_le_finrank_iff.mp
      have := rank_add_nullity M
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    let c := f i (!(y i)) - f i (y i)
    have hc : c ≠ 0 := by
      apply sub_ne_zero.mpr
      cases y i
      · exact (hf i).symm
      · exact hf i
    refine ⟨Function.update y i (!(y i)), ?_⟩
    have hflip : (fun j => f j (Function.update y i (!(y i)) j)) =
        (fun j => f j (y j) + (Pi.single i c : Fin n → K) j) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [c]
      · simp [h]
    rw [hflip, ← diagonal_add, diagonal_single, ← add_assoc,
      rank_add_single M (hA.add (isSymm_diagonal _)) (v := v) hv (i := i) hi hc, hy]

/-- A single witness of `E` in each fibre meeting `L` suffices for the mass bound.
The outside weights need only be nonnegative, and the coordinate bounds may vanish. -/
theorem fibre_mass {n : ℕ} {U : Type} [Fintype U]
    (c : U → ℝ) (hc : ∀ u, 0 ≤ c u) (w : U → Fin n → Bool → ℝ)
    (hw : ∀ u i b, 0 ≤ w u i b) (hn : ∀ u i, ∑ b, w u i b = 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ u i b, d i ≤ w u i b)
    (L E : U → (Fin n → Bool) → Prop)
    (existsE : ∀ u x, L u x → ∃ y, E u y) :
    (∏ i, d i) * (∑ u, c u * ∑ x : Fin n → Bool, if L u x then ∏ i, w u i (x i) else 0) ≤
      ∑ u, c u * ∑ x : Fin n → Bool, if E u x then ∏ i, w u i (x i) else 0 := by
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hc u)
  have hmass (x : Fin n → Bool) : 0 ≤ ∏ i, w u i (x i) :=
    prod_nonneg fun i _ => hw u i (x i)
  have hE : ∀ x ∈ (univ : Finset (Fin n → Bool)),
      0 ≤ if E u x then ∏ i, w u i (x i) else 0 := by
    intro x _
    split
    · exact hmass x
    · exact le_rfl
  by_cases h : ∃ x, L u x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := existsE u x hx
    have hL : (∑ z : Fin n → Bool, if L u z then ∏ i, w u i (z i) else 0) ≤ 1 := by
      calc
        _ ≤ ∑ z : Fin n → Bool, ∏ i, w u i (z i) := by
          refine sum_le_sum fun z _ => ?_
          split
          · exact le_rfl
          · exact hmass z
        _ = ∏ i, ∑ b, w u i b := (Fintype.prod_sum (w u)).symm
        _ = 1 := by simp only [hn, prod_const_one]
    calc
      _ ≤ ∏ i, d i := mul_le_of_le_one_right (prod_nonneg fun i _ => hd i) hL
      _ ≤ ∏ i, w u i (y i) := prod_le_prod₀ (fun i _ => hd i) (fun i _ => hb u i (y i))
      _ ≤ _ := by simpa only [ite_eq_left hy] using single_le_sum hE (mem_univ y)
  · have hL (x) : ¬ L u x := fun hx => h ⟨x, hx⟩
    simpa only [ite_eq_right (hL _), sum_const_zero, mul_zero] using sum_nonneg hE

/-- The mass of a rank event after a random choice of a base matrix and of diagonal entries.
The final function tests the rank. Only the conditional diagonal probabilities need normalize. -/
def rankMass {n : ℕ} {K U : Type} [Field K] [Fintype U]
    (A : U → Matrix (Fin n) (Fin n) K) (c : U → ℝ)
    (f : U → Fin n → Bool → K) (w : U → Fin n → Bool → ℝ)
    (event : ℕ → Prop) : ℝ :=
  ∑ u, c u * ∑ x : Fin n → Bool,
    if event (A u + Matrix.diagonal (fun i => f u i (x i))).rank
    then ∏ i, w u i (x i) else 0

/-- Any conditional product law on the two choices per diagonal place can transfer
cumulative rank to exact rank. The base matrix can have an arbitrary finite law. -/
theorem cumulative_to_exact {n : ℕ} {K U : Type} [Field K] [Fintype U]
    (A : U → Matrix (Fin n) (Fin n) K) (hA : ∀ u, (A u).IsSymm)
    (c : U → ℝ) (hc : ∀ u, 0 ≤ c u)
    (f : U → Fin n → Bool → K) (hf : ∀ u i, f u i false ≠ f u i true)
    (w : U → Fin n → Bool → ℝ)
    (hw : ∀ u i b, 0 ≤ w u i b) (hn : ∀ u i, ∑ b, w u i b = 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ u i b, d i ≤ w u i b)
    (t : ℕ) (ht : t ≤ n) :
    (∏ i, d i) * rankMass A c f w (fun s => s ≤ t) ≤
      rankMass A c f w (fun s => s = t) := by
  apply fibre_mass c hc w hw hn d hd hb
    (fun u x => (A u + Matrix.diagonal (fun i => f u i (x i))).rank ≤ t)
    (fun u x => (A u + Matrix.diagonal (fun i => f u i (x i))).rank = t)
  exact fun u x low => choose_diagonal (A u) (hA u) (f u) (hf u) x t ht low

/-- At a common diagonal bias p, each choice has mass at least min(p,1-p). -/
theorem bernoulli_diagonal {n : ℕ} {K U : Type} [Field K] [Fintype U]
    (A : U → Matrix (Fin n) (Fin n) K) (hA : ∀ u, (A u).IsSymm)
    (c : U → ℝ) (hc : ∀ u, 0 ≤ c u)
    (f : U → Fin n → Bool → K) (hf : ∀ u i, f u i false ≠ f u i true)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ) (ht : t ≤ n) :
    (min p (1-p)) ^ n *
        rankMass A c f (fun _ _ b => if b then p else 1-p) (fun s => s ≤ t) ≤
      rankMass A c f (fun _ _ b => if b then p else 1-p) (fun s => s = t) := by
  let w := fun (_ : U) (_ : Fin n) (b : Bool) => if b then p else 1-p
  have hd : 0 ≤ min p (1-p) := le_min hp (sub_nonneg.mpr hp')
  have bound (u : U) (i : Fin n) (b : Bool) : min p (1-p) ≤ w u i b := by
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hn (u : U) (i : Fin n) : ∑ b, w u i b = 1 := by
    simp [w]
  have h := cumulative_to_exact A hA c hc f hf w (fun u i b => hd.trans (bound u i b))
    hn (fun _ => min p (1-p)) (fun _ => hd) bound t ht
  simpa only [prod_const, card_univ, Fintype.card_fin] using h

end FiniteMath.Verification.SymmDiagonal

end
