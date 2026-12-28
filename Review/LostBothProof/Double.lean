module

public import Review.LostBothProof.Size
public import Review.LostNearProof.Many
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Points at which only zero vanishes with its first derivatives
-/

noncomputable section
open Finset FiniteMath.LostRandom
open scoped Classical Nat
namespace FiniteMath.LostBoth

variable {r : ℕ}

def smallEquiv (r n : ℕ) : {m : Fin r →₀ ℕ | (m.sum fun _ e => e) ≤ n} ≃ Small r n where
  toFun m := ⟨fun i => m.1 i, by
    have := m.2; rwa [Set.mem_ofPred_eq, Finsupp.sum_fintype _ _ fun _ => rfl] at this⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm v.1, by
    rw [Set.mem_ofPred_eq, Finsupp.sum_fintype _ _ fun _ => rfl]; exact v.2⟩
  left_inv m := Subtype.ext (Finsupp.ext fun i => rfl)
  right_inv v := rfl

theorem upto_rank (r n : ℕ) : FiniteDimensional ℝ (upto r n) ∧
    Module.finrank ℝ (upto r n) = (n+r).choose r := by
  let b := MvPolynomial.basisRestrictSupport (σ := Fin r) ℝ {m : Fin r →₀ ℕ | (m.sum fun _ e => e) ≤ n}
  have : Fintype {m : Fin r →₀ ℕ | (m.sum fun _ e => e) ≤ n} := Fintype.ofEquiv _ (smallEquiv r n).symm
  refine ⟨Module.Finite.of_basis b, ?_⟩
  refine (Module.finrank_eq_card_basis b).trans ?_
  rw [Fintype.card_congr (smallEquiv r n), small_card]

theorem spots {n : ℕ} {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ y : Stair r n → Fin r → ℝ, Function.Injective y ∧ (∀ q, y q ∈ U) ∧
      ∀ a, ∃ Q ∈ upto r n, tip y Q = a := by
  obtain ⟨u, hu⟩ := ne
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp hU u hu
  let s : ℝ := ε / (n+1)
  have s0 : 0 < s := by positivity
  let α (i : Fin r) (j : ℕ) : ℝ := u i + s * j
  have hα (i) : StrictMono (α i) := fun a b h => by
    have : (a:ℝ) < b := by exact_mod_cast h
    have := mul_lt_mul_of_pos_left this s0
    simp only [α]; linarith
  let y (q : Stair r n) (i : Fin r) : ℝ := α i (q.1 i)
  refine ⟨y, fun q q' h => Subtype.ext (funext fun i => (hα i).injective (congrFun h i)), fun q => hε ?_,
    fun a => ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff ε0]
    intro i
    have h1 := Finset.single_le_sum (f := fun i => q.1 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (q.1 i : ℝ) < n + 1 := by
      have := q.2; exact_mod_cast (by omega : q.1 i < n+1)
    have h3 : s * q.1 i < ε := by
      have := mul_lt_mul_of_pos_left h2 s0
      rwa [show s * ((n:ℝ)+1) = ε by simp only [s]; field_simp] at this
    rw [Real.dist_eq]
    simp only [y, α, add_sub_cancel_left]
    rwa [abs_of_nonneg (by positivity)]
  · obtain ⟨f, df, hf⟩ := grid α hα n (fun q => if h : _ then a (⟨q, h⟩, none) else 0)
      (fun q i => if h : _ then a (⟨q, h⟩, some i) else 0)
    refine ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr df, funext fun ⟨q, o⟩ => ?_⟩
    have := hf q.1 q.2
    cases o with
    | none => exact this.1.trans (dite_eq_left q.2)
    | some i => exact (this.2 i).trans (dite_eq_left q.2)

/-- Values and derivatives as a linear map. -/
def tipL {J : Type*} (y : J → Fin r → ℝ) : Poly r →ₗ[ℝ] (J × Option (Fin r) → ℝ) where
  toFun := tip y
  map_add' P Q := by funext ⟨j, o⟩; cases o <;> simp [tip]
  map_smul' c P := by funext ⟨j, o⟩; cases o <;> simp [tip, MvPolynomial.smul_eval]

theorem tip_mul {J : Type*} (y : J → Fin r → ℝ) {f : Poly r} (h : tip y f = 0) (g : Poly r) :
    tip y (f * g) = 0 := by
  have h0 (j) : MvPolynomial.eval (y j) f = 0 := congrFun h (j, none)
  have h1 (j) (i) : MvPolynomial.eval (y j) (MvPolynomial.pderiv i f) = 0 := congrFun h (j, some i)
  funext ⟨j, o⟩
  cases o with
  | none => simp [tip, h0]
  | some i => simp [tip, MvPolynomial.pderiv_mul, h0, h1]

theorem kernel_rank {n : ℕ} {y : Stair r n → Fin r → ℝ}
    (free : ∀ a, ∃ Q ∈ upto r n, tip y Q = a) :
    Module.finrank ℝ (LinearMap.ker ((tipL y).comp (upto r n).subtype)) +
      (r+1) * Fintype.card (Stair r n) = (n+r).choose r := by
  obtain ⟨fin, e⟩ := upto_rank r n
  have := LinearMap.finrank_range_add_finrank_ker ((tipL y).comp (upto r n).subtype)
  have top : LinearMap.range ((tipL y).comp (upto r n).subtype) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    obtain ⟨Q, hQ, h⟩ := free a
    exact ⟨⟨Q, hQ⟩, h⟩
  rw [top, finrank_top, e] at this
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin] at this
  rw [← this]; ring

/-- |X(n)| from above. -/
theorem stair_le {r : ℕ} (n : ℕ) : (r+1)! * Fintype.card (Stair r n) ≤ (n+r)^r := by
  obtain ⟨y, _, _, free⟩ := spots (n := n) (U := (Set.univ : Set (Fin r → ℝ))) isOpen_univ ⟨0, trivial⟩
  have := kernel_rank free
  refine le_trans ?_ (choose_le r n)
  rw [Nat.factorial_succ, ← this]
  calc _ = r ! * ((r+1) * Fintype.card (Stair r n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem only_zero {n c : ℕ} (dim : (n+c+r).choose r < (c+r).choose r + (r+1) * Fintype.card (Stair r (n+c)))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ y : Stair r (n+c) → Fin r → ℝ, Function.Injective y ∧ (∀ q, y q ∈ U) ∧
      ∀ f : Poly r, f.totalDegree ≤ n → tip y f = 0 → f = 0 := by
  obtain ⟨y, inj, inU, free⟩ := spots (n := n+c) hU ne
  refine ⟨y, inj, inU, fun f df hf => ?_⟩
  by_contra f0
  have rk := kernel_rank free
  obtain ⟨fin, e⟩ := upto_rank r (n+c)
  obtain ⟨finc, ec⟩ := upto_rank r c
  let m : upto r c →ₗ[ℝ] LinearMap.ker ((tipL y).comp (upto r (n+c)).subtype) :=
    { toFun := fun g => ⟨⟨f * g.1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        ((MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add df ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp g.2)))⟩, tip_mul y hf g.1⟩
      map_add' := fun g g' => by ext1; ext1; simp [mul_add]
      map_smul' := fun a g => by ext1; ext1; simp }
  have im : Function.Injective m := fun g g' h => by
    have : f * g.1 = f * g'.1 := congrArg (fun x => x.1.1) h
    exact Subtype.ext (mul_left_cancel₀ f0 this)
  have := LinearMap.finrank_le_finrank_of_injective im
  omega

end FiniteMath.LostBoth
