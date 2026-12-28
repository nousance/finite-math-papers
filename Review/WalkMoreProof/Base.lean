module

public import Review.WalkMoreProof.Zero
public import FiniteMath.ExactWalk.Optimal
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# One base for all targets, for the target zero and for subspaces

The pairs used for optimality have the target zero and any prescribed rank. So the
least base is the same for every set of ranks that contains a positive one.
-/

noncomputable section
namespace FiniteMath.WalkMore

open Finset Filter Asymptotics
open scoped Classical Topology
open LazyWalk (Bit Step sign jump weight lazyMass pairMatrix)

variable {I N : Type} [Fintype I] {p γ : ℝ} {K : Set ℕ}

def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

theorem pairMass_pos (p : ℝ) : 0 < pairMass p := by
  unfold pairMass
  nlinarith [sq_nonneg (3*p-1)]

theorem solves_cast (A : Matrix N I ℚ) (b : N → ℚ) (x : I → Bit) :
    Solves A (fun j => (b j : ℝ)) x ↔ A.mulVec (fun i => (sign (x i) : ℚ)) = b := by
  rw [funext_iff]
  exact forall_congr' fun j => by rw [Rat.cast_inj]; rfl

theorem signMass_cast (A : Matrix N I ℚ) (b : N → ℚ) :
    signMass A (fun j => (b j : ℝ)) = LazyWalk.signMass A b := by
  rw [signMass, LazyWalk.signMass]
  congr 1
  rw [Fintype.card_subtype, sum_boole]
  congr 2
  exact filter_congr fun x _ => solves_cast A b x

theorem signMass_zero (A : Matrix N I ℚ) : signMass A 0 = LazyWalk.signMass A 0 := by
  rw [← signMass_cast]
  congr 1
  funext j
  simp

theorem lazyMass_nonneg (hp : 0 ≤ p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) :
    0 ≤ lazyMass p A :=
  sum_nonneg fun y _ => mul_nonneg
    (prod_nonneg fun i _ => LazyWalk.weight_nonneg hp hle (y i)) (by split <;> norm_num)

/-- The bound for a real target. A target that is not rational is never hit. -/
theorem comparison [Fintype N] (hp : 0 ≤ p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℝ) :
    signMass A b ≤ (1 / (2 * pairMass p)) ^ A.rank * lazyMass p A := by
  have hc := pairMass_pos p
  by_cases h : ∃ x : I → Bit, Solves A b x
  · obtain ⟨x, hx⟩ := h
    have hb : b = fun j => ((A.mulVec (fun i => (sign (x i) : ℚ)) j : ℚ) : ℝ) :=
      funext fun j => (hx j).symm
    rw [hb, signMass_cast, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity),
      mul_comm]
    exact LazyWalk.Exact.comparison hp hle A _
  · have : IsEmpty {x : I → Bit // Solves A b x} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    rw [signMass, Fintype.card_eq_zero, Nat.cast_zero, zero_div]
    exact mul_nonneg (by positivity) (lazyMass_nonneg hp hle A)

def Admits (p γ : ℝ) (K : Set ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℝ),
    A.rank ∈ K → signMass A b ≤ γ ^ A.rank * lazyMass p A

def AdmitsZero (p γ : ℝ) (K : Set ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ),
    A.rank ∈ K → signMass A 0 ≤ γ ^ A.rank * lazyMass p A

def spaceSign (V : Submodule ℚ (I → ℚ)) : ℝ :=
  (Fintype.card {x : I → Bit // (fun i => (sign (x i) : ℚ)) ∈ V} : ℝ) / 2 ^ Fintype.card I

def spaceLazy (p : ℝ) (V : Submodule ℚ (I → ℚ)) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if (fun i => (jump (y i) : ℚ)) ∈ V then 1 else 0)

def AdmitsSpaces (p γ : ℝ) (K : Set ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I : Type} [Fintype I] (V : Submodule ℚ (I → ℚ)),
    Module.finrank ℚ ((I → ℚ) ⧸ V) ∈ K →
      spaceSign V ≤ γ ^ Module.finrank ℚ ((I → ℚ) ⧸ V) * spaceLazy p V

theorem kernel_sign (A : Matrix N I ℚ) :
    spaceSign (LinearMap.ker A.mulVecLin) = signMass A 0 := by
  rw [spaceSign, signMass]
  congr 2
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have h : (0 : N → ℝ) = fun j => (((0 : N → ℚ) j : ℚ) : ℝ) := by funext j; simp
  rw [LinearMap.mem_ker, h, solves_cast, Matrix.mulVecLin_apply]

theorem kernel_lazy (p : ℝ) (A : Matrix N I ℚ) :
    spaceLazy p (LinearMap.ker A.mulVecLin) = lazyMass p A := by
  rw [spaceLazy, lazyMass]
  refine sum_congr rfl fun y _ => ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem kernel_codim (A : Matrix N I ℚ) :
    Module.finrank ℚ ((I → ℚ) ⧸ LinearMap.ker A.mulVecLin) = A.rank :=
  A.mulVecLin.quotKerEquivRange.finrank_eq.trans A.finrank_range_mulVecLin

theorem kernel_exists (V : Submodule ℚ (I → ℚ)) :
    ∃ A : Matrix (Fin (Module.finrank ℚ ((I → ℚ) ⧸ V))) I ℚ, LinearMap.ker A.mulVecLin = V := by
  let e := (Module.finBasis ℚ ((I → ℚ) ⧸ V)).equivFun
  refine ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ V.mkQ), ?_⟩
  rw [LinearMap.mulVecLin_toMatrix', LinearMap.ker_comp, LinearEquiv.ker,
    Submodule.comap_bot, Submodule.ker_mkQ]

theorem admits_zero (h : Admits p γ K) : AdmitsZero p γ K :=
  ⟨h.1, fun A hA => h.2 A 0 hA⟩

theorem spaces_iff : AdmitsSpaces p γ K ↔ AdmitsZero p γ K := by
  constructor
  · intro h
    refine ⟨h.1, fun A hA => ?_⟩
    have := h.2 (LinearMap.ker A.mulVecLin) (by rwa [kernel_codim])
    rwa [kernel_codim, kernel_sign, kernel_lazy] at this
  · intro h
    refine ⟨h.1, fun V hV => ?_⟩
    obtain ⟨A, hA⟩ := kernel_exists V
    have hr : A.rank = Module.finrank ℚ ((_ → ℚ) ⧸ V) := by rw [← kernel_codim, hA]
    have := h.2 A (by rwa [hr])
    rwa [hr, ← kernel_sign, ← kernel_lazy, hA] at this

theorem base_admits (hp : 0 ≤ p) (hle : p ≤ 1/32) (K : Set ℕ) :
    Admits p (1 / (2 * pairMass p)) K :=
  ⟨by have := pairMass_pos p; positivity, fun A b _ => comparison hp hle A b⟩

theorem base_least (hK : ∃ k ∈ K, 0 < k) (h : AdmitsZero p γ K) :
    1 / (2 * pairMass p) ≤ γ := by
  obtain ⟨k, hk, hk0⟩ := hK
  have hq := pairMass_pos p
  have hcmp := h.2 (pairMatrix k) (by rwa [LazyWalk.pair_rank])
  have hl : lazyMass p (pairMatrix k) = pairMass p ^ k := LazyWalk.pair_lazy_mass p k
  rw [signMass_zero, LazyWalk.pair_sign_mass, hl, LazyWalk.pair_rank, ← mul_pow] at hcmp
  have hb := le_of_pow_le_pow_left₀ hk0.ne' (mul_nonneg h.1 hq.le) hcmp
  rw [div_le_iff₀ (mul_pos two_pos hq)]
  linarith

theorem error_exact (p : ℝ) :
    1 / (2 * pairMass p) - (1/2 + 2*p + 5*p^2) = (8*p^3 - 30*p^4) / pairMass p := by
  have h := (pairMass_pos p).ne'
  field_simp
  unfold pairMass
  ring

theorem error_bounds (hp : 0 ≤ p) (hle : p ≤ 1/32) :
    8*p^3 ≤ (8*p^3 - 30*p^4) / pairMass p ∧
      (8*p^3 - 30*p^4) / pairMass p ≤ 8*p^3 + 2*p^4 := by
  have h := pairMass_pos p
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold pairMass
  have h4 : 0 ≤ p^4 := by positivity
  have h5 : 0 ≤ p^5 := by positivity
  have h6 : 0 ≤ p^6 := by positivity
  constructor
  · nlinarith [mul_nonneg h4 (sub_nonneg.mpr hle)]
  · nlinarith

end FiniteMath.WalkMore
