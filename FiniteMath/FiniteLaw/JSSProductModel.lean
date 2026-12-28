module

public import FiniteMath.FiniteLaw.JSSProductAtoms
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# An independent statement of the fixed-corank conjecture

There are two product spaces. The first draws a real entry at every
ordered pair of indices. The second draws k+1 real samples and checks
agreement of all pairs. Rank deficiency is the dimension of the kernel
of the map given by matrix-vector multiplication over the reals.
-/

noncomputable section
open MeasureTheory Filter Finset Matrix
open scoped Classical
namespace JSSClient

abbrev Cell (n : ℕ) := Fin n × Fin n

def matrix {n : ℕ} (x : Cell n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x (i,j)

def deficient (n k : ℕ) : Set (Cell n → ℝ) :=
  {x | k ≤ Module.finrank ℝ (LinearMap.ker (matrix x).mulVecLin)}

def tail (μ : Measure ℝ) (n k : ℕ) : ℝ :=
  (draw (Cell n) μ).real (deficient n k)

def agree (k : ℕ) : Set (Fin (k+1) → ℝ) :=
  {x | ∀ i j, x i = x j}

def collision (μ : Measure ℝ) (k : ℕ) : ℝ :=
  (draw (Fin (k+1)) μ).real (agree k)

/-- The finite weighted statement expected from the separate rank proof. -/
def WeightedClaim : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℝ), Function.Injective a →
    ∀ w : ι → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ M : Matrix (Fin n) (Fin n) ι,
        if (M.map a).rank + k ≤ n then ∏ i, ∏ j, w (M i j) else 0) ≤
      ((∑ i, if a i = 0 then w i else 0) + ε) ^ (k*n) + ((∑ i, w i ^ (k+1)) + ε) ^ n

/-- Conjecture 1.3 of Jain, Sah and Sawhney (1.2 in arXiv v1) in the product model.
The cutoff can depend on the real-valued law, the corank threshold and the tolerance. -/
def ProductClaim : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], FiniteLaw μ →
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      tail μ n k ≤ (μ.real {0} + ε) ^ (k*n) + (collision μ k + ε) ^ n

theorem rank_nullity {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    k ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) ↔ A.rank + k ≤ n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h
  simp only [← Matrix.finrank_range_mulVecLin]
  omega

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] {a : ι → ℝ}

theorem zero_atom (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1) :
    μ.real {0} = ∑ i, if a i = 0 then μ.real {a i} else 0 := by
  simpa using real_event ha hs {0}

theorem collision_moment (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1) (k : ℕ) :
    collision μ k = ∑ i, μ.real {a i} ^ (k+1) := by
  unfold collision
  rw [word_probability _ ha hs]
  let e : ι → Fin (k+1) → ι := fun i _ => i
  have he : Function.Injective e := fun _ _ h => congrFun h 0
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro x hx
    refine ite_eq_right fun h => ?_
    exact hx ⟨x 0, funext fun i => ha (h 0 i)⟩
  · intro i
    rw [ite_eq_left (show word (Fin (k+1)) a (e i) ∈ agree k from fun _ _ => rfl)]
    simp [e]

theorem tail_weighted (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1) (n k : ℕ) :
    tail μ n k = ∑ M : Matrix (Fin n) (Fin n) ι,
      if (M.map a).rank + k ≤ n then ∏ i, ∏ j, μ.real {a (M i j)} else 0 := by
  unfold tail
  rw [word_probability _ ha hs]
  let e := (Equiv.curry (Fin n) (Fin n) ι).trans Matrix.of
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  have he : word (Cell n) a x ∈ deficient n k ↔ ((e x).map a).rank + k ≤ n :=
    rank_nullity (matrix (word (Cell n) a x))
  by_cases hx : ((e x).map a).rank + k ≤ n
  · rw [ite_eq_left (he.mpr hx), ite_eq_left hx]
    exact Fintype.prod_prod_type (fun p : Cell n => μ.real {a (x p)})
  · rw [ite_eq_right (mt he.mp hx), ite_eq_right hx]

theorem products_measurable (hf : FiniteLaw μ) (n k : ℕ) :
    NullMeasurableSet (deficient n k) (draw (Cell n) μ) ∧
    NullMeasurableSet (agree k) (draw (Fin (k+1)) μ) := by
  obtain ⟨S,_,hs⟩ := enumerate hf
  have ha : Function.Injective (fun i : ↥S => i.val) := Subtype.val_injective
  exact ⟨nullMeasurable_event (word_inj _ ha) (word_sum _ hs) _,
    nullMeasurable_event (word_inj _ ha) (word_sum _ hs) _⟩

/-- The only external premise is the weighted inequality. -/
theorem product_of_weighted (h : WeightedClaim) : ProductClaim := by
  intro μ _ hf k hk ε hε
  obtain ⟨S,hpos,hs⟩ := enumerate hf
  let a : ↥S → ℝ := fun i => i.val
  have ha : Function.Injective a := Subtype.val_injective
  let w : ↥S → ℝ := fun i => μ.real {a i}
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h a ha w hpos hs k hk ε hε)
  refine ⟨N,fun n hn => ?_⟩
  rw [tail_weighted ha hs, zero_atom ha hs, collision_moment ha hs]
  exact hN n hn

end JSSClient
