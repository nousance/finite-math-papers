module

public import FiniteMath.FiniteLaw.JSSBase
public import FiniteMath.Corank.Smooth

@[expose] public section

/-!
# Real mass and masked sums

The graph is sampled uniformly. The masks may use any nonnegative
real weights of total mass at most one. In particular, deleting masks
from a product distribution does not require renormalizing it.
-/

noncomputable section
namespace JSS

export Smooth (flag pr)

variable {X : Type*} [Fintype X]

def hitMass (μ : X → ℝ) (p : X → Prop) : ℝ := ∑ x, μ x * flag (p x)

lemma hitMass_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (p : X → Prop) :
    0 ≤ hitMass μ p :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (Smooth.flag_nonneg _)

lemma hitMass_mono {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {p p' : X → Prop} (h : ∀ x, p x → p' x) : hitMass μ p ≤ hitMass μ p' :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Smooth.flag_mono (h x)) (hμ x)

variable {q J b r : ℕ} [Fact q.Prime] {ι : Type}

def maskSum (a : ι → ℤ_[q]) (v : Fin b → G q J r) (x : Fin b → ι) : G q J r :=
  ∑ i, (PadicInt.toZModPow J (a (x i))).val • v i

def maskRow (a : ι → ℤ_[q]) (x : Fin b → ι) : Fin b → ZMod q :=
  fun i => PadicInt.toZMod (a (x i))

end JSS
