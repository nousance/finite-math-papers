module

public import Review.ExpansionProof.ExpansionWitness
public import Review.ExpansionProof.SquareRates

@[expose] public section

/-!
# Events, discrepancies and law sequences in the transfer theorem

The parameter t is the rank target. The side lengths are t+a and t+b,
the inherited square has side t+1, and the original cutoff is 2^(-h).
Both tails entering the point discrepancy keep the same h.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion
open scoped Topology

variable {m l a b h t : ℕ} {D : Bool} {ρ δ : ℕ → ℝ} {T : ℝ}

/-- Probability of the pair-free singular event on a square with the
specified entry law. -/
def sigma (n : ℕ) (r d : ℝ) : ℝ :=
  prob r (pos r d) (neg r d) (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x)

def unlisted (D : Bool) (h t a b : ℕ) (x : Sample m l) : Prop :=
  (realMat x).rank ≤ t ∧ ¬ eitherSide D ((1/2)^h) a b x

/-- The paper's D_t. -/
def outside (D : Bool) (h a b t : ℕ) (r d : ℝ) : ℝ :=
  prob r (pos r d) (neg r d) (unlisted D h t a b (m := t+a) (l := t+b))

def tailDelta (D : Bool) (h a b t : ℕ) (r d : ℝ) : ℝ :=
  prob r (pos r d) (neg r d) (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t) -
    sides D ((1/2)^h) (t+a) (t+b) a b r d

def pointDelta (D : Bool) (h a b t : ℕ) (r d : ℝ) : ℝ :=
  prob r (pos r d) (neg r d) (fun x : Sample (t+a) (t+b) => (realMat x).rank = t) -
    (sides D ((1/2)^h) (t+a) (t+b) a b r d -
      sides D ((1/2)^h) (t+a) (t+b) (a+1) (b+1) r d)

/-- Law sequences are indexed by t. A bounded positive shift in dimension
does not change the class. All probabilistic assumptions are eventual. -/
structure Admissible (D : Bool) (T : ℝ) (ρ δ : ℕ → ℝ) : Prop where
  budget : 0 ≤ T
  nonneg : ∀ᶠ t in atTop, 0 ≤ ρ t
  vanish : Tendsto ρ atTop (𝓝 0)
  bias : ∀ᶠ t : ℕ in atTop, (t:ℝ) * (δ t)^2 ≤ T
  grid : ∀ᶠ t in atTop, D = true ∨ ρ t = 0

namespace Admissible

theorem fair (D : Bool) : Admissible D 0 (fun _ => 0) (fun _ => 0) :=
  ⟨le_rfl, Eventually.of_forall fun _ => le_rfl, tendsto_const_nhds,
    Eventually.of_forall fun _ => by simp, Eventually.of_forall fun _ => Or.inr rfl⟩

theorem shift (H : Admissible D T ρ δ) (j : ℕ) :
    Admissible D T (fun t => ρ (t+j)) (fun t => δ (t+j)) := by
  have ht : Tendsto (fun t : ℕ => t+j) atTop atTop := tendsto_add_atTop_nat j
  refine ⟨H.budget, ht.eventually H.nonneg, H.vanish.comp ht, ?_, ht.eventually H.grid⟩
  filter_upwards [ht.eventually H.bias] with t h
  have he : (t:ℝ) ≤ ((t+j:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right t j
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans h

theorem window (H : Admissible D T ρ δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ρ t ≤ η ∧ (t:ℝ) * (δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0) :=
  H.nonneg.and ((H.vanish.eventually_le_const hη).and (H.bias.and H.grid))

theorem law (H : Admissible D T ρ δ) :
    ∀ᶠ t in atTop, 0 ≤ ρ t ∧ 0 ≤ pos (ρ t) (δ t) ∧ 0 ≤ neg (ρ t) (δ t) ∧
      ρ t + pos (ρ t) (δ t) + neg (ρ t) (δ t) = 1 := by
  filter_upwards [H.window zero_lt_one, Square.eventually_bias_small T] with t ht hs
  obtain ⟨hr, hr', hb, _⟩ := ht
  exact ⟨hr, pos_nonneg hr' (hs _ hb), neg_nonneg hr' (hs _ hb), pos_neg_sum _ _⟩

theorem square_bias (H : Admissible D T ρ δ) :
    ∀ᶠ t : ℕ in atTop, ((t+1:ℕ):ℝ) * (δ t)^2 ≤ 2*T := by
  filter_upwards [H.bias, eventually_ge_atTop 1] with t ht ht'
  have he : ((t+1:ℕ):ℝ) ≤ 2*t := by exact_mod_cast (show t+1 ≤ 2*t by omega)
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by norm_num))

end Admissible

end FiniteMath.Boundary.Converse
end
