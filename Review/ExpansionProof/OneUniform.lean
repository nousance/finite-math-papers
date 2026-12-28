module

public import Review.ExpansionProof.OneFamily

@[expose] public section

/-! # All rectangles above the column scale -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Filter Expansion
open scoped Classical

/-- For each real cutoff, the column defects strictly beyond it form
an upper interval of positive integers. -/
theorem first_defect {θ : ℝ} (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ (1/2:ℝ)^b < θ ∧ ∀ k : ℕ, 0 < k → (1/2:ℝ)^k < θ → b ≤ k := by
  have he : ∃ k : ℕ, 0 < k ∧ (1/2:ℝ)^k < θ := by
    obtain ⟨k, h⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1/2:ℝ) < 1)
    exact ⟨k+1, by omega,
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt h⟩
  exact ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun _ hk h => Nat.find_min' he ⟨hk, h⟩⟩

/-- The same ambient dimensions and the same cutoff in both row sums. -/
def rowFormulas (D : Bool) (θ : ℝ) (m n t : ℕ) (ρ δ z : ℝ) : Prop :=
  let a := m-t
  let Z₀ := Z D θ m a n ρ (pos ρ δ) (neg ρ δ)
  let Z₁ := Z D θ m (a+1) n ρ (pos ρ δ) (neg ρ δ)
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank ≤ t) - Z₀| ≤ z ∧
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank = t) - (Z₀ - Z₁)| ≤ z

theorem rowFormulas_of_gaps {D : Bool} {θ ρ δ z : ℝ} {m n t : ℕ} (ht : t ≤ m)
    (h : |rowGap D θ m n (m-t) ρ δ| + |rowGap D θ m n (m-t+1) ρ δ| ≤ z) :
    rowFormulas D θ m n t ρ δ z := by
  have hle : (fun x : Sample m n => (realMat x).rank + (m-t) ≤ m) =
      (fun x => (realMat x).rank ≤ t) := funext fun _ => propext (by omega)
  have he :
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank = t) =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank ≤ t) -
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank + (m-t+1) ≤ m) := by
    simp only [prob, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> first | omega | simp
  unfold rowGap at h
  rw [hle] at h
  unfold rowFormulas
  dsimp only
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h, ?_⟩
  rw [he, sub_sub_sub_comm]
  exact (abs_sub _ _).trans h

/-- One base and zero window work for both rank events, all positive row
defects, and all column defects whose pivot mass is below the cutoff.
There is no lower bound on the growth of the rank target. -/
theorem uniform_rows (D : Bool) (T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Uniform D θ T (fun n ρ δ z => ∀ m t : ℕ, t < m → t < n → (1/2:ℝ)^(n-t) < θ →
      rowFormulas D θ m n t ρ δ z) := by
  obtain ⟨b, hb, hbθ, hmin⟩ := first_defect hθ
  obtain ⟨c, ε, hc, hcθ, hε, hε', he⟩ := all_tails b hb T D hbθ
  obtain ⟨γ, hγ, hγθ, hm⟩ := double_cost hc hc hcθ hcθ
  refine ⟨γ, ε, hγ, hγθ, hε, hε', ?_⟩
  filter_upwards [he, hm] with n hn hmerge ρ δ hρ hρε hδ hD z hz m t htm htn hcut
  have hh := hmin (n-t) (by omega) hcut
  have h := hn ρ δ hρ hρε hδ hD (c^n) le_rfl
  exact rowFormulas_of_gaps htm.le
    ((add_le_add (h m (m-t) (by omega) (by omega)) (h m (m-t+1) (by omega) (by omega))).trans
      (hmerge.trans hz))

end FiniteMath.Boundary.OneSide
end
