module

public import Review.ExpansionProof.Converse

@[expose] public section

/-! # Transfer with the law and dimension hypotheses of Theorem 2 -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Topology Expansion

/-- The two errors in the finite expansion. The index is exactly the number
of columns. On the right the square inherits the law at n. -/
theorem transfer_sequence (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (D : Bool) (ρ δ : ℕ → ℝ) (hr : ∀ n, 0 ≤ ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hδ : BddAbove (Set.range fun n : ℕ => (n:ℝ) * δ n ^ 2))
    (hD : D = true ∨ ∀ n, ρ n = 0) :
    let B := (1/2:ℝ)^(a+b-1)
    let P := fun n => prob (m := n-b+a) (l := n) (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
    let Z₀ := fun n => sides D B (n-b+a) n a b (ρ n) (δ n)
    let Z₁ := fun n => sides D B (n-b+a) n (a+1) (b+1) (ρ n) (δ n)
    let Δ₀ := fun n => P n (fun x => (realMat x).rank ≤ n-b) - Z₀ n
    let Δ₁ := fun n => P n (fun x => (realMat x).rank = n-b) - (Z₀ n - Z₁ n)
    let S := limsup (fun n : ℕ => (sigma (n-b+1) (ρ n) (δ n)) ^ ((n:ℝ)⁻¹)) atTop
    (limsup (fun n : ℕ => |Δ₀ n| ^ ((n:ℝ)⁻¹)) atTop < B ↔ S < 1/2) ∧
    (limsup (fun n : ℕ => |Δ₁ n| ^ ((n:ℝ)⁻¹)) atTop < B ↔ S < 1/2) := by
  obtain ⟨T, hT⟩ := hδ
  have H : Admissible D (max T 0) ρ δ :=
    ⟨le_max_right _ _, Eventually.of_forall hr, hρ,
      Eventually.of_forall fun t => (hT (Set.mem_range_self t)).trans (le_max_left _ _),
      Eventually.of_forall fun t => hD.imp_right (fun h => h t)⟩
  have ht := tail_transfer (H.shift b) ha hb
  have hp := point_transfer (H.shift b) ha hb
  dsimp only
  rw [← limsup_nat_add (fun n : ℕ => (sigma (n-b+1) (ρ n) (δ n)) ^ ((n:ℝ)⁻¹)) b]
  constructor
  · rw [← limsup_nat_add _ b]
    conv_lhs =>
      lhs
      arg 1
      ext i
      rw [Nat.add_sub_cancel]
    simp only [Nat.add_sub_cancel]
    exact ht
  · rw [← limsup_nat_add _ b]
    conv_lhs =>
      lhs
      arg 1
      ext i
      rw [Nat.add_sub_cancel]
    simp only [Nat.add_sub_cancel]
    exact hp

end FiniteMath.Boundary.Converse
end
