module

public import Review.BallsGroupsProof.Profile

@[expose] public section

/-! # Both sides -/

noncomputable section
namespace BallsGroup
open Finset
open BallsStrip (tables)
open scoped Classical

variable {n d h : ℕ}

def view (side : Bool) (X : Table n) : Table n := if side then X else fun i j => X j i

lemma prob_view (side : Bool) (E : Table n → Prop) : BallsNormal.prob n d (fun X => E (view side X)) = BallsNormal.prob n d E := by
  cases side
  · unfold BallsNormal.prob
    congr 2
    have t : ∀ X : Table n, X ∈ tables n d → (fun i j => X j i) ∈ tables n d := fun X hX => by
      have := (mem_filter.1 hX).2
      exact mem_filter.2 ⟨mem_univ _, this.2, this.1⟩
    refine card_nbij' (fun X i j => X j i) (fun X i j => X j i) (fun X hX => ?_) (fun X hX => ?_) (fun _ _ => rfl) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hX)
      exact mem_coe.2 (mem_filter.2 ⟨t X h1, h2⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hX)
      exact mem_coe.2 (mem_filter.2 ⟨t X h1, h2⟩)
  · rfl

theorem frequency_sides {η : ℝ} (hη : 0 < η) (h : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ → ∀ side : Bool,
      BallsNormal.prob n d (fun X => ¬ Frequent h (d / n) ρ (view side X)) ≤ Real.exp (-(n : ℝ) ^ (3 / 4 - ε)) := by
  obtain ⟨n₀, H⟩ := frequency hη h hε
  exact ⟨n₀, fun n d hn d1 d2 G _ ρ hρ side => by rw [prob_view side fun X => ¬ Frequent h (d / n) ρ X]; exact H n d hn d1 d2 G ρ hρ⟩

theorem profile_sides {η : ℝ} (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ →
      ∀ side : Bool, BallsNormal.prob n d (fun X => ∃ I ∈ places ρ h, ε * Real.sqrt (n * Real.log n) < |M h (d / n) f ρ (view side X) I|) ≤ δ := by
  obtain ⟨n₀, H⟩ := profile_small hη hf hε hδ
  exact ⟨n₀, fun n d hn d1 d2 G _ ρ hρ side => by
    rw [prob_view side fun X => ∃ I ∈ places ρ h, ε * Real.sqrt (n * Real.log n) < |M h (d / n) f ρ X I|]; exact H n d hn d1 d2 G ρ hρ⟩

end BallsGroup
