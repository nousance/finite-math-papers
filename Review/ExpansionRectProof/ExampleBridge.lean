module

public import Review.ExpansionRectProof.ExampleStatement
public import Review.ExpansionRectProof.Example
public import Review.ExpansionProof.OneReview
public import Review.ExpansionProof.Singularity

@[expose] public section

/-! # The example statements in the language of the library -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectExample.Bridge

open Filter Module Finset FiniteMath.Boundary FiniteMath.Boundary.Expansion
open scoped Classical

variable {m n k : ℕ} {ρ δ θ : ℝ} {D : Bool}

theorem fair_eq (V : Space m) : fairMass V = fair V := rfl

theorem admissible_iff (V : Space m) : Admissible D θ k V ↔ listed D θ k V :=
  Boundary.Verification.Rectangles.FiniteSum.admissible_iff V

theorem mass_eq (V : Space m) : mass ρ δ V = actual ρ (pos ρ δ) (neg ρ δ) V :=
  Boundary.Verification.Rectangles.FiniteSum.mass_eq ρ δ V

theorem probability_eq (P : ℕ → Prop) : rankProbability m n ρ δ P =
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => P (realMat x).rank) :=
  Boundary.Verification.Rectangles.FiniteSum.probability_eq m n ρ δ P

theorem represents_Z (D : Bool) (θ : ℝ) :
    Represents D θ (fun m k l ρ δ => Z D θ m k l ρ (pos ρ δ) (neg ρ δ)) :=
  Boundary.Verification.Rectangles.FiniteSum.represents_Z D θ

/-- All valid choices of the finite sum agree. -/
theorem represents_eq {Z' : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ} (h : Represents D θ Z') (m k l : ℕ) (ρ δ : ℝ) :
    Z' m k l ρ δ = Z D θ m k l ρ (pos ρ δ) (neg ρ δ) := by
  obtain ⟨L, w, hL⟩ := (h m k).1
  exact ((h m k).2 L w hL l ρ δ).trans ((represents_Z D θ m k).2 L w hL l ρ δ).symm

theorem weights {L : Finset (Space m)} {α : Space m → ℝ} (h : WeightedList D θ k L α)
    (i : Witness D θ m k) : α (space i) = w i :=
  congrFun (Boundary.Verification.Rectangles.FiniteSum.weights_eq h) i

theorem copy_iff (V : Space n) (d : ℕ) : V ∈ Partition.family n d ↔
    ∃ (k : ℕ) (f : Fin n → Fin k) (e : Fin n → Bool),
      k + d = n ∧ Function.Surjective f ∧ copySpace f e = V := by
  rw [Partition.mem_family]
  constructor
  · rintro ⟨k, C, hk, rfl⟩
    refine ⟨k, C.block, C.orient, hk, fun j => ⟨C.rep j, C.block_rep j⟩, ?_⟩
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨z, (funext hz).symm⟩, fun ⟨z, hz⟩ => ⟨z, fun i => (congrFun hz i).symm⟩⟩
  · rintro ⟨k, f, e, hk, hf, rfl⟩
    choose g hg using hf
    let C : Core.SignedCopy n k :=
      { block := f
        rep := g
        orient := fun i => e i == e (g (f i))
        block_rep := hg
        orient_rep := fun j => by rw [hg]; exact beq_self_eq_true _ }
    refine ⟨k, C, hk, ?_⟩
    have hs (a b : Bool) (c : ℝ) :
        Core.sign (a == b) * ((if b then 1 else -1) * c) = (if a then 1 else -1) * c := by
      cases a <;> cases b <;> simp [Core.sign, Review.ExpansionGeometry.sign]
    have hs' (b : Bool) (c : ℝ) : (if b then (1:ℝ) else -1) * ((if b then 1 else -1) * c) = c := by
      cases b <;> simp
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨fun j => (if e (g j) then 1 else -1) * z j, fun i => ?_⟩
      have := hs (e i) (e (g (f i))) ((if e (g (f i)) then 1 else -1) * z (f i))
      rw [hs'] at this
      exact this
    · rintro ⟨z, hz⟩
      refine ⟨fun j => (if e (g j) then 1 else -1) * z j, funext fun i => ?_⟩
      exact (hs (e i) (e (g (f i))) (z (f i))).trans (hz i).symm

end FiniteMath.Verification.ExpansionRectExample.Bridge
end
