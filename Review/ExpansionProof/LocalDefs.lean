module

public import Review.ExpansionProof.Law

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical Matrix

variable {m l t a b s s' : ℕ}

def realMat (x : Sample m l) : Matrix (Fin m) (Fin l) ℝ :=
  (mat x).map (Int.castRingHom ℝ)

theorem realMat_transpose (x : Sample m l) : realMat (transpose x) = (realMat x)ᵀ := rfl

/-- A set of at most a s rows with rank defect at least a. -/
def rowLocal (a s : ℕ) (x : Sample m l) : Prop :=
  ∃ I : Finset (Fin m), I.card ≤ a * s ∧
    ((realMat x).submatrix (fun i : ↥I => i.val) id).rank + a ≤ I.card

def unbordered (t s : ℕ) (x : Sample m l) : Prop :=
  (realMat x).rank ≤ t ∧ ¬ rowLocal 1 s x ∧ ¬ rowLocal 1 s (transpose x)

def unlocalized (t a b s : ℕ) (x : Sample m l) : Prop :=
  (realMat x).rank ≤ t ∧ ¬ rowLocal a s x ∧ ¬ rowLocal b s (transpose x)

/-- A predicted row is a fixed function of s row labels in each column.
The deleted position is filled by zero before reading these labels. -/
def forecast (i : Fin (m+1)) (w : Fin s → Fin (m+1)) (f : Word s → Fin 3)
    (y : Sample m l) : Word l :=
  fun j => f (fun k => Fin.insertNth (α := fun _ => Fin 3) i 0 (y j) (w k))

theorem rowLocal_mono {x : Sample m l} (h : s ≤ s') :
    rowLocal a s x → rowLocal a s' x := by
  rintro ⟨I, hI, hr⟩
  exact ⟨I, hI.trans (Nat.mul_le_mul_left a h), hr⟩

theorem unlocalized_anti {x : Sample m l} (h : s ≤ s') :
    unlocalized t a b s' x → unlocalized t a b s x := by
  rintro ⟨h₀, h₁, h₂⟩
  exact ⟨h₀, mt (rowLocal_mono h) h₁, mt (rowLocal_mono h) h₂⟩

theorem unbordered_anti {x : Sample m l} (h : s ≤ s') :
    unbordered t s' x → unbordered t s x :=
  unlocalized_anti (a := 1) (b := 1) h

theorem unlocalized_transpose {x : Sample m l} (hx : unlocalized t a b s x) :
    unlocalized t b a s (transpose x) :=
  ⟨by rw [realMat_transpose, Matrix.rank_transpose]; exact hx.1, hx.2.2, hx.2.1⟩

def UnlocalizedTail : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ,
  ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < ρ₀ ∧
  ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
    prob ρ (pos ρ δ) (neg ρ δ) (unlocalized (m := t+a) (l := t+b) t a b s) ≤ c^t

end FiniteMath.Boundary
end
