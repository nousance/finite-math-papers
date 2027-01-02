module

public import Review.BallsTiltProof.Cost
public import Review.BallsAbsenceProof.Main

@[expose] public section

/-! Tilting the law of the fillings of the groups. -/

noncomputable section
namespace BallsTilt
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {n : ℕ} {k : G → ℕ}

/-- The tables: a binary matrix with n columns for each group g, with k g rows. -/
abbrev Tab (k : G → ℕ) (n : ℕ) := ∀ g, Fin (k g) → Fin n → Bool

/-- The fillings of the group g: column totals T g and all row sums d. -/
abbrev Filling (k : G → ℕ) (T : G → Fin n → ℕ) (d : ℕ) (g : G) :=
  {y : Fin (k g) → Fin n → Bool // (∀ j, #{i | y i j = true} = T g j) ∧ ∀ i, #{j | y i j = true} = d}

/-- The possible tables after a new draw of the column j in the groups F, with the same totals. -/
def Redraw (T : G → Fin n → ℕ) (F : Finset G) (j : Fin n) (y y' : Tab k n) : Prop :=
  (∀ g j, #{i | y' g i j = true} = T g j) ∧ (∀ g, g ∉ F → y' g = y g) ∧ ∀ g i j', j' ≠ j → y' g i j' = y g i j'

/-- The smallest value of D after a new draw of the column j. -/
def lowest (T : G → Fin n → ℕ) (D : Tab k n → ℝ) (F : Finset G) (j : Fin n) (y : Tab k n) : ℝ := sInf (D '' {y' | Redraw T F j y y'})

variable {T : G → Fin n → ℕ} {d : ℕ}

/-- The table with the groups F given by the draws and the others by y₀. -/
def join (F : Finset G) (y₀ : Tab k n) (ω : Fin n → ∀ g : F, Fin (k g) → Bool) : Tab k n :=
  fun g i j => if h : g ∈ F then ω j ⟨g, h⟩ i else y₀ g i j

lemma draw_pos {F : Finset G} {j : Fin n} {z : ∀ g : F, Fin (k g) → Bool} (h : 0 < draw (Γ := F) (k := fun g => k g) (fun g => T g) j z) (g : F) :
    #{i | z g i = true} = T g j := by
  by_contra h1
  have : draw (Γ := F) (k := fun g => k g) (fun g => T g) j z = 0 := by
    unfold draw
    refine prod_eq_zero (mem_univ g) (ite_eq_right ?_)
    rw [BallsFill.mem_words]; exact h1
  linarith

/-- The hypothesis on the decreases, for the draws. -/
lemma drop_of (hT : ∀ g j, T g j ≤ k g) {D : Tab k n → ℝ} {F : Finset G} {y₀ : Tab k n} (h₀ : ∀ g j, #{i | y₀ g i j = true} = T g j) {V : ℝ}
    (hV : ∀ y : Tab k n, (∀ g j, #{i | y g i j = true} = T g j) → (∀ g, g ∉ F → y g = y₀ g) → ∑ j, (D y - lowest T D F j y) ^ 2 ≤ V) :
    Drop (draw (Γ := F) (k := fun g => k g) (fun g => T g)) (fun ω => D (join F y₀ ω)) (fun j ω => lowest T D F j (join F y₀ ω)) V := by
  have tot : ∀ ω : Fin n → ∀ g : F, Fin (k g) → Bool, (∀ j, 0 < draw (Γ := F) (k := fun g => k g) (fun g => T g) j (ω j)) →
      ∀ g j, #{i | join F y₀ ω g i j = true} = T g j := by
    intro ω hω g j
    unfold join
    by_cases hg : g ∈ F
    · simp only [hg, dite_true]; exact draw_pos (hω j) ⟨g, hg⟩
    · simp only [hg, dite_false]; exact h₀ g j
  have off : ∀ (ω : Fin n → ∀ g : F, Fin (k g) → Bool) g, g ∉ F → join F y₀ ω g = y₀ g := by
    intro ω g hg; funext i j; simp [join, hg]
  refine ⟨by convert draw_law (Γ := F) (k := fun g : F => k g) (T := fun g : F => T g) (fun g j => hT g j), fun j ω z => ?_, fun ω hω j => ?_, fun ω hω => hV _ (tot ω hω) (off ω)⟩
  · unfold lowest
    congr 2
    ext y'
    simp only [Set.mem_ofPred_eq, Redraw]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · refine forall₂_congr fun g hg => ?_
      rw [off _ g hg, off _ g hg]
    · refine forall₄_congr fun g i j' hj => ?_
      unfold join; rw [Function.update_of_ne hj]
  · refine csInf_le (Set.toFinite _).bddBelow ⟨_, ⟨tot ω hω, fun g _ => rfl, fun _ _ _ _ => rfl⟩, rfl⟩

end BallsTilt
