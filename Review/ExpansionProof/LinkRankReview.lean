module

public import Review.ExpansionProof.LinkRankFour

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.RankFour

open Finset
open scoped Classical

/-! # Exact type counts at every positive rank and the first exceptions -/

open scoped Matrix

abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def board (x : Fin m → Fin n → Bool) : Board m n :=
  Matrix.of fun i j => if x i j then 1 else -1

/-- The least row equal to row i up to a global sign. -/
def firstRow (A : Board m n) (i : Fin m) : Fin m :=
  let cls := univ.filter fun j => A.row i = A.row j ∨ A.row i = -A.row j
  cls.min' ⟨i, by simp [cls]⟩

def types (A : Board m n) : ℕ := (univ.image (firstRow A)).card

def blocks (m a : ℕ) : ℕ := 2^(m-a) * Nat.stirlingSecond m a

def count (m n d : ℕ) (E : Board m n → Prop) : ℕ :=
  ((univ : Finset (Fin m → Fin n → Bool)).filter fun x =>
    (board x).rank = d ∧ E (board x)).card

def sector (m n d a b : ℕ) : ℕ :=
  count m n d fun A => types A = a ∧ types Aᵀ = b

def outside (m n d : ℕ) : ℕ :=
  count m n d fun A => d < types A ∧ d < types Aᵀ

def fullCount (d n : ℕ) : ℕ := count d n d (fun _ => True)

def fourth (m n : ℕ) : ℕ :=
  921600 * (blocks m 5 * blocks n 5 +
    2 * blocks m 5 * blocks n 6 + 2 * blocks m 6 * blocks n 5)

open Expansion

private theorem copy_iff (A : Board m n) (i j : Fin m) :
    Core.CopyAt (Submodule.span ℝ (Set.range A.col)) i j ↔
      A.row i = A.row j ∨ A.row i = -A.row j := by
  constructor
  · rintro ⟨b, hb⟩
    have h (k : Fin n) : A i k = Core.sign b * A j k :=
      hb (A.col k) (Submodule.subset_span ⟨_, rfl⟩)
    cases b
    · right
      funext k
      simpa [Core.sign, Review.ExpansionGeometry.sign] using h k
    · left
      funext k
      simpa [Core.sign, Review.ExpansionGeometry.sign] using h k
  · intro h
    have hx : ∃ b, ∀ k : Fin n, A i k = Core.sign b * A j k := by
      rcases h with h|h
      · refine ⟨true, fun k => ?_⟩
        simpa [Core.sign, Review.ExpansionGeometry.sign] using congrFun h k
      · refine ⟨false, fun k => ?_⟩
        simpa [Core.sign, Review.ExpansionGeometry.sign] using congrFun h k
    obtain ⟨b, hb⟩ := hx
    refine ⟨b, fun x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      exact hb k
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw, mul_add]
    | smul c z _ hz => simp [hz, mul_left_comm]

theorem types_eq (A : Board m n) : types A = Links.Fiber.types A := by
  let V := Submodule.span ℝ (Set.range A.col)
  have hc (i : Fin m) :
      (univ.filter fun j => A.row i = A.row j ∨ A.row i = -A.row j) = Lift.copyClass V i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Lift.mem_copyClass, V, copy_iff]
  have h : firstRow A = Lift.classRep V := by
    funext i
    simp only [firstRow, Lift.classRep, hc]
  unfold types
  rw [h]
  rfl

theorem sector_eq (m n d a b : ℕ) : sector m n d a b = Links.Fiber.sector m n d a b := by
  simp only [sector, types_eq]
  rfl

theorem outside_eq (m n d : ℕ) : outside m n d = Links.Fiber.outside m n d := by
  simp only [outside, types_eq]
  rfl

theorem full_eq (d n : ℕ) : fullCount d n = Links.Fiber.fullCount d n := by
  simp only [fullCount, count, and_true]
  rfl

end FiniteMath.Boundary.Verification.RankFour
end
