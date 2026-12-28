module

public import Review.BinaryProductProof.Fibre
public import Review.BinaryProductProof.Parameters

@[expose] public section

/-! # Canonical signed incidence tables

Retain both orientations of every point and test. One block consists of
all sign words on s letters. The other has two orientations of each of k
isolated points. A test reads one signed letter from the word, and has
one independently chosen sign at each isolated point. -/

noncomputable section
namespace SignProjection.Model

abbrev Point (s k : ℕ) := (Fin s → Bool) ⊕ (Fin k × Bool)
abbrev Test (s k : ℕ) := (Fin s × Bool) × (Fin k → Bool)

def bit (b : Bool) : ℝ := if b then -1 else 1

def entry {s k : ℕ} (i : Point s k) (j : Test s k) : ℝ :=
  match i with
  | .inl v => bit (v j.1.1) * bit j.1.2
  | .inr e => bit e.2 * bit (j.2 e.1)

/-- Exact identification of signed tables by two bijections. -/
def Matches {I J : Type} (A : I → J → ℝ) (s k : ℕ) : Prop :=
  ∃ (u : Point s k ≃ I) (v : Test s k ≃ J), ∀ i j, A (u i) (v j) = entry i j

/-- Adjoin both orientations on each side of a reduced matrix. -/
def signedTable {I J : Type} (A : Matrix I J ℝ) (i : Bool × I) (j : Bool × J) : ℝ :=
  bit i.1 * (bit j.1 * A i.2 j.2)

def value (S : System) (i : S.I) (j : S.B) := j.val i

abbrev Direct (S : System) (s k : ℕ) := Matches (value S) s k
abbrev Reverse (S : System) (s k : ℕ) := Matches (fun j i => value S i j) s k

variable {s k : ℕ}

lemma bit_sign (b : Bool) : IsSign (bit b) := by
  cases b <;> simp [bit, IsSign]

lemma bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> norm_num [bit]

lemma bit_surj {x : ℝ} (hx : IsSign x) : ∃ b : Bool, bit b = x := by
  rcases hx with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

lemma card_points (s k : ℕ) : Fintype.card (Point s k) = 2^s + 2*k := by
  simp [Point, Nat.mul_comm]

lemma card_tests (s k : ℕ) : Fintype.card (Test s k) = 2*(s*2^k) := by
  simp [Test, Nat.mul_left_comm, Nat.mul_assoc]

lemma transport {I J I' J' : Type} {A : I → J → ℝ} {B : I' → J' → ℝ}
    (u : I ≃ I') (v : J ≃ J') (h : ∀ i j, B (u i) (v j) = A i j)
    (m : Matches A s k) : Matches B s k := by
  obtain ⟨a,b,e⟩ := m
  exact ⟨a.trans u,b.trans v,fun i j => (h _ _).trans (e i j)⟩

end SignProjection.Model
