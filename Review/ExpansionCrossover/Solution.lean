module

public import Review.ExpansionProof.LinkCrossover
public import Review.ExpansionProof.LinkMotif

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Crossover

open Filter Finset Topology
open scoped Classical

/-! # A triple or two disjoint pairs

The samples are stored by columns. All ranks are over the reals.
The matrix law assigns probability ρ to zero. Conditional on a nonzero
entry the two signs have probabilities 1/2 + δ and 1/2 − δ.
-/

open scoped Matrix

abbrev Draw (n : ℕ) := Fin n → Fin n → Fin 3
abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def board {n : ℕ} (x : Draw n) : Board n :=
  Matrix.of fun i j => ((![0,1,-1] (x j i) : ℤ) : ℝ)

def rankTest (point : Bool) {n : ℕ} (x : Draw n) : Prop :=
  if point then (board x).rank + 2 = n else (board x).rank + 2 ≤ n

def probability {n : ℕ} (ρ δ : ℝ) (E : Draw n → Prop) : ℝ :=
  ∑ x : Draw n, if E x then ∏ j, ∏ i,
    ![ρ,(1-ρ)*(1/2+δ),(1-ρ)*(1/2-δ)] (x j i) else 0

def agree {n : ℕ} (A : Board n) (i j : Fin n) : Prop :=
  (∀ l, A i l = A j l) ∨ (∀ l, A i l = -A j l)

def triple {n : ℕ} (A : Board n) : Prop :=
  ∃ e : Fin 3 ↪ Fin n, agree A (e 0) (e 1) ∧ agree A (e 0) (e 2)

def twoPairs {n : ℕ} (A : Board n) : Prop :=
  ∃ e : Fin 4 ↪ Fin n, agree A (e 0) (e 1) ∧ agree A (e 2) (e 3)

def hasTriple {n : ℕ} (x : Draw n) : Prop := triple (board x) ∨ triple (board x)ᵀ
def hasPairs {n : ℕ} (x : Draw n) : Prop := twoPairs (board x) ∨ twoPairs (board x)ᵀ

def total (point : Bool) (n : ℕ) (ρ δ : ℝ) : ℝ :=
  probability ρ δ (rankTest (n := n) point)

def joint (point : Bool) (n : ℕ) (ρ δ : ℝ) (E : Draw n → Prop) : ℝ :=
  probability ρ δ (fun x => rankTest point x ∧ E x)

def T (n : ℕ) (ρ δ : ℝ) : ℝ :=
  let a := (1-ρ)*(1/2+δ)
  let b := (1-ρ)*(1/2-δ)
  2 * (n.choose 3 : ℝ) * ((ρ^3 + a^3 + b^3)^n + 3 * (ρ^3 + a*b*(a+b))^n)

def P (n : ℕ) (ρ δ : ℝ) : ℝ :=
  let a := (1-ρ)*(1/2+δ)
  let b := (1-ρ)*(1/2-δ)
  6 * (n.choose 4 : ℝ) * ((ρ^2 + a^2 + b^2)^n + (ρ^2 + 2*a*b)^n)^2

def threshold (t : ℝ) : ℝ :=
  (Real.exp (12*t) + 3 * Real.exp (-4*t)) / (3 * Real.cosh (4*t)^2)

/-- The error is below the 1/4 base for the total and both actual joint events. -/
theorem finite_split (L : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ L → ∀ point : Bool,
      |total point n ρ δ - (T n ρ δ + P n ρ δ)| ≤ γ^n ∧
      |joint point n ρ δ hasTriple - T n ρ δ| ≤ γ^n ∧
      |joint point n ρ δ hasPairs - P n ρ δ| ≤ γ^n ∧
      |joint point n ρ δ (fun x => hasTriple x ∨ hasPairs x) - (T n ρ δ + P n ρ δ)| ≤ γ^n := by
  have h3 (n : ℕ) : @hasTriple n = Links.Crossover.support (n := n) 3 :=
    funext fun x => propext (Links.seen_three_iff x).symm
  have h4 (n : ℕ) : @hasPairs n = Links.Crossover.support (n := n) 4 :=
    funext fun x => propext (Links.seen_four_iff x).symm
  simp only [h3,h4]
  exact Links.Crossover.support_error L

#print axioms finite_split

/-- Both mechanisms contribute on the same scale. Their intersection is smaller. -/
theorem window_limit (point : Bool) {ρ δ : ℕ → ℝ} {y t : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    let q := Real.exp (-y)
    let a := q^3 / 3 * (Real.exp (12*t) + 3 * Real.exp (-4*t))
    let b := q^4 * Real.cosh (4*t)^2
    Tendsto (fun n => (4:ℝ)^n * total point n (ρ n) (δ n)) atTop (𝓝 (a+b)) ∧
    Tendsto (fun n => (4:ℝ)^n * joint point n (ρ n) (δ n) hasTriple) atTop (𝓝 a) ∧
    Tendsto (fun n => (4:ℝ)^n * joint point n (ρ n) (δ n) hasPairs) atTop (𝓝 b) ∧
    Tendsto (fun n => (4:ℝ)^n * joint point n (ρ n) (δ n)
      (fun x => hasTriple x ∧ hasPairs x)) atTop (𝓝 0) := by
  have h3 (n : ℕ) : @hasTriple n = Links.Crossover.support (n := n) 3 :=
    funext fun x => propext (Links.seen_three_iff x).symm
  have h4 (n : ℕ) : @hasPairs n = Links.Crossover.support (n := n) 4 :=
    funext fun x => propext (Links.seen_four_iff x).symm
  simp only [h3,h4]
  exact Links.Crossover.scaled point hw ht

#print axioms window_limit

/-- The denominator is eventually positive. Ties occur at q = threshold t. -/
theorem conditional_shares (point : Bool) {ρ δ : ℕ → ℝ} {y t : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    let q := Real.exp (-y)
    (∀ᶠ n in atTop, 0 < total point n (ρ n) (δ n)) ∧
    Tendsto (fun n => joint point n (ρ n) (δ n) hasTriple /
      total point n (ρ n) (δ n)) atTop (𝓝 (threshold t / (q + threshold t))) ∧
    Tendsto (fun n => joint point n (ρ n) (δ n) hasPairs /
      total point n (ρ n) (δ n)) atTop (𝓝 (q / (q + threshold t))) ∧
    Tendsto (fun n => joint point n (ρ n) (δ n) (fun x => hasTriple x ∧ hasPairs x) /
      total point n (ρ n) (δ n)) atTop (𝓝 0) := by
  have h3 (n : ℕ) : @hasTriple n = Links.Crossover.support (n := n) 3 :=
    funext fun x => propext (Links.seen_three_iff x).symm
  have h4 (n : ℕ) : @hasPairs n = Links.Crossover.support (n := n) 4 :=
    funext fun x => propext (Links.seen_four_iff x).symm
  simp only [h3,h4]
  exact Links.Crossover.shares point hw ht

#print axioms conditional_shares

/-- The centered case keeps the signs unbiased at the scale of the window. -/
theorem centered_shares (point : Bool) {ρ δ : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => joint point n (ρ n) (δ n) hasTriple /
      total point n (ρ n) (δ n)) atTop (𝓝 (4/7)) ∧
    Tendsto (fun n => joint point n (ρ n) (δ n) hasPairs /
      total point n (ρ n) (δ n)) atTop (𝓝 (3/7)) := by
  have h3 (n : ℕ) : @hasTriple n = Links.Crossover.support (n := n) 3 :=
    funext fun x => propext (Links.seen_three_iff x).symm
  have h4 (n : ℕ) : @hasPairs n = Links.Crossover.support (n := n) 4 :=
    funext fun x => propext (Links.seen_four_iff x).symm
  simp only [h3,h4]
  exact Links.Crossover.centered point hw ht

#print axioms centered_shares

/-- The sign of the advantage and the unbiased threshold. -/
theorem triple_majority (y t : ℝ) :
    threshold 0 = 4/3 ∧
    (1/2 < threshold t / (Real.exp (-y) + threshold t) ↔ Real.exp (-y) < threshold t) ∧
    (threshold t / (Real.exp (-y) + threshold t) = 1/2 ↔ Real.exp (-y) = threshold t) := by
  change Links.criticalQ 0 = _ ∧
    (1/2 < Links.criticalQ t / (Real.exp (-y) + Links.criticalQ t) ↔ _) ∧
    (Links.criticalQ t / (Real.exp (-y) + Links.criticalQ t) = 1/2 ↔ _)
  rw [← Links.triple_share]
  exact ⟨Links.criticalQ_zero, Links.triple_majority_iff y t, Links.share_tie_iff y t⟩

#print axioms triple_majority

end FiniteMath.Boundary.Verification.Crossover
end
