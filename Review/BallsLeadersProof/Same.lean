module

public import Review.BallsWeightsProof.Answer
public import Review.BallsConcentrateProof.Uniform

@[expose] public section

/-! Permutations and transposition keep the size of the ball; best signs exist; the ratio for signs of bits. -/

noncomputable section
namespace BallsLeaders
open Finset Matrix BallsWeights
open BallsSigns (Table difference signs Signs)
open BallsConc (HalfFull errs Best)
open scoped Classical
open BallsRect (A Q P z)

variable {r n : ℕ}

/-- Equal up to permutations of the rows and of the columns. -/
def Same (X Y : Table n) : Prop := ∃ e f : Equiv.Perm (Fin n), ∀ i j, X i j = Y (e i) (f j)

/-- Equal up to permutations and transposition. -/
def Equivalent (X Y : Table n) : Prop := Same X Y ∨ Same (fun j i => X i j) Y

theorem Same.symm {X Y : Table n} (h : Same X Y) : Same Y X := by
  obtain ⟨e, f, h⟩ := h
  exact ⟨e.symm, f.symm, fun i j => by rw [h]; simp⟩

theorem Same.trans {X Y Z : Table n} (h : Same X Y) (h' : Same Y Z) : Same X Z := by
  obtain ⟨e, f, h⟩ := h; obtain ⟨e', f', h'⟩ := h'
  exact ⟨e.trans e', f.trans f', fun i j => by rw [h, h']; rfl⟩

theorem ball_in {X Y : Table n} {e f : Equiv.Perm (Fin n)} (h : ∀ i j, X i j = Y (e i) (f j)) {Z : Table n}
    (hZ : Z ∈ ball r Y) : (fun i j => Z (e i) (f j)) ∈ ball r X := by
  obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hZ).2
  have pull (g : Equiv.Perm (Fin n)) (p : Fin n → Bool) : #{j | p (g j) = true} = #{j | p j = true} := by
    refine card_nbij' g g.symm ?_ ?_ ?_ ?_ <;> intro x hx <;> simp at hx ⊢ <;> exact hx
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, fun j => ?_, ?_⟩
  · simp only [h]
    rw [pull f (fun j => Z (e i) j), pull f (fun j => Y (e i) j)]; exact h1 _
  · simp only [h]
    rw [pull e (fun i => Z i (f j)), pull e (fun i => Y i (f j))]; exact h2 _
  · have : difference (fun i j => Z (e i) (f j)) X = (difference Z Y).submatrix e f := by
      ext i j; simp [difference, h]
    rw [this, rank_submatrix]; exact h3

theorem ball_same {X Y : Table n} (h : Same X Y) : #(ball r X) = #(ball r Y) := by
  have key {X Y : Table n} (h : Same X Y) : #(ball r Y) ≤ #(ball r X) := by
    obtain ⟨e, f, h⟩ := h
    refine card_le_card_of_injOn (fun Z i j => Z (e i) (f j)) (fun Z hZ => ball_in h hZ) ?_
    intro Z _ Z' _ hh
    funext i j
    have := congr_fun (congr_fun hh (e.symm i)) (f.symm j)
    simpa using this
  exact le_antisymm (key h.symm) (key h)

theorem ball_tr (X : Table n) : #(ball r fun j i => X i j) = #(ball r X) := by
  have key (X : Table n) : #(ball r X) ≤ #(ball r fun j i => X i j) := by
    refine card_le_card_of_injOn (fun Z i j => Z j i) (fun Z hZ => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hZ).2
      refine mem_filter.mpr ⟨mem_univ _, h2, h1, ?_⟩
      have : difference (fun i j => Z j i) (fun j i => X i j) = (difference Z X)ᵀ := by
        ext i j; simp [difference]
      rw [this, rank_transpose]; exact h3
    · intro Z _ Z' _ hh
      funext i j
      exact congr_fun (congr_fun hh j) i
  exact le_antisymm (key fun j i => X i j) (key X)

theorem ball_equivalent {X Y : Table n} (h : Equivalent X Y) : #(ball r X) = #(ball r Y) := by
  rcases h with h | h
  · exact ball_same h
  · rw [← ball_tr X]; exact ball_same h

theorem best_exists (X : Table n) : ∃ s t, Best X s t := by
  obtain ⟨p, h⟩ := Finite.exists_min fun p : (Fin n → Bool) × (Fin n → Bool) => #(errs X p.1 p.2)
  exact ⟨p.1, p.2, fun s t => h (s, t)⟩

def rs (s : Fin n → Bool) : Fin n → ℝ := fun i => if s i then -1 else 1

theorem rs_signs (s : Fin n → Bool) : Signs (rs s) := fun i => by unfold rs; split_ifs <;> simp

theorem rs_errors (X : Table n) (s t : Fin n → Bool) : BallsSigns.errors X (rs s) (rs t) = errs X s t := by
  ext ⟨i, j⟩
  rw [BallsConc.mem_errs, BallsSigns.errors, mem_filter]
  simp only [mem_univ, true_and, signs, Matrix.of_apply, rs]
  cases X i j <;> cases s i <;> cases t j <;> norm_num

theorem to_bits {σ : Fin n → ℝ} (h : Signs σ) : ∃ s, σ = rs s := by
  refine ⟨fun i => decide (σ i = -1), funext fun i => ?_⟩
  unfold rs
  rcases h i with e | e
  · have : ¬ ((1 : ℝ) = -1) := by norm_num
    simp [e, this]
  · simp [e]

theorem rs_min {X : Table n} {s t : Fin n → Bool} (h : Best X s t) : BallsSigns.Minimizing X (rs s) (rs t) := by
  refine ⟨rs_signs s, rs_signs t, fun σ τ h1 h2 => ?_⟩
  obtain ⟨s', rfl⟩ := to_bits h1
  obtain ⟨t', rfl⟩ := to_bits h2
  rw [rs_errors, rs_errors]; exact h s' t'

/-- Theorem 3.1 with a plain error C / n. -/
theorem transfer (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, HalfFull X →
    ∀ s t, Best X s t → |(#(ball r X) : ℝ) / #(ball r (center n)) - P r (errs X s t)| ≤ C / n := by
  obtain ⟨C, c, c0, h⟩ := (answer hr).1
  refine ⟨|C|, abs_nonneg _, fun n hn ev X hX s t hb => ?_⟩
  have g := h n hn ev X hX _ _ (rs_min hb)
  rw [rs_errors] at g
  refine g.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have e1 : Real.exp (-(c * matching (errs X s t))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : (0 : ℝ) ≤ c * matching (errs X s t) := by positivity
    linarith
  calc _ ≤ |C| * Real.exp (-(c * matching (errs X s t))) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left e1 (abs_nonneg C)
    _ = _ := mul_one _

/-- The ball is not empty. -/
theorem ball_pos (X : Table n) : 0 < #(ball r X) :=
  card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ => rfl, by
    have : difference X X = 0 := by ext i j; simp [difference]
    rw [this, rank_zero]; exact Nat.zero_le _⟩⟩

end BallsLeaders
