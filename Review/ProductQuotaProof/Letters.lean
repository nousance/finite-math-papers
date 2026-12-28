module

public import Mathlib.Data.List.Count
public import Mathlib.Tactic

@[expose] public section

/-! # Words for threshold graphs

The letter `true` adds a universal vertex and `false` an isolated one. A word acts from left to
right on the pair of numbers of cliques and of stable sets. -/

noncomputable section
namespace SignProjection.Quota

def step (x : Bool) (p : ℕ × ℕ) : ℕ × ℕ := if x then (2*p.1, p.2+1) else (p.1+1, 2*p.2)

def run (w : List Bool) (p : ℕ × ℕ) : ℕ × ℕ := w.foldl (fun p x => step x p) p

@[simp] theorem step_true (p : ℕ × ℕ) : step true p = (2*p.1, p.2+1) := rfl
@[simp] theorem step_false (p : ℕ × ℕ) : step false p = (p.1+1, 2*p.2) := rfl
@[simp] theorem run_nil (p : ℕ × ℕ) : run [] p = p := rfl
@[simp] theorem run_cons (x : Bool) (w : List Bool) (p : ℕ × ℕ) :
    run (x :: w) p = run w (step x p) := rfl

theorem run_append (v w : List Bool) (p : ℕ × ℕ) : run (v ++ w) p = run w (run v p) :=
  List.foldl_append

theorem run_swap (w : List Bool) (p : ℕ × ℕ) : run (w.map not) p.swap = (run w p).swap := by
  induction w generalizing p with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, run_cons, run_cons, ← ih]
    congr 1
    cases x <;> rfl

theorem run_mono (w : List Bool) {p q : ℕ × ℕ} (h : p ≤ q) : run w p ≤ run w q := by
  induction w generalizing p q with
  | nil => exact h
  | cons x w ih =>
    refine ih ?_
    obtain ⟨h1, h2⟩ := h
    cases x
    · exact ⟨Nat.succ_le_succ h1, Nat.mul_le_mul_left 2 h2⟩
    · exact ⟨Nat.mul_le_mul_left 2 h1, Nat.succ_le_succ h2⟩

theorem fst_le (w : List Bool) (p : ℕ × ℕ) :
    (run w p).1 ≤ 2^(w.count true) * (p.1 + w.count false) := by
  induction w generalizing p with
  | nil => simp
  | cons x w ih =>
    rw [run_cons]
    refine (ih _).trans ?_
    cases x
    · simp only [step_false, List.count_cons_self, List.count_cons_of_ne (by simp : false ≠ true)]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [step_true, List.count_cons_self, List.count_cons_of_ne (by simp : true ≠ false)]
      rw [pow_succ]
      nlinarith [Nat.zero_le (w.count false), Nat.two_pow_pos (w.count true)]

theorem snd_le (w : List Bool) (p : ℕ × ℕ) :
    (run w p).2 ≤ 2^(w.count false) * (p.2 + w.count true) := by
  have h := fst_le (w.map not) p.swap
  rw [run_swap] at h
  have c (b : Bool) : (w.map not).count b = w.count (!b) := by
    have := List.count_map_of_injective w not (fun a b h => by simpa using h) (!b)
    simpa using this
  rw [c, c] at h
  exact h

theorem le_fst (w : List Bool) (p : ℕ × ℕ) : 2^(w.count true) * p.1 ≤ (run w p).1 := by
  induction w generalizing p with
  | nil => simp
  | cons x w ih =>
    rw [run_cons]
    refine le_trans ?_ (ih _)
    cases x
    · simp only [step_false, List.count_cons_of_ne (by simp : false ≠ true)]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [step_true, List.count_cons_self]
      rw [pow_succ, mul_assoc]

theorem le_snd (w : List Bool) (p : ℕ × ℕ) : 2^(w.count false) * p.2 ≤ (run w p).2 := by
  induction w generalizing p with
  | nil => simp
  | cons x w ih =>
    rw [run_cons]
    refine le_trans ?_ (ih _)
    cases x
    · simp only [step_false, List.count_cons_self]
      rw [pow_succ, mul_assoc]
    · simp only [step_true, List.count_cons_of_ne (by simp : true ≠ false)]
      exact Nat.mul_le_mul_left _ (by omega)

theorem count_add (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

/-- The first letter does not matter. -/
theorem run_first (x y : Bool) (w : List Bool) : run (x :: w) (1,1) = run (y :: w) (1,1) := by
  rw [run_cons, run_cons]
  cases x <;> cases y <;> rfl

theorem run_isolated (n : ℕ) (p : ℕ × ℕ) :
    run (List.replicate n false) p = (p.1 + n, 2^n * p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, run_cons, ih, step_false]
    refine Prod.ext (by simp only; omega) (by simp only [pow_succ]; ring)

theorem run_universal (n : ℕ) (p : ℕ × ℕ) :
    run (List.replicate n true) p = (2^n * p.1, p.2 + n) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, run_cons, ih, step_true]
    refine Prod.ext (by simp only [pow_succ]; ring) (by simp only; omega)

/-- The pair of `q` isolated and then `m - q` universal vertices. -/
def twoRun (m q : ℕ) : ℕ × ℕ := ((q+1) * 2^(m-q), 2^q + (m-q))

theorem run_two (m q : ℕ) :
    run (List.replicate q false ++ List.replicate (m-q) true) (1,1) = twoRun m q := by
  rw [run_append, run_isolated, run_universal, twoRun]
  refine Prod.ext (by simp only; ring) (by simp only; ring)

/-- Cut a word where one of the letters has occurred `h` times. -/
theorem split_word (h : ℕ) (pos : 0 < h) (w : List Bool) (long : 2*h ≤ w.length + 1) :
    ∃ (x : Bool) (u v : List Bool), w = u ++ v ∧ u.count x = h ∧ u.count (!x) < h := by
  have key : ∀ n, n ≤ w.length → ((w.take n).count true < h ∧ (w.take n).count false < h) ∨
      ∃ (x : Bool) (u v : List Bool), w = u ++ v ∧ u.count x = h ∧ u.count (!x) < h := by
    intro n
    induction n with
    | zero => intro _; left; simp [pos]
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨a, b⟩ | r
      · have e : w.take (n+1) = w.take n ++ [w[n]] := (List.take_append_getElem (by omega)).symm
        by_cases c : (w.take (n+1)).count true < h ∧ (w.take (n+1)).count false < h
        · exact Or.inl c
        · right
          refine ⟨w[n], w.take (n+1), w.drop (n+1), (List.take_append_drop _ _).symm, ?_⟩
          rw [e] at c ⊢
          generalize w[n] = x at c ⊢
          cases x <;> simp at c ⊢ <;> omega
      · exact Or.inr r
  rcases key w.length le_rfl with ⟨a, b⟩ | r
  · rw [List.take_length] at a b
    have := count_add w
    omega
  · exact r

end SignProjection.Quota
