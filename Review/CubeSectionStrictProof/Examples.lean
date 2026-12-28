module

public import Review.CubeSectionStrictProof.Extras

@[expose] public section
/-! # The stars and the implication chain -/

noncomputable section
namespace CubeStrict
open Finset
open scoped Classical

lemma split_first {n : ℕ} (A : Finset (Fin (n+1) → Bool)) :
    #A = #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons true y : Fin (n+1) → Bool) ∈ A) +
      #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons false y : Fin (n+1) → Bool) ∈ A) := by
  have h : ∀ b : Bool, #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons b y : Fin (n+1) → Bool) ∈ A) =
      #(A.filter fun x => x 0 = b) := by
    intro b
    refine card_bij (fun y _ => (Fin.cons b y : Fin (n+1) → Bool)) ?_ ?_ ?_
    · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
    · intro y _ y' _ h; exact Fin.cons_right_injective (α := fun _ => Bool) _ h
    · intro x hx
      obtain ⟨hx, h0⟩ := mem_filter.mp hx
      refine ⟨Fin.tail x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      all_goals rw [← h0, Fin.cons_self_tail]
      exact hx
  rw [h, h, ← card_filter_add_card_filter_not (s := A) (fun x => x 0 = true)]
  congr 2

/-- The tests of the star. -/
def star (n : ℕ) : Fin n → Fin (n+1) → ℝ := fun j i => if i = 0 ∨ i = j.succ then 1 else 0

lemma star_pass {n : ℕ} (j : Fin n) (x : Fin (n+1) → Bool) :
    ((0:ℝ) + ∑ i, star n j i * ((x i).toNat : ℝ) = 0 ∨ (0:ℝ) + ∑ i, star n j i * ((x i).toNat : ℝ) = 1) ↔
      ¬ (x 0 = true ∧ x j.succ = true) := by
  have h : ∑ i, star n j i * ((x i).toNat : ℝ) = (x 0).toNat + (x j.succ).toNat := by
    rw [Fin.sum_univ_succ, sum_eq_single j]
    · simp [star]
    · intro i _ hi; simp [star, Fin.succ_ne_zero, hi]
    · simp
  rw [h]
  cases x 0 <;> cases x j.succ <;> norm_num

lemma star_count {n : ℕ} (A : Finset (Fin (n+1) → Bool))
    (hA : ∀ x, x ∈ A ↔ ∀ j : Fin n, ¬ (x 0 = true ∧ x j.succ = true)) : (#A : ℝ) / 2^(n+1) = 1/2 + (1/2)^(n+1) := by
  have h1 : #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons true y : Fin (n+1) → Bool) ∈ A) = 1 := by
    rw [card_eq_one]
    refine ⟨fun _ => false, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, hA, Fin.cons_zero, Fin.cons_succ, mem_singleton]
    constructor
    · intro h; funext i; simpa using h i
    · rintro rfl i; simp
  have h2 : #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons false y : Fin (n+1) → Bool) ∈ A) = 2^n := by
    rw [filter_true_of_mem]
    · simp
    · intro y _; rw [hA]; simp
  rw [split_first A, h1, h2]
  push_cast
  rw [pow_succ, pow_succ, one_div_pow]; field_simp; ring

lemma star_inputs {n : ℕ} (hn : 1 ≤ n) (P : (Fin (n+1) → Bool) → Prop)
    (hP : ∀ x, P x ↔ ∀ j : Fin n, ¬ (x 0 = true ∧ x j.succ = true)) (W : Finset (Fin (n+1)))
    (hW : ∀ x y : Fin (n+1) → Bool, (∀ i ∈ W, x i = y i) → (P x ↔ P y)) : W = univ := by
  rw [eq_univ_iff_forall]
  intro i
  by_contra hi
  refine Fin.cases (motive := fun i => i ∉ W → False) ?_ ?_ i hi
  · intro h0
    have h := hW (Fin.cons true fun _ => true) (Fin.cons false fun _ => true) (by
      intro i
      refine Fin.cases (fun h => absurd h h0) (fun i _ => ?_) i
      rw [Fin.cons_succ, Fin.cons_succ])
    rw [hP, hP] at h
    exact h.mpr (by simp) ⟨0, hn⟩ ⟨rfl, rfl⟩
  · intro j hj
    have h := hW (Fin.cons true fun _ => false) (Fin.cons true fun l => decide (l = j)) (by
      intro i
      refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i
      have : i ≠ j := by rintro rfl; exact hj hi
      simp [this])
    rw [hP, hP] at h
    exact h.mp (by simp) j (by simp)

/-- The clauses of the chain. -/
def Clause (n : ℕ) (j : Fin (n+1)) (v : Fin (n+1) → Bool) : Prop :=
  v 0 = true ∨ ((j : ℕ) ≠ 0 ∧ v j = false) ∨ ∃ h : (j : ℕ) + 1 < n + 1, v ⟨j + 1, h⟩ = true

lemma chain_top {n : ℕ} (A : Finset (Fin (n+1) → Bool)) (S : Finset (Fin (n+1)))
    (hA : ∀ x, x ∈ A ↔ ∀ j ∈ S, Clause n j x) :
    #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons true y : Fin (n+1) → Bool) ∈ A) = 2^n := by
  rw [filter_true_of_mem]
  · simp
  · intro y _; rw [hA]; intro j _; exact Or.inl rfl

lemma chain_all {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin (n+1) → Bool))
    (hA : ∀ x, x ∈ A ↔ ∀ j, Clause n j x) : (#A : ℝ) / 2^(n+1) = 1/2 := by
  have h2 : #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons false y : Fin (n+1) → Bool) ∈ A) = 0 := by
    rw [card_eq_zero]
    refine filter_false_of_mem fun y _ => ?_
    rw [hA]
    set v : Fin (n+1) → Bool := Fin.cons false y with hv
    have h0 : v 0 = false := rfl
    intro h
    have : ∀ t, ∀ ht : t + 1 < n + 1, v ⟨t+1, ht⟩ = true := by
      intro t
      induction t with
      | zero =>
        intro ht
        rcases h ⟨0, by omega⟩ with h1 | h1 | ⟨_, h1⟩
        · rw [h0] at h1; simp at h1
        · exact absurd rfl h1.1
        · exact h1
      | succ t ih =>
        intro ht
        rcases h ⟨t+1, by omega⟩ with h1 | h1 | ⟨_, h1⟩
        · rw [h0] at h1; simp at h1
        · rw [ih (by omega)] at h1; simp at h1
        · exact h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases h ⟨m+1, by omega⟩ with h1 | h1 | ⟨h1, _⟩
    · rw [h0] at h1; simp at h1
    · rw [this m (by omega)] at h1; simp at h1
    · simp at h1
  rw [split_first A, chain_top A univ (by simpa using hA), h2]
  push_cast
  rw [pow_succ]; field_simp; norm_num

lemma chain_part {n : ℕ} (A : Finset (Fin (n+1) → Bool)) (S : Finset (Fin (n+1))) (hS : S ≠ univ)
    (hA : ∀ x, x ∈ A ↔ ∀ j ∈ S, Clause n j x) : 1/2 < (#A : ℝ) / 2^(n+1) := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h; push Not at h; exact hS (eq_univ_iff_forall.mpr h)
  have h2 : 0 < #((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons false y : Fin (n+1) → Bool) ∈ A) := by
    refine card_pos.mpr ⟨fun i => decide ((i:ℕ) + 1 ≤ j), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hv : ∀ i : Fin (n+1), (i:ℕ) ≠ 0 →
        (Fin.cons false fun i : Fin n => decide ((i:ℕ) + 1 ≤ j) : Fin (n+1) → Bool) i = decide ((i:ℕ) ≤ j) := by
      intro i
      refine Fin.cases (fun h => absurd rfl h) (fun i _ => ?_) i
      simp
    rw [hA]
    intro l hl
    have hlj : (l:ℕ) ≠ j := fun h => hj (Fin.ext h ▸ hl)
    by_cases h : (l:ℕ) < j
    · right; right
      refine ⟨by have := j.2; omega, ?_⟩
      rw [hv _ (by simp)]; simpa using h
    · right; left
      refine ⟨by omega, ?_⟩
      rw [hv _ (by omega)]; simp; omega
  have h3 : (1:ℝ) ≤ (#((univ : Finset (Fin n → Bool)).filter fun y => (Fin.cons false y : Fin (n+1) → Bool) ∈ A) : ℝ) := by
    exact_mod_cast h2
  rw [split_first A, chain_top A S hA, lt_div_iff₀ (by positivity)]
  push_cast
  rw [pow_succ]; linarith

end CubeStrict
