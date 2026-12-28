module

public import Review.BlocksThreeProof.Codes
public import Mathlib.Tactic.NormNum

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Four slots, a pooled pair, three trials: the factor 10 -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks
namespace Four

theorem count_three (x : Fin 3 → Fin 4) (i : Fin 4) :
    count x i = (if x 0 = i then 1 else 0) + (if x 1 = i then 1 else 0) + if x 2 = i then 1 else 0 := by
  unfold count
  rw [card_filter, Fin.sum_univ_three]
  congr

/-- Counts of three trials, written for computation. -/
def cnt (a b c i : Fin 4) : ℕ :=
  (if a = i then 1 else 0) + (if b = i then 1 else 0) + if c = i then 1 else 0

/-- A number that determines the counts. -/
def key (a b c : Fin 4) : ℕ := 4^a.val + 4^b.val + 4^c.val

theorem key_table : ∀ a b c i : Fin 4, cnt a b c i = key a b c / 4^i.val % 4 := by decide +kernel

variable {μ ν : Measure (Fin 4 → ℝ)}

def G (μ ν : Measure (Fin 4 → ℝ)) (k : ℕ) : ℝ := moment μ ν fun i => k / 4^i.val % 4

theorem moment_key (x : Fin 3 → Fin 4) : moment μ ν (count x) = G μ ν (key (x 0) (x 1) (x 2)) := by
  unfold G
  congr 1
  funext i
  rw [← key_table, count_three]; rfl

theorem sum_triples (F : (Fin 3 → Fin 4) → ℝ) : ∑ x, F x = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  let e : Fin 4 × Fin 4 × Fin 4 ≃ (Fin 3 → Fin 4) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun _ => rfl
      right_inv := fun x => by funext j; fin_cases j <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- The report with the slots i and j outside. -/
def code (i j : Fin 4) (x : Fin 3 → Fin 4) : Fin 4 × Fin 4 :=
  (Fin.ofNat 4 (count x i), Fin.ofNat 4 (count x j))

theorem count_lt (x : Fin 3 → Fin 4) (i : Fin 4) : count x i < 4 := by
  rw [count_three]; split_ifs <;> norm_num

theorem code_eq (i j : Fin 4) (x : Fin 3 → Fin 4) (p q : Fin 4) :
    code i j x = (p, q) ↔ count x i = p.val ∧ count x j = q.val := by
  unfold code
  rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat,
    Nat.mod_eq_of_lt (count_lt x i), Nat.mod_eq_of_lt (count_lt x j)]

theorem code_pooled (i j : Fin 4) (x y : Fin 3 → Fin 4) :
    pooled ({i, j}ᶜ : Finset (Fin 4)) 3 x y ↔ code i j x = code i j y := by
  have h : code i j y = (Fin.ofNat 4 (count y i), Fin.ofNat 4 (count y j)) := rfl
  rw [h, code_eq, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (count_lt y i), Nat.mod_eq_of_lt (count_lt y j)]
  unfold pooled
  constructor
  · intro h
    exact ⟨h i (by simp), h j (by simp)⟩
  · rintro ⟨h1, h2⟩ k hk
    have : k = i ∨ k = j := by
      by_contra no
      simp only [not_or] at no
      exact hk (by simp [no.1, no.2])
    rcases this with rfl | rfl
    · exact h1
    · exact h2

/-- The sum over the results with p hits in slot i and q hits in slot j. -/
def cls (g : ℕ → ℝ) (i j : Fin 4) (p q : ℕ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if cnt a b c i = p ∧ cnt a b c j = q then g (key a b c) else 0

theorem six (hμ : isLaw μ) (hν : isLaw ν) (i j : Fin 4) :
    |cls (G μ ν) i j 3 0| + |cls (G μ ν) i j 0 3| + |cls (G μ ν) i j 2 1| + |cls (G μ ν) i j 1 2| +
      |cls (G μ ν) i j 1 0| + |cls (G μ ν) i j 0 1| ≤ 2 * distance pooled ({i, j}ᶜ : Finset (Fin 4)) 3 μ ν := by
  rw [distance_code hμ hν (code i j) (code_pooled i j)]
  have v (k : Fin 4 × Fin 4) (inst : DecidablePred fun x => code i j x = k) :
      ∑ x ∈ @Finset.filter _ (fun x => code i j x = k) inst univ, moment μ ν (count x) =
        cls (G μ ν) i j k.1.val k.2.val := by
    rw [sum_filter, sum_triples]
    unfold cls
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    refine if_congr ?_ (moment_key _) rfl
    rw [show k = (k.1, k.2) from rfl, code_eq, count_three, count_three]
    rfl
  simp only [v]
  have sub := sum_le_sum_of_subset_of_nonneg
    (subset_univ ({(3,0), (0,3), (2,1), (1,2), (1,0), (0,1)} : Finset (Fin 4 × Fin 4)))
    fun k _ _ => abs_nonneg (cls (G μ ν) i j k.1.val k.2.val)
  refine le_trans (le_of_eq ?_) sub
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  change _ = |cls (G μ ν) i j 3 0| + (|cls (G μ ν) i j 0 3| + (|cls (G μ ν) i j 2 1| + (|cls (G μ ν) i j 1 2| +
    (|cls (G μ ν) i j 1 0| + |cls (G μ ν) i j 0 1|))))
  ring

theorem total (hμ : isLaw μ) (hν : isLaw ν) :
    2 * labelled 3 μ ν = ∑ a, ∑ b, ∑ c, |G μ ν (key a b c)| := by
  rw [labelled_total hμ hν]
  unfold ChangingBlocks.total
  rw [sum_triples]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [moment_key]; rfl

theorem cls01 (g : ℕ → ℝ) : cls g 0 1 3 0 = g 3 ∧
    cls g 0 1 0 3 = g 12 ∧
    cls g 0 1 2 1 = 3 * g 6 ∧
    cls g 0 1 1 2 = 3 * g 9 ∧
    cls g 0 1 1 0 = 3 * g 33 + 6 * g 81 + 3 * g 129 ∧
    cls g 0 1 0 1 = 3 * g 36 + 6 * g 84 + 3 * g 132 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [cls, cnt, key, Fin.sum_univ_four]
    try ring

theorem cls02 (g : ℕ → ℝ) : cls g 0 2 3 0 = g 3 ∧
    cls g 0 2 0 3 = g 48 ∧
    cls g 0 2 2 1 = 3 * g 18 ∧
    cls g 0 2 1 2 = 3 * g 33 ∧
    cls g 0 2 1 0 = 3 * g 9 + 6 * g 69 + 3 * g 129 ∧
    cls g 0 2 0 1 = 3 * g 24 + 6 * g 84 + 3 * g 144 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [cls, cnt, key, Fin.sum_univ_four]
    try ring

theorem cls03 (g : ℕ → ℝ) : cls g 0 3 3 0 = g 3 ∧
    cls g 0 3 0 3 = g 192 ∧
    cls g 0 3 2 1 = 3 * g 66 ∧
    cls g 0 3 1 2 = 3 * g 129 ∧
    cls g 0 3 1 0 = 3 * g 9 + 6 * g 21 + 3 * g 33 ∧
    cls g 0 3 0 1 = 3 * g 72 + 6 * g 84 + 3 * g 96 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [cls, cnt, key, Fin.sum_univ_four]
    try ring

theorem cls12 (g : ℕ → ℝ) : cls g 1 2 3 0 = g 12 ∧
    cls g 1 2 0 3 = g 48 ∧
    cls g 1 2 2 1 = 3 * g 24 ∧
    cls g 1 2 1 2 = 3 * g 36 ∧
    cls g 1 2 1 0 = 3 * g 6 + 6 * g 69 + 3 * g 132 ∧
    cls g 1 2 0 1 = 3 * g 18 + 6 * g 81 + 3 * g 144 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [cls, cnt, key, Fin.sum_univ_four]
    try ring

theorem cls13 (g : ℕ → ℝ) : cls g 1 3 3 0 = g 12 ∧
    cls g 1 3 0 3 = g 192 ∧
    cls g 1 3 2 1 = 3 * g 72 ∧
    cls g 1 3 1 2 = 3 * g 132 ∧
    cls g 1 3 1 0 = 3 * g 6 + 6 * g 21 + 3 * g 36 ∧
    cls g 1 3 0 1 = 3 * g 66 + 6 * g 81 + 3 * g 96 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [cls, cnt, key, Fin.sum_univ_four]
    try ring

theorem cls23 (g : ℕ → ℝ) : cls g 2 3 3 0 = g 48 ∧
    cls g 2 3 0 3 = g 192 ∧
    cls g 2 3 2 1 = 3 * g 96 ∧
    cls g 2 3 1 2 = 3 * g 144 ∧
    cls g 2 3 1 0 = 3 * g 18 + 6 * g 21 + 3 * g 24 ∧
    cls g 2 3 0 1 = 3 * g 66 + 6 * g 69 + 3 * g 72 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [cls, cnt, key, Fin.sum_univ_four]
    try ring

theorem total_val (g : ℕ → ℝ) : ∑ a, ∑ b, ∑ c, |g (key a b c)| =
    |g 3| + 3 * |g 6| + 3 * |g 9| + |g 12| + 3 * |g 18| + 6 * |g 21| + 3 * |g 24| + 3 * |g 33| + 3 * |g 36| + |g 48| + 3 * |g 66| + 6 * |g 69| + 3 * |g 72| + 6 * |g 81| + 6 * |g 84| + 3 * |g 96| + 3 * |g 129| + 3 * |g 132| + 3 * |g 144| + |g 192| := by
  simp [key, Fin.sum_univ_four]
  ring

theorem tri (p q w : ℝ) : 6 * |w| ≤ |3 * p + 3 * q + 6 * w| + 3 * |p| + 3 * |q| := by
  rcases abs_cases (3 * p + 3 * q + 6 * w) with h | h <;> rcases abs_cases p with h1 | h1 <;>
    rcases abs_cases q with h2 | h2 <;> rcases abs_cases w with h3 | h3 <;> linarith

theorem ten (hμ : isLaw μ) (hν : isLaw ν) : labelled 3 μ ν ≤ 10 * worst pooled 2 3 μ ν := by
  have t := total hμ hν
  rw [total_val] at t
  set g := G μ ν
  have d (i j : Fin 4) (ij : i ≠ j) := distance_le_worst (μ := μ) (ν := ν) pooled
    (show ({i, j}ᶜ : Finset (Fin 4)).card = 2 by rw [card_compl, card_pair ij, Fintype.card_fin]) 3
  have s01 := six hμ hν 0 1
  have d01 := d 0 1 (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cls01 g
  rw [a1, a2, a3, a4, a5, a6] at s01
  clear a1 a2 a3 a4 a5 a6
  have s02 := six hμ hν 0 2
  have d02 := d 0 2 (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cls02 g
  rw [a1, a2, a3, a4, a5, a6] at s02
  clear a1 a2 a3 a4 a5 a6
  have s03 := six hμ hν 0 3
  have d03 := d 0 3 (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cls03 g
  rw [a1, a2, a3, a4, a5, a6] at s03
  clear a1 a2 a3 a4 a5 a6
  have s12 := six hμ hν 1 2
  have d12 := d 1 2 (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cls12 g
  rw [a1, a2, a3, a4, a5, a6] at s12
  clear a1 a2 a3 a4 a5 a6
  have s13 := six hμ hν 1 3
  have d13 := d 1 3 (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cls13 g
  rw [a1, a2, a3, a4, a5, a6] at s13
  clear a1 a2 a3 a4 a5 a6
  have s23 := six hμ hν 2 3
  have d23 := d 2 3 (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cls23 g
  rw [a1, a2, a3, a4, a5, a6] at s23
  clear a1 a2 a3 a4 a5 a6
  have m (x : ℝ) : |3 * x| = 3 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  simp only [m] at s01 s02 s03 s12 s13 s23
  have b0 := tri (g 33) (g 129) (g 81)
  rw [show 3 * g 33 + 3 * g 129 + 6 * g 81 = 3 * g 33 + 6 * g 81 + 3 * g 129 by ring] at b0
  have b1 := tri (g 36) (g 132) (g 84)
  rw [show 3 * g 36 + 3 * g 132 + 6 * g 84 = 3 * g 36 + 6 * g 84 + 3 * g 132 by ring] at b1
  have b2 := tri (g 9) (g 129) (g 69)
  rw [show 3 * g 9 + 3 * g 129 + 6 * g 69 = 3 * g 9 + 6 * g 69 + 3 * g 129 by ring] at b2
  have b3 := tri (g 24) (g 144) (g 84)
  rw [show 3 * g 24 + 3 * g 144 + 6 * g 84 = 3 * g 24 + 6 * g 84 + 3 * g 144 by ring] at b3
  have b4 := tri (g 9) (g 33) (g 21)
  rw [show 3 * g 9 + 3 * g 33 + 6 * g 21 = 3 * g 9 + 6 * g 21 + 3 * g 33 by ring] at b4
  have b5 := tri (g 72) (g 96) (g 84)
  rw [show 3 * g 72 + 3 * g 96 + 6 * g 84 = 3 * g 72 + 6 * g 84 + 3 * g 96 by ring] at b5
  have b6 := tri (g 6) (g 132) (g 69)
  rw [show 3 * g 6 + 3 * g 132 + 6 * g 69 = 3 * g 6 + 6 * g 69 + 3 * g 132 by ring] at b6
  have b7 := tri (g 18) (g 144) (g 81)
  rw [show 3 * g 18 + 3 * g 144 + 6 * g 81 = 3 * g 18 + 6 * g 81 + 3 * g 144 by ring] at b7
  have b8 := tri (g 6) (g 36) (g 21)
  rw [show 3 * g 6 + 3 * g 36 + 6 * g 21 = 3 * g 6 + 6 * g 21 + 3 * g 36 by ring] at b8
  have b9 := tri (g 66) (g 96) (g 81)
  rw [show 3 * g 66 + 3 * g 96 + 6 * g 81 = 3 * g 66 + 6 * g 81 + 3 * g 96 by ring] at b9
  have b10 := tri (g 18) (g 24) (g 21)
  rw [show 3 * g 18 + 3 * g 24 + 6 * g 21 = 3 * g 18 + 6 * g 21 + 3 * g 24 by ring] at b10
  have b11 := tri (g 66) (g 72) (g 69)
  rw [show 3 * g 66 + 3 * g 72 + 6 * g 69 = 3 * g 66 + 6 * g 69 + 3 * g 72 by ring] at b11
  have z := fun k => abs_nonneg (g k)
  have q0 := abs_nonneg (3 * g 33 + 6 * g 81 + 3 * g 129)
  have q1 := abs_nonneg (3 * g 36 + 6 * g 84 + 3 * g 132)
  have q2 := abs_nonneg (3 * g 9 + 6 * g 69 + 3 * g 129)
  have q3 := abs_nonneg (3 * g 24 + 6 * g 84 + 3 * g 144)
  have q4 := abs_nonneg (3 * g 9 + 6 * g 21 + 3 * g 33)
  have q5 := abs_nonneg (3 * g 72 + 6 * g 84 + 3 * g 96)
  have q6 := abs_nonneg (3 * g 6 + 6 * g 69 + 3 * g 132)
  have q7 := abs_nonneg (3 * g 18 + 6 * g 81 + 3 * g 144)
  have q8 := abs_nonneg (3 * g 6 + 6 * g 21 + 3 * g 36)
  have q9 := abs_nonneg (3 * g 66 + 6 * g 81 + 3 * g 96)
  have q10 := abs_nonneg (3 * g 18 + 6 * g 21 + 3 * g 24)
  have q11 := abs_nonneg (3 * g 66 + 6 * g 69 + 3 * g 72)
  linarith [z 3, z 12, z 48, z 192]

end Four
end ChangingBlocks
