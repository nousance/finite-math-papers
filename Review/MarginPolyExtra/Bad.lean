module

public import Review.MarginPolyExtra.Layout

@[expose] public section

/-! # Failure of separation or goodness before the starting modulus -/

noncomputable section
namespace MarginPoly.Start
open Finset MarginGood MarginLowRank MarginSingle
open scoped Classical

variable {n S L t : ℕ} {ξ p Q : ℝ}

def bad (ξ p Q : ℝ) (l : Layout n) (t : ℕ) : Finset (Row n t) :=
  {u | fixed l u ∧ (FailsAll (J₂ l) (4 * (Q * rho 1 n)) u ∨
    Separated (J₂ l) (Q * rho 1 n) u ∧ ¬ Good p (window p (4 * ξ * n) (J₁ l)) ((n : ℝ) ^ 10)⁻¹ u)}

def failures (ξ p Q : ℝ) (n L S : ℕ) : Finset (Vec n S) :=
  ((univ.filter (Legal (n := n) ξ)).biUnion fun l =>
    (Icc L S).biUnion fun t => pre S (bad ξ p Q l t))

def Ready (ξ p Q : ℝ) (l : Layout n) (w : Lift n) (t : ℕ) : Prop :=
  Separated (J₂ l) (Q * rho 1 n) (array w t) ∧
    Good p (window p (4 * ξ * n) (J₁ l)) ((n : ℝ) ^ 10)⁻¹ (array w t)

/-- Each failed increase gives a digit test on the predecessor. Outside the
exceptional set, the same layout therefore works at every intermediate precision. -/
theorem walk {l : Layout n} {w : Lift n} (leg : Legal ξ l) (fix : ∀ s, fixed l (array w s))
    (hL : 0 < L) (start : Separated (J₂ l) (Q * rho 1 n) (array w L))
    (ok : vector w S ∉ failures ξ p Q n L S) :
    ∀ t : ℕ, L ≤ t → t ≤ S → Ready ξ p Q l w t := by
  have pass : ∀ t, L ≤ t → t ≤ S → array w t ∉ bad ξ p Q l t := by
    intro t lt ts h
    exact ok (mem_biUnion.2 ⟨l, mem_filter.2 ⟨mem_univ _, leg⟩,
      mem_biUnion.2 ⟨t, mem_Icc.2 ⟨lt, ts⟩, mem_filter.2 ⟨mem_univ _, w, rfl, h⟩⟩⟩)
  have sep : ∀ t : ℕ, L ≤ t → t ≤ S → Separated (J₂ l) (Q * rho 1 n) (array w t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => start
    | succ u hu ih =>
      intro us
      by_contra h
      apply pass u hu (by omega)
      refine mem_filter.2 ⟨mem_univ _, fix u, Or.inl ?_⟩
      intro j
      have a : tried L (fun _ : Fin 1 => u) j = fun _ => u + 1 := by
        funext k
        rw [Subsingleton.elim k j]
        simp [tried]
      exact rejected hL (t := fun _ : Fin 1 => u) (fun _ => hu) (entries w) (ih (by omega)) j
        (by rw [a]; exact h)
  intro t lt ts
  exact ⟨sep t lt ts, of_not_not fun h => pass t lt ts (mem_filter.2
    ⟨mem_univ _, fix t, Or.inr ⟨sep t lt ts, h⟩⟩)⟩

/-- The cost after summing over all layouts and precisions. -/
lemma failures_count (hS : S ≤ n) (hn : 1 ≤ n)
    (h : ∀ l : Layout n, Legal ξ l → ∀ t, L ≤ t → t ≤ S →
      (#(bad ξ p Q l t) : ℝ) ≤ Real.exp (-(12 * n)) * ((2 : ℝ) ^ t) ^ n) :
    #(failures ξ p Q n L S) ≤ n ^ 2 * (2 ^ S) ^ (n - 3) := by
  let U := univ.filter (Legal (n := n) ξ)
  let I := Icc L S
  have step : ∀ l ∈ U, ∀ t ∈ I, (#(pre S (bad ξ p Q l t)) : ℝ) ≤
      Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ n := by
    intro l hl t ht
    obtain ⟨lt, ts⟩ := mem_Icc.1 ht
    have c := Nat.cast_le (α := ℝ) |>.2 (pre_count ts (bad ξ p Q l t))
    push_cast at c
    calc _ ≤ Real.exp (-(12 * n)) * ((2 : ℝ) ^ t) ^ n * (2 ^ (S - t)) ^ n :=
            c.trans (mul_le_mul_of_nonneg_right (h l (mem_filter.1 hl).2 t lt ts) (by positivity))
      _ = _ := by rw [mul_assoc, ← mul_pow, ← pow_add, Nat.add_sub_of_le ts]
  have cU : (#U : ℝ) ≤ ((2 : ℝ) ^ n) ^ 4 := by
    have c := card_le_univ U
    simp [Layout, Fintype.card_finset] at c
    have : #U ≤ (2 ^ n) ^ 4 := by
      calc _ ≤ 2 ^ n * (2 ^ n * (2 ^ n * 2 ^ n)) := c.trans
              (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
        _ = _ := by ring
    exact_mod_cast this
  have cI : (#I : ℝ) ≤ (2 : ℝ) ^ n := by
    have : #I ≤ 2 ^ n := by
      rw [show I = Icc L S from rfl, Nat.card_Icc]
      have : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    exact_mod_cast this
  have card : (#(failures ξ p Q n L S) : ℝ) ≤
      ∑ l ∈ U, ∑ t ∈ I, (#(pre S (bad ξ p Q l t)) : ℝ) := by
    unfold failures
    have c : #(U.biUnion fun l => I.biUnion fun t => pre S (bad ξ p Q l t)) ≤
        ∑ l ∈ U, ∑ t ∈ I, #(pre S (bad ξ p Q l t)) :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    exact_mod_cast c
  have count : (#(failures ξ p Q n L S) : ℝ) ≤
      ((2 : ℝ) ^ n) ^ 5 * Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ n := by
    refine card.trans ?_
    calc _ ≤ ∑ _l ∈ U, ∑ _t ∈ I, Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ n :=
            sum_le_sum fun l hl => sum_le_sum (step l hl)
      _ = #U * (#I * (Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ n)) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ n) ^ 4 * (2 ^ n * (Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ n)) := by gcongr
      _ = _ := by ring
  have base : ((2 : ℝ) ^ n) ^ 5 * Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ 3 ≤ 1 := by
    calc _ ≤ (Real.exp n) ^ 5 * Real.exp (-(12 * n)) * (Real.exp n) ^ 3 := by
          have b := pow_two_exp n
          have c := (pow_two_exp S).trans (Real.exp_le_exp.2 (Nat.cast_le.2 hS))
          exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b _)
            (by positivity)) (pow_le_pow_left₀ (by positivity) c _) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
          Real.exp_le_one_iff]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
  have r : (#(failures ξ p Q n L S) : ℝ) ≤ ((2 : ℝ) ^ S) ^ (n - 3) := by
    refine count.trans ?_
    have m : n ≤ 3 + (n - 3) := by omega
    calc _ ≤ ((2 : ℝ) ^ n) ^ 5 * Real.exp (-(12 * n)) * ((2 : ℝ) ^ S) ^ (3 + (n - 3)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) m) (by positivity)
      _ ≤ _ := by rw [pow_add, ← mul_assoc]; exact mul_le_of_le_one_left (by positivity) base
  exact (show #(failures ξ p Q n L S) ≤ (2 ^ S) ^ (n - 3) by exact_mod_cast r).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

end MarginPoly.Start
