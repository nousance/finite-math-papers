module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Words with prescribed letter counts, and the effect of fixing part of the word. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset
open scoped Classical Nat

variable {ι : Type} [Fintype ι] {α : Type} [Fintype α]

/-- How often each letter occurs. -/
def hist {α : Type} [Fintype α] (f : α → ι) (x : ι) : ℕ := #{i | f i = x}

def words (α : Type) [Fintype α] [DecidableEq α] (N : ι → ℕ) : Finset (α → ι) := {f | hist f = N}

omit [Fintype ι] in
theorem hist_cons {m : ℕ} (x : ι) (g : Fin m → ι) :
    hist (Fin.cons x g : Fin (m + 1) → ι) = hist g + Pi.single x 1 := by
  funext y
  simp only [hist, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply]
  rw [add_comm]
  congr 1
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]

theorem sum_hist (f : α → ι) : ∑ x, hist f x = Fintype.card α := by
  have := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [← Finset.card_univ, this]
  rfl

omit [Fintype ι] in
theorem hist_equiv {β : Type} [Fintype β] (e : α ≃ β) (f : β → ι) : hist (f ∘ e) = hist f := by
  funext x
  refine card_equiv e fun i => ?_
  simp

/-- The multinomial count on an interval. -/
theorem card_words_fin (m : ℕ) (N : ι → ℕ) :
    #(words (Fin m) N) * ∏ x, (N x)! = if ∑ x, N x = m then m ! else 0 := by
  induction m generalizing N with
  | zero =>
    by_cases h : ∑ x, N x = 0
    · have hN : N = 0 := funext fun x => (sum_eq_zero_iff.1 h) x (mem_univ x)
      subst hN
      have : words (Fin 0) (0 : ι → ℕ) = univ := by
        refine filter_true_of_mem fun f _ => funext fun x => ?_
        simp [hist]
      rw [this]
      simp
    · have : words (Fin 0) N = ∅ := by
        refine filter_eq_empty_iff.2 fun f _ hf => h ?_
        rw [← hf, sum_hist]
        simp
      rw [this, ite_eq_right h]
      simp
  | succ m ih =>
    have hc : #(words (Fin (m + 1)) N) = ∑ x, #{g : Fin m → ι | hist g + Pi.single x 1 = N} := by
      rw [words, card_filter]
      refine ((Fin.consEquiv fun _ : Fin (m + 1) => ι).sum_comp
        (fun f => if hist f = N then 1 else 0)).symm.trans ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun g _ => ?_
      have : hist ((Fin.consEquiv fun _ => ι) (x, g)) = hist g + Pi.single x 1 := hist_cons x g
      rw [this]
    have hx (x : ι) : #{g : Fin m → ι | hist g + Pi.single x 1 = N} * ∏ y, (N y)! =
        N x * if ∑ y, N y = m + 1 then m ! else 0 := by
      by_cases h : N x = 0
      · have : ({g : Fin m → ι | hist g + Pi.single x 1 = N} : Finset _) = ∅ := by
          refine filter_eq_empty_iff.2 fun g _ hg => ?_
          have := congrFun hg x
          simp [h] at this
        rw [this, h]
        simp
      · let N' : ι → ℕ := Function.update N x (N x - 1)
        have hN' (g : Fin m → ι) : hist g + Pi.single x 1 = N ↔ hist g = N' := by
          constructor
          · intro hg
            funext y
            by_cases hy : y = x
            · subst hy
              simp [N', ← hg]
            · simp [N', ← hg, hy]
          · intro hg
            funext y
            by_cases hy : y = x
            · subst hy
              simp only [Pi.add_apply, hg, N', Function.update_self, Pi.single_eq_same]
              omega
            · simp [hg, N', hy]
        have h1 : #{g : Fin m → ι | hist g + Pi.single x 1 = N} = #(words (Fin m) N') := by
          refine congrArg card (Finset.ext fun g => ?_)
          simp only [words, mem_filter, mem_univ, true_and]
          exact hN' g
        have h2 : ∏ y, (N y)! = N x * ∏ y, (N' y)! := by
          rw [← mul_prod_erase univ (fun y => (N y)!) (mem_univ x),
            ← mul_prod_erase univ (fun y => (N' y)!) (mem_univ x), ← mul_assoc]
          congr 1
          · simp only [N', Function.update_self]
            exact (Nat.mul_factorial_pred h).symm
          · refine prod_congr rfl fun y hy => ?_
            simp [N', (mem_erase.1 hy).1]
        have h3 : ∑ y, N y = m + 1 ↔ ∑ y, N' y = m := by
          rw [← add_sum_erase univ N (mem_univ x), ← add_sum_erase univ N' (mem_univ x)]
          have : ∑ y ∈ univ.erase x, N' y = ∑ y ∈ univ.erase x, N y :=
            sum_congr rfl fun y hy => by simp [N', (mem_erase.1 hy).1]
          rw [this]
          simp only [N', Function.update_self]
          omega
        rw [h1, h2, mul_left_comm, ih]
        simp only [h3]
    rw [hc, sum_mul]
    simp_rw [hx]
    rw [← sum_mul]
    split_ifs with h
    · rw [h, Nat.factorial_succ]
    · simp

theorem card_words [DecidableEq α] (N : ι → ℕ) :
    #(words α N) * ∏ x, (N x)! = if ∑ x, N x = Fintype.card α then (Fintype.card α)! else 0 := by
  rw [← card_words_fin]
  congr 1
  refine card_equiv ((Fintype.equivFin α).arrowCongr (Equiv.refl ι)) fun f => ?_
  have : hist (((Fintype.equivFin α).arrowCongr (Equiv.refl ι)) f) = hist f :=
    hist_equiv (Fintype.equivFin α).symm f
  simp only [words, mem_filter, mem_univ, true_and]
  rw [this]

theorem card_words_pos [DecidableEq α] {N : ι → ℕ} (h : ∑ x, N x = Fintype.card α) : 0 < #(words α N) := by
  have := card_words (α := α) N
  rw [ite_eq_left h] at this
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0, zero_mul] at this
  exact (Nat.factorial_ne_zero _) this.symm

/-- The probability of a prescribed partial word with letter counts `b`, for sampling without
replacement from `N`. -/
def draw (N b : ι → ℕ) : ℝ :=
  (∏ x, ((N x).descFactorial (b x) : ℝ)) / (∑ x, N x).descFactorial (∑ x, b x)

/-- Completing a partial word. -/
theorem card_complete [DecidableEq α] {γ : Type} [Fintype γ] [DecidableEq γ] {N b : ι → ℕ} (hN : ∑ x, N x = Fintype.card α)
    (hc : Fintype.card γ + ∑ x, b x = Fintype.card α) :
    (#{g : γ → ι | hist g + b = N} : ℝ) / #(words α N) = draw N b := by
  have hpos : (0 : ℝ) < #(words α N) := by exact_mod_cast card_words_pos hN
  have hα : (#(words α N) : ℝ) * ∏ x, ((N x)! : ℝ) = (Fintype.card α)! := by
    have := card_words (α := α) N
    rw [ite_eq_left hN] at this
    exact_mod_cast this
  have hle : ∑ x, b x ≤ ∑ x, N x := by omega
  have hd : (0 : ℝ) < (∑ x, N x).descFactorial (∑ x, b x) := by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  rw [draw, div_eq_div_iff hpos.ne' hd.ne']
  by_cases hb : ∀ x, b x ≤ N x
  · have hw : ({g : γ → ι | hist g + b = N} : Finset _) = words γ fun x => N x - b x := by
      refine filter_congr fun g _ => ?_
      constructor
      · intro h
        funext x
        rw [← h]
        simp
      · intro h
        funext x
        simp only [Pi.add_apply, h]
        have := hb x
        omega
    have hγ : (#(words γ fun x => N x - b x) : ℝ) * ∏ x, ((N x - b x)! : ℝ) = (Fintype.card γ)! := by
      have := card_words (α := γ) fun x => N x - b x
      have hs : ∑ x, (N x - b x) = Fintype.card γ := by
        have : ∑ x, (N x - b x) + ∑ x, b x = ∑ x, N x := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hb x)
        omega
      rw [ite_eq_left hs] at this
      exact_mod_cast this
    have hf (x : ι) : ((N x)! : ℝ) = (N x - b x)! * (N x).descFactorial (b x) := by
      exact_mod_cast (Nat.factorial_mul_descFactorial (hb x)).symm
    have ht : ((Fintype.card α)! : ℝ) =
        (Fintype.card γ)! * (∑ x, N x).descFactorial (∑ x, b x) := by
      have := Nat.factorial_mul_descFactorial hle
      rw [hN, ← hc, Nat.add_sub_cancel] at this
      rw [hN, ← hc]
      exact_mod_cast this.symm
    have hp : (0 : ℝ) < ∏ x, ((N x - b x)! : ℝ) := prod_pos fun x _ => by positivity
    rw [hw]
    refine mul_right_cancel₀ hp.ne' ?_
    calc _ = ((#(words γ fun x => N x - b x) : ℝ) * ∏ x, ((N x - b x)! : ℝ)) *
          (∑ x, N x).descFactorial (∑ x, b x) := by ring
      _ = #(words α N) * ∏ x, ((N x)! : ℝ) := by rw [hγ, ← ht, hα]
      _ = _ := by simp_rw [hf, prod_mul_distrib]; ring
  · push Not at hb
    obtain ⟨x, hx⟩ := hb
    have h1 : ({g : γ → ι | hist g + b = N} : Finset _) = ∅ := by
      refine filter_eq_empty_iff.2 fun g _ hg => ?_
      have := congrFun hg x
      simp only [Pi.add_apply] at this
      omega
    have h2 : ∏ x, ((N x).descFactorial (b x) : ℝ) = 0 :=
      prod_eq_zero (mem_univ x) (by exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.2 hx)
    rw [h1, h2]
    simp

omit [Fintype ι] in
/-- Letter counts split over a partition of the positions. -/
theorem hist_split (p : α → Prop) [DecidablePred p] (f : α → ι) :
    hist f = hist (fun i : {i // ¬p i} => f i) + hist fun i : {i // p i} => f i := by
  funext x
  simp only [hist, Pi.add_apply, card_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype p, add_comm]

/-- An event that only looks at the positions `p`, under prescribed letter counts. -/
theorem card_event_nat [DecidableEq α] (p : α → Prop) [DecidablePred p] (ev : ({i // p i} → ι) → Prop) (N : ι → ℕ) :
    #{f : α → ι | hist f = N ∧ ev fun i => f i} =
      ∑ Y : {i // p i} → ι, if ev Y then #{g : {i // ¬p i} → ι | hist g + hist Y = N} else 0 := by
  let e := Equiv.piEquivPiSubtypeProd p fun _ : α => ι
  have hr (q : ({i // p i} → ι) × ({i // ¬p i} → ι)) :
      (fun i : {i // p i} => e.symm q i) = q.1 := congrArg Prod.fst (e.apply_symm_apply q)
  have hr' (q : ({i // p i} → ι) × ({i // ¬p i} → ι)) :
      (fun i : {i // ¬p i} => e.symm q i) = q.2 := congrArg Prod.snd (e.apply_symm_apply q)
  have hh (q : ({i // p i} → ι) × ({i // ¬p i} → ι)) : hist (e.symm q) = hist q.2 + hist q.1 := by
    rw [hist_split p, hr, hr']
  have h1 : #{f : α → ι | hist f = N ∧ ev fun i => f i} =
      #{q : ({i // p i} → ι) × ({i // ¬p i} → ι) | hist q.2 + hist q.1 = N ∧ ev q.1} := by
    refine (card_equiv e.symm fun q => ?_).symm
    simp only [mem_filter, mem_univ, true_and]
    rw [hh, hr]
  rw [h1, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun Y _ => ?_
  by_cases hY : ev Y
  · simp only [hY, and_true, ite_true, card_filter]
  · simp [hY]

theorem card_event [DecidableEq α] (p : α → Prop) [DecidablePred p] (ev : ({i // p i} → ι) → Prop) {N : ι → ℕ}
    (hN : ∑ x, N x = Fintype.card α) :
    (#{f : α → ι | hist f = N ∧ ev fun i => f i} : ℝ) / #(words α N) =
      ∑ Y : {i // p i} → ι, if ev Y then draw N (hist Y) else 0 := by
  rw [card_event_nat p ev N]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun Y _ => ?_
  split_ifs with hY
  · have hc : Fintype.card {i // ¬p i} + ∑ x, hist Y x = Fintype.card α := by
      have h := Fintype.card_subtype_compl p
      have h' := Fintype.card_subtype_le p
      rw [sum_hist]
      omega
    rw [← card_complete (γ := {i // ¬p i}) (b := hist Y) hN hc]
  · simp

end FiniteMath.LawHistogram
