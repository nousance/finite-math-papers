module

public import Review.DiagonalUpperProof.Fill

@[expose] public section

/-! # The bound for all orders together -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace DiagonalUpper
open Finset
open scoped Nat Classical

variable {α β : Type} [Fintype α] [Fintype β] {G : α → β → Prop} {R : Finset α} {τ f : α → β}

/-- The bound for one matching. -/
def cost (G : α → β → Prop) (R : Finset α) (f : α → β) : ℝ := ∑ j ∈ R, phi (free G R f j) (hits G R f j)

lemma column_sum (hf : f ∈ fill G R τ) {j : α} (hj : j ∈ R) :
    Real.log (free G R f j) + ∑ i ∈ R.erase j, phi (free G (R.erase i) f j) (hits G (R.erase i) f j) =
      #R * phi (free G R f j) (hits G R f j) := by
  obtain ⟨-, h2, h3⟩ := mem_fill.1 hf
  have K1 : 1 ≤ hits G R f j := card_pos.2 ⟨j, mem_filter.2 ⟨hj, h2 j hj⟩⟩
  have c1 : #{i ∈ R.erase j | G j (f i)} = hits G R f j - 1 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hj, h2 j hj⟩)]; rfl
  have c2 : #{i ∈ R.erase j | ¬ G j (f i)} + hits G R f j = #R := by
    have a := card_filter_add_card_filter_not (s := R.erase j) (fun i => G j (f i))
    have b := card_erase_add_one hj
    omega
  have e : ∀ i ∈ R.erase j, phi (free G (R.erase i) f j) (hits G (R.erase i) f j) =
      phi (free G R f j - if G j (f i) then 1 else 0) (hits G R f j - if G j (f i) then 1 else 0) := by
    intro i hi
    rw [free_erase h3 (mem_of_mem_erase hi), hits_erase (mem_of_mem_erase hi)]
  rw [sum_congr rfl e]
  generalize free G R f j = D at *
  generalize hits G R f j = K at *
  rw [← sum_filter_add_sum_filter_not (R.erase j) (fun i => G j (f i))]
  rw [sum_congr rfl (g := fun _ => phi (D - 1) (K - 1)) (fun i hi => by rw [ite_eq_left (mem_filter.1 hi).2]),
    sum_congr (s₁ := {i ∈ R.erase j | ¬ G j (f i)}) rfl (g := fun _ => phi D K)
      (fun i hi => by rw [ite_eq_right (mem_filter.1 hi).2, Nat.sub_zero, Nat.sub_zero])]
  rw [sum_const, sum_const, c1, nsmul_eq_mul, nsmul_eq_mul, mul_phi, ← c2]
  have a := logs_succ (D := D) K1
  have b := mul_phi D K
  push_cast
  linarith

/-- The bound is attained. -/
def Tight (G : α → β → Prop) (R : Finset α) (τ : α → β) : Prop :=
  (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) = ∑ f ∈ fill G R τ, cost G R f

/-- The sum over the first row of the exposure. -/
lemma cost_sum (h0 : R.Nonempty) (hf : f ∈ fill G R τ) :
    ∑ i ∈ R, (Real.log (free G R f i) + cost G (R.erase i) f) = #R * cost G R f := by
  unfold cost
  rw [mul_sum, sum_add_distrib]
  rw [sum_comm' (s := R) (t := fun i => R.erase i) (t' := R) (s' := fun j => R.erase j)
    (by intro x y; simp only [mem_erase]; tauto), ← sum_add_distrib]
  exact sum_congr rfl fun j hj => column_sum hf hj

theorem orders (G : α → β → Prop) : ∀ (N : ℕ) (R : Finset α), #R = N → ∀ τ : α → β,
    (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) ≤ ∑ f ∈ fill G R τ, cost G R f := by
  intro N
  induction N with
  | zero =>
    intro R hR τ
    rw [card_eq_zero] at hR
    subst hR
    have : #(fill G ∅ τ) ≤ 1 := by
      apply card_le_one.2
      intro f hf g hg
      funext i
      rw [(mem_fill.1 hf).1 i (by simp), (mem_fill.1 hg).1 i (by simp)]
    have : #(fill G ∅ τ) = 0 ∨ #(fill G ∅ τ) = 1 := by omega
    rcases this with h | h <;> simp [h, cost]
  | succ N ih =>
    intro R hR τ
    have h0 : R.Nonempty := card_pos.1 (by omega)
    have n0 : (0 : ℝ) < #R := by exact_mod_cast card_pos.2 h0
    have step : ∀ i ∈ R, (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) ≤
        ∑ f ∈ fill G R τ, (Real.log (free G R f i) + cost G (R.erase i) f) := by
      intro i hi
      refine (row_step hi).1.trans ?_
      rw [sum_add_distrib, sum_add_distrib, by_value hi (cost G (R.erase i))]
      apply add_le_add
      · exact sum_le_sum fun f hf => by rw [free_eq (mem_fill.1 hf).1]
      · apply sum_le_sum
        intro f hf
        rw [le_div_iff₀ (left_pos hf), mul_comm]
        exact ih (R.erase i) (by rw [card_erase_of_mem hi, hR]; rfl) f
    have total : ∑ i ∈ R, ∑ f ∈ fill G R τ, (Real.log (free G R f i) + cost G (R.erase i) f) =
        #R * ∑ f ∈ fill G R τ, cost G R f := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun f hf => cost_sum h0 hf
    have := sum_le_sum step
    rw [total, sum_const, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this n0

/-- Equality passes to every step of every order. -/
theorem tight_step (h : Tight G R τ) {i : α} (hi : i ∈ R) (ne : (fill G R τ).Nonempty) :
    (∀ f ∈ fill G R τ, left G R f i * free G R τ i = #(fill G R τ)) ∧
    (∀ k, G i k → (∀ l, l ∉ R → τ l ≠ k) → ∃ f ∈ fill G R τ, f i = k) ∧
    ∀ f ∈ fill G R τ, Tight G (R.erase i) f := by
  have h0 : R.Nonempty := ⟨i, hi⟩
  have low : ∀ i ∈ R, ∀ f ∈ fill G R τ, Real.log (left G R f i) ≤ (∑ g ∈ fill G (R.erase i) f, cost G (R.erase i) g) / left G R f i := by
    intro i hi f hf
    rw [le_div_iff₀ (left_pos hf), mul_comm]
    exact orders G _ (R.erase i) rfl f
  have fr : ∀ i ∈ R, ∑ f ∈ fill G R τ, Real.log (free G R f i) = ∑ f ∈ fill G R τ, Real.log (free G R τ i) :=
    fun i _ => sum_congr rfl fun f hf => by rw [free_eq (mem_fill.1 hf).1]
  have step2 : ∀ i ∈ R, ∑ f ∈ fill G R τ, (Real.log (free G R τ i) + Real.log (left G R f i)) ≤
      ∑ f ∈ fill G R τ, (Real.log (free G R f i) + cost G (R.erase i) f) := by
    intro i hi
    rw [sum_add_distrib, sum_add_distrib, by_value hi (cost G (R.erase i)), fr i hi]
    exact add_le_add le_rfl (sum_le_sum (low i hi))
  have step : ∀ i ∈ R, (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) ≤
      ∑ f ∈ fill G R τ, (Real.log (free G R f i) + cost G (R.erase i) f) := fun i hi => (row_step hi).1.trans (step2 i hi)
  have total : ∑ i ∈ R, ∑ f ∈ fill G R τ, (Real.log (free G R f i) + cost G (R.erase i) f) =
      ∑ _i ∈ R, (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) := by
    rw [sum_comm, sum_const, nsmul_eq_mul, h, mul_sum]
    exact sum_congr rfl fun f hf => cost_sum h0 hf
  have e := (sum_eq_sum_iff_of_le step).1 total.symm i hi
  have a := (row_step (G := G) (τ := τ) hi).1
  have b := step2 i hi
  have r := (row_step (G := G) (τ := τ) hi).2 (by linarith)
  refine ⟨r.1, fun k h1 h2 => r.2 k h1 h2 ne, fun f hf => ?_⟩
  have e2 : ∑ f ∈ fill G R τ, Real.log (left G R f i) =
      ∑ f ∈ fill G R τ, (∑ g ∈ fill G (R.erase i) f, cost G (R.erase i) g) / left G R f i := by
    have c : ∑ f ∈ fill G R τ, (Real.log (free G R τ i) + Real.log (left G R f i)) =
      ∑ f ∈ fill G R τ, (Real.log (free G R f i) + cost G (R.erase i) f) := by linarith
    rw [sum_add_distrib, sum_add_distrib, by_value hi (cost G (R.erase i)), fr i hi] at c
    linarith
  have := (sum_eq_sum_iff_of_le (low i hi)).1 e2 f hf
  rw [eq_div_iff (left_pos hf).ne', mul_comm] at this
  exact this

end DiagonalUpper
