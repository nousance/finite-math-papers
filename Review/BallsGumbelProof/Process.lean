module

public import Review.BallsGumbelProof.Points
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Limits of the two basic probabilities from factorial moments -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology
open scoped Classical Nat

section
variable {Ω : Type}

/-- The mean of F over a finite set of outcomes. -/
def avg (S : Finset Ω) (F : Ω → ℝ) : ℝ := (∑ ω ∈ S, F ω) / #S
/-- The proportion of outcomes with a property. -/
def prb (S : Finset Ω) (P : Ω → Prop) : ℝ := (#{ω ∈ S | P ω} : ℝ) / #S

lemma prb_avg (S : Finset Ω) (P : Ω → Prop) : prb S P = avg S fun ω => if P ω then 1 else 0 := by
  unfold prb avg; rw [card_filter]; push_cast; rfl

lemma avg_mono {S : Finset Ω} {F G : Ω → ℝ} (h : ∀ ω ∈ S, F ω ≤ G ω) : avg S F ≤ avg S G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma avg_add (S : Finset Ω) (F G : Ω → ℝ) : avg S (fun ω => F ω + G ω) = avg S F + avg S G := by
  unfold avg; rw [sum_add_distrib, add_div]
lemma avg_sub (S : Finset Ω) (F G : Ω → ℝ) : avg S (fun ω => F ω - G ω) = avg S F - avg S G := by
  unfold avg; rw [sum_sub_distrib, sub_div]
lemma avg_mul (S : Finset Ω) (c : ℝ) (F : Ω → ℝ) : avg S (fun ω => c * F ω) = c * avg S F := by
  unfold avg; rw [← mul_sum, mul_div_assoc]
lemma avg_sum {κ : Type} (S : Finset Ω) (T : Finset κ) (F : κ → Ω → ℝ) :
    avg S (fun ω => ∑ k ∈ T, F k ω) = ∑ k ∈ T, avg S (F k) := by
  unfold avg; rw [sum_comm, Finset.sum_div]
lemma avg_one {S : Finset Ω} (h : S.Nonempty) : avg S (fun _ => 1) = 1 := by
  unfold avg; rw [sum_const, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast h.card_pos.ne')
lemma avg_abs (S : Finset Ω) (F : Ω → ℝ) : |avg S F| ≤ avg S fun ω => |F ω| := by
  unfold avg; rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma prb_nonneg (S : Finset Ω) (P : Ω → Prop) : 0 ≤ prb S P := by unfold prb; positivity
lemma prb_le_one (S : Finset Ω) (P : Ω → Prop) : prb S P ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)
lemma prb_mono {S : Finset Ω} {P Q : Ω → Prop} (h : ∀ ω ∈ S, P ω → Q ω) : prb S P ≤ prb S Q := by
  unfold prb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun ω hω => by
    rw [mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.1 hω.2⟩
end

variable {α : Type} {l : Filter α} {Ω ι : α → Type} [∀ a, Fintype (ι a)]

/-- The number of ordered tuples of distinct marked points above given levels. -/
def tuples {Ω ι : Type} [Fintype ι] (Z : ι → Ω → ℝ) (A : Ω → Finset ι) {k : ℕ} (x : Fin k → ℝ) (ω : Ω) : ℕ :=
  #{L : Fin k → ι | Function.Injective L ∧ ∀ i, L i ∈ A ω ∧ x i < Z (L i) ω}

variable {S : ∀ a, Finset (Ω a)} {Z : ∀ a, ι a → Ω a → ℝ} {A : ∀ a, Ω a → Finset (ι a)} {t : ℝ}

theorem void_limit (hA : ∀ a ω, ∀ I ∈ A a ω, t < Z a I ω)
    (h1 : ∀ (k : ℕ) (x : Fin k → ℝ), (∀ i, t ≤ x i) →
      Tendsto (fun a => avg (S a) fun ω => (tuples (Z a) (A a) x ω : ℝ)) l (𝓝 (Real.exp (-∑ i, x i))))
    (h2 : Tendsto (fun a => prb (S a) fun ω => ∃ I, t < Z a I ω ∧ I ∉ A a ω) l (𝓝 0)) :
    Tendsto (fun a => prb (S a) fun ω => ∀ I, Z a I ω ≤ t) l (𝓝 (Real.exp (-Real.exp (-t)))) := by
  have e : ∀ a k ω, tuples (Z a) (A a) (fun _ : Fin k => t) ω = (#(A a ω)).descFactorial k := by
    intro a k ω
    rw [← count_all]; unfold tuples; congr 1; ext L; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => forall_congr' fun i => and_iff_left_of_imp fun h => hA a ω _ h
  have m : ∀ k, Tendsto (fun a => avg (S a) fun ω => ((#(A a ω)).descFactorial k : ℝ)) l (𝓝 (Real.exp (-t) ^ k)) := by
    intro k
    have := h1 k (fun _ => t) fun _ => le_rfl
    simp only [e] at this
    rw [← Real.exp_natCast_mul]
    simpa using this
  have f : Tendsto (fun a => avg (S a) fun ω => if #(A a ω) = 0 then (1 : ℝ) else 0) l (𝓝 (Real.exp (-Real.exp (-t)))) := by
    refine approx (g := fun K a => ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((avg (S a) fun ω => ((#(A a ω)).descFactorial k : ℝ)) / k !))
      (e := fun K a => (avg (S a) fun ω => ((#(A a ω)).descFactorial K : ℝ)) / K !) (fun K => Eventually.of_forall fun a => ?_)
      (fun K => tendsto_finsetSum _ fun k _ => ((m k).div_const _).const_mul _) (fun K => (m K).div_const _)
      (exp_partial _) (pow_fact _)
    have h3 : ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((avg (S a) fun ω => ((#(A a ω)).descFactorial k : ℝ)) / k !) -
        (avg (S a) fun ω => if #(A a ω) = 0 then (1 : ℝ) else 0) = avg (S a) fun ω =>
          ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (((#(A a ω)).descFactorial k : ℝ) / k !) - (if #(A a ω) = 0 then 1 else 0) := by
      rw [avg_sub, avg_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [avg_mul]; congr 1
      simp only [div_eq_inv_mul]; rw [avg_mul]
    rw [h3]
    refine (avg_abs _ _).trans ((avg_mono fun ω _ => alternating _ _).trans (le_of_eq ?_))
    simp only [div_eq_inv_mul]; rw [avg_mul]
  refine tendsto_of_tendsto_of_dist f (squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h2)
  rw [Real.dist_eq, prb_avg, prb_avg, ← avg_sub]
  refine (avg_abs _ _).trans (avg_mono fun ω _ => ?_)
  by_cases h : ∃ I, t < Z a I ω ∧ I ∉ A a ω
  · rw [ite_eq_left h]; split_ifs <;> simp
  · rw [ite_eq_right h]
    push Not at h
    have : #(A a ω) = 0 ↔ ∀ I, Z a I ω ≤ t := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      exact forall_congr' fun I => ⟨fun q => not_lt.1 fun r => q (h I r), fun q r => (hA a ω I r).not_ge q⟩
    by_cases q : ∀ I, Z a I ω ≤ t
    · rw [ite_eq_left q, ite_eq_left (this.2 q)]; simp
    · rw [ite_eq_right q, ite_eq_right fun r => q (this.1 r)]; simp

theorem single_limit {s : ℝ} (hs : t ≤ s) (hA : ∀ a ω, ∀ I ∈ A a ω, t < Z a I ω)
    (h1 : ∀ (k : ℕ) (x : Fin k → ℝ), (∀ i, t ≤ x i) →
      Tendsto (fun a => avg (S a) fun ω => (tuples (Z a) (A a) x ω : ℝ)) l (𝓝 (Real.exp (-∑ i, x i))))
    (h2 : Tendsto (fun a => prb (S a) fun ω => ∃ I, t < Z a I ω ∧ I ∉ A a ω) l (𝓝 0)) :
    Tendsto (fun a => prb (S a) fun ω => ∃ I, s < Z a I ω ∧ ∀ J, J ≠ I → Z a J ω ≤ t) l
      (𝓝 (Real.exp (-s) * Real.exp (-Real.exp (-t)))) := by
  set B : ∀ a, Ω a → Finset (ι a) := fun a ω => {I ∈ A a ω | s < Z a I ω} with hB
  have hBA : ∀ a ω, B a ω ⊆ A a ω := fun a ω => filter_subset _ _
  have e : ∀ a k ω, tuples (Z a) (A a) (Fin.cons s (fun _ : Fin k => t) : Fin (k + 1) → ℝ) ω =
      #(B a ω) * (#(A a ω) - 1).descFactorial k := by
    intro a k ω
    rw [← count_first (hBA a ω)]; unfold tuples; congr 1; ext L
    simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hB]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => and_iff_left_of_imp fun h => hA a ω _ h
  have m : ∀ k, Tendsto (fun a => avg (S a) fun ω => ((#(B a ω) : ℝ) * ((#(A a ω) - 1).descFactorial k : ℝ))) l
      (𝓝 (Real.exp (-s) * Real.exp (-t) ^ k)) := by
    intro k
    have := h1 (k + 1) (Fin.cons s (fun _ : Fin k => t)) (Fin.cases (by simpa using hs) (by simp))
    simp only [e] at this
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at this
    convert this using 3; ring
  have f : Tendsto (fun a => avg (S a) fun ω => (#(B a ω) : ℝ) * (if #(A a ω) - 1 = 0 then (1 : ℝ) else 0)) l
      (𝓝 (Real.exp (-s) * Real.exp (-Real.exp (-t)))) := by
    refine approx (g := fun K a => ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k *
        ((avg (S a) fun ω => ((#(B a ω) : ℝ) * ((#(A a ω) - 1).descFactorial k : ℝ))) / k !))
      (e := fun K a => (avg (S a) fun ω => ((#(B a ω) : ℝ) * ((#(A a ω) - 1).descFactorial K : ℝ))) / K !)
      (fun K => Eventually.of_forall fun a => ?_)
      (fun K => tendsto_finsetSum _ fun k _ => ((m k).div_const _).const_mul _) (fun K => (m K).div_const _)
      (((exp_partial (Real.exp (-t))).const_mul (Real.exp (-s))).congr fun K => ?_)
      (by simpa [mul_div_assoc] using (pow_fact (Real.exp (-t))).const_mul (Real.exp (-s)))
    · have h3 : ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((avg (S a) fun ω => ((#(B a ω) : ℝ) * ((#(A a ω) - 1).descFactorial k : ℝ))) / k !) -
          (avg (S a) fun ω => (#(B a ω) : ℝ) * (if #(A a ω) - 1 = 0 then (1 : ℝ) else 0)) = avg (S a) fun ω =>
            (#(B a ω) : ℝ) * (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (((#(A a ω) - 1).descFactorial k : ℝ) / k !) -
              (if #(A a ω) - 1 = 0 then 1 else 0)) := by
        simp only [mul_sub, mul_sum]
        rw [avg_sub, avg_sum]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [div_eq_mul_inv, mul_comm (avg _ _), ← mul_assoc, ← avg_mul]
        congr 1; funext ω; ring
      rw [h3]
      refine (avg_abs _ _).trans (le_trans (b := avg (S a) fun ω => ((K ! : ℝ)⁻¹ * ((#(B a ω) : ℝ) * ((#(A a ω) - 1).descFactorial K : ℝ))))
        (avg_mono fun ω _ => ?_) (le_of_eq ?_))
      · rw [abs_mul, Nat.abs_cast]
        refine (mul_le_mul_of_nonneg_left (alternating _ _) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        rw [div_eq_mul_inv]; ring
      · rw [avg_mul, div_eq_inv_mul]
    · rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
  refine tendsto_of_tendsto_of_dist f (squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h2)
  rw [Real.dist_eq, prb_avg, prb_avg, ← avg_sub]
  refine (avg_abs _ _).trans (avg_mono fun ω _ => ?_)
  have c1 : (#(B a ω) : ℝ) * (if #(A a ω) - 1 = 0 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs with h
    · have : #(B a ω) ≤ 1 := (card_le_card (hBA a ω)).trans (by omega)
      rw [mul_one]; exact_mod_cast this
    · simp
  have c0 : 0 ≤ (#(B a ω) : ℝ) * (if #(A a ω) - 1 = 0 then (1 : ℝ) else 0) := by positivity
  by_cases h : ∃ I, t < Z a I ω ∧ I ∉ A a ω
  · rw [ite_eq_left h, abs_le]; split_ifs at c0 c1 ⊢ <;> constructor <;> linarith
  · rw [ite_eq_right h]
    push Not at h
    have mB : ∀ I, I ∈ B a ω ↔ s < Z a I ω := fun I => by
      rw [hB, mem_filter]; exact and_iff_right_of_imp fun q => h I (hs.trans_lt q)
    refine le_of_eq (abs_eq_zero.2 (sub_eq_zero.2 ?_))
    split_ifs with h3 h4 h4
    · obtain ⟨I, i1, i2⟩ := h4
      have : B a ω = {I} := by
        ext J; rw [mB, mem_singleton]
        exact ⟨fun q => by_contra fun r => (i2 J r).not_gt (hs.trans_lt q), fun q => q ▸ i1⟩
      rw [this]; simp
    · have : B a ω = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro I hI
        refine h4 ⟨I, (mB I).1 hI, fun J hJ => not_lt.1 fun q => ?_⟩
        have : 1 < #(A a ω) := one_lt_card.2 ⟨J, h J q, I, hBA a ω hI, hJ⟩
        omega
      rw [this]; simp
    · obtain ⟨I, i1, i2⟩ := h4
      obtain ⟨J, j1, K, k1, jk⟩ := one_lt_card.1 (show 1 < #(A a ω) by omega)
      have u : ∀ J ∈ A a ω, J = I := fun J hJ => by_contra fun r => (i2 J r).not_gt (hA a ω J hJ)
      exact absurd ((u J j1).trans (u K k1).symm) jk
    · simp

end BallsGumbel
