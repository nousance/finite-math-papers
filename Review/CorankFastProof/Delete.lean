module

public import FiniteMath.Corank.GraphLaw

@[expose] public section

/-! # Deleting several columns at once

An independent list of binary kernel vectors is removed one vector at a time. -/

noncomputable section
namespace CorankFast
open Finset Sparse Matrix SignRank
open scoped BigOperators Classical

variable {n k d N : ℕ}

lemma minor_kills {A : Square (n+1)} {x : Vec (n+1)} {p : Fin (n+1)} (r : Fin (n+1))
    (hA : Kills A x) (hp : x p = 0) : Kills (minor r p A) (fun i => x (p.succAbove i)) := by
  funext a
  have h : ∑ j, bit (A (r.succAbove a) j) * x j = 0 := congrFun hA (r.succAbove a)
  rw [Fin.sum_univ_succAbove _ p, hp, mul_zero, zero_add] at h
  exact h

lemma Kills.sub_smul {A : Square n} {x v : Vec n} (hx : Kills A x) (hv : Kills A v) (c : ZMod 2) :
    Kills A (x - c • v) := by
  unfold Kills at *
  rw [mulVec_sub, mulVec_smul, hx, hv, smul_zero, sub_zero]

/-- The total number of forced bits. -/
def forcedBits (N d : ℕ) : ℕ := ∑ i ∈ range d, (N + i + 1)

variable (K : Type*) [Field K]

theorem delete : ∀ (d : ℕ) (w : Fin d → Vec (N+d)), LinearIndependent (ZMod 2) w →
    prob (fun A : Square (N+d) => (∀ j, Kills A (w j)) ∧ k + d ≤ N + d - (bits K A).rank) ≤
      tail K N k / 2^forcedBits N d
  | 0, w, _ => by
    rw [forcedBits, range_zero, sum_empty, pow_zero, div_one, GraphLaw.prob_eq_pr, tail,
      GraphLaw.prob_eq_pr]
    exact Smooth.pr_mono fun _ h => h.2
  | d+1, w, hw => by
    obtain ⟨p, hp⟩ := pivot (hw.ne_zero 0)
    let y (j : Fin d) : Vec (N+d+1) := w j.succ - w j.succ p • w 0
    have hy (j) : y j p = 0 := by
      change w j.succ p - w j.succ p * w 0 p = 0
      rw [hp, mul_one, sub_self]
    let w' (j : Fin d) : Vec (N+d) := fun i => y j (p.succAbove i)
    have hw' : LinearIndependent (ZMod 2) w' := by
      rw [Fintype.linearIndependent_iff] at hw ⊢
      intro c hc j
      have h0 : ∑ j, c j • y j = 0 := by
        funext i
        cases i using Fin.succAboveCases p with
        | x => simp [hy]
        | p i =>
          have := congrFun hc i
          simpa [w'] using this
      have h1 := hw (Fin.cons (-∑ j, c j * w j.succ p) c) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← h0]
        simp only [y, smul_sub, sum_sub_distrib, smul_smul, neg_smul, sum_smul]
        abel) j.succ
      simpa using h1
    let P (B : Square (N+d)) := (∀ j, Kills B (w' j)) ∧ k + d ≤ N + d - (bits K B).rank
    have hP : prob (fun A : Square (N+d+1) => (∀ j, Kills A (w j)) ∧
        k + (d+1) ≤ N + (d+1) - (bits K A).rank) ≤
        prob (fun A : Square (N+d+1) => Kills A (w 0) ∧ P (minor (Fin.last _) p A)) := by
      rw [GraphLaw.prob_eq_pr, GraphLaw.prob_eq_pr]
      apply Smooth.pr_mono
      intro A h
      refine ⟨h.1 0, fun j => minor_kills _ (Kills.sub_smul (h.1 j.succ) (h.1 0) _) (hy j), ?_⟩
      exact minor_corank K _ _ A h.2
    refine hP.trans ?_
    have hj : prob (fun A : Square (N+d+1) => Kills A (w 0) ∧ P (minor (Fin.last _) p A)) =
        prob P / 2^(N+d+1) := by
      unfold prob
      rw [joint_probability (n := N+d) hp (Fin.last _) P, Rat.cast_div, Rat.cast_pow,
        Rat.cast_ofNat]
    have h3 : (2:ℝ)^forcedBits N (d+1) = 2^forcedBits N d * 2^(N+d+1) := by
      rw [forcedBits, sum_range_succ, pow_add _ _ (N+d+1)]; rfl
    rw [hj, h3, ← div_div]
    have h2 : (0:ℝ) ≤ 2^(N+d+1) := by positivity
    exact div_le_div_of_nonneg_right (delete d w' hw') h2

lemma forcedBits_eq (N d : ℕ) : 2*(forcedBits N d : ℝ) = 2*((N+d : ℕ):ℝ)*d - d*(d-1) := by
  induction d with
  | zero => simp [forcedBits]
  | succ d ih =>
    have : (forcedBits N (d+1) : ℝ) = forcedBits N d + (N+d+1) := by
      rw [forcedBits, sum_range_succ]; push_cast [forcedBits]; ring
    rw [this, mul_add, ih]
    push_cast
    ring

/-- A union bound with one exceptional event. -/
lemma pr_sum {X ι : Type*} [Fintype X] {P Q : X → Prop} {E : ι → X → Prop} (S : Finset ι)
    (h : ∀ x, P x → Q x ∨ ∃ a ∈ S, E a x) :
    Smooth.pr P ≤ Smooth.pr Q + ∑ a ∈ S, Smooth.pr (E a) := by
  unfold Smooth.pr
  rw [← expect_sum_comm, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  have h0 : 0 ≤ ∑ a ∈ S, Smooth.flag (E a x) := sum_nonneg fun _ _ => Smooth.flag_nonneg _
  by_cases hp : P x
  · rcases h x hp with hq | ⟨a, ha, he⟩
    · exact le_add_of_le_of_nonneg (Smooth.flag_mono fun _ => hq) h0
    · refine le_add_of_nonneg_of_le (Smooth.flag_nonneg _) ?_
      exact (Smooth.flag_mono fun _ => he).trans (single_le_sum
        (f := fun a => Smooth.flag (E a x)) (fun _ _ => Smooth.flag_nonneg _) ha)
  · rw [Smooth.flag, ite_eq_right hp]
    exact add_nonneg (Smooth.flag_nonneg _) h0

end CorankFast
