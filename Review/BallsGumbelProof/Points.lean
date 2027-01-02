module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Counting tuples and truncated inclusion and exclusion -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology
open scoped Classical Nat

section
variable {ι : Type} [Fintype ι]

lemma count_cons (A B : Finset ι) (k : ℕ) :
    #{L : Fin (k + 1) → ι | Function.Injective L ∧ L 0 ∈ B ∧ ∀ i : Fin k, L i.succ ∈ A} =
      ∑ b ∈ B, #{L : Fin k → ι | Function.Injective L ∧ ∀ i, L i ∈ A.erase b} := by
  rw [← card_sigma]
  refine card_bij' (fun L _ => ⟨L 0, fun i => L i.succ⟩) (fun s _ => Fin.cons s.1 s.2) ?_ ?_ ?_ ?_
  · intro L hL
    rw [mem_filter] at hL
    rw [mem_sigma, mem_filter]
    refine ⟨hL.2.2.1, mem_univ _, fun i j h => Fin.succ_injective _ (hL.2.1 h), fun i => ?_⟩
    rw [mem_erase]
    exact ⟨fun h => Fin.succ_ne_zero i (hL.2.1 h), hL.2.2.2 i⟩
  · intro s hs
    rw [mem_sigma, mem_filter] at hs
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, by simpa using hs.1, fun i => by simpa using (mem_erase.1 (hs.2.2.2 i)).2⟩
    rw [Fin.cons_injective_iff]
    refine ⟨?_, hs.2.2.1⟩
    rintro ⟨i, hi⟩
    exact (mem_erase.1 (hs.2.2.2 i)).1 hi
  · intro L _
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · intro s _
    simp

lemma count_all (A : Finset ι) (k : ℕ) :
    #{L : Fin k → ι | Function.Injective L ∧ ∀ i, L i ∈ A} = (#A).descFactorial k := by
  induction k generalizing A with
  | zero =>
    rw [Nat.descFactorial_zero, card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext L
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    have h := count_cons A A k
    have e : #{L : Fin (k + 1) → ι | Function.Injective L ∧ ∀ i, L i ∈ A} =
        #{L : Fin (k + 1) → ι | Function.Injective L ∧ L 0 ∈ A ∧ ∀ i : Fin k, L i.succ ∈ A} := by
      congr 1; ext L; simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ]
    rw [e, h, sum_congr rfl fun b hb => by rw [ih, card_erase_of_mem hb], sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos #A with h0 | h0
    · rw [h0]; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hm, Nat.succ_descFactorial_succ]; simp

lemma count_first {A B : Finset ι} (h : B ⊆ A) (k : ℕ) :
    #{L : Fin (k + 1) → ι | Function.Injective L ∧ L 0 ∈ B ∧ ∀ i : Fin k, L i.succ ∈ A} =
      #B * (#A - 1).descFactorial k := by
  rw [count_cons, sum_congr rfl fun b hb => by rw [count_all, card_erase_of_mem (h hb)], sum_const, smul_eq_mul]
end

lemma desc_div (M k : ℕ) : (M.descFactorial k : ℝ) / k ! = M.choose k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
  field_simp

lemma alternating (M K : ℕ) :
    |∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((M.descFactorial k : ℝ) / k !) - (if M = 0 then 1 else 0)| ≤
      (M.descFactorial K : ℝ) / K ! := by
  simp only [desc_div]
  rcases M with _ | M
  · rw [sum_eq_single 0]
    · simp
    · intro b _ hb
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]; simp
    · simp
  · have h := Int.alternating_sum_range_choose_eq_choose (n := M) (m := K)
    have h2 : ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((M + 1).choose k : ℝ) = (-1) ^ K * M.choose K := by exact_mod_cast h
    rw [h2]
    simp only [Nat.succ_ne_zero, if_false, sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast Nat.choose_le_choose K (Nat.le_succ M)

/-- A limit from approximations at every level. -/
lemma approx {α : Type} {l : Filter α} {f : α → ℝ} {g e : ℕ → α → ℝ} {G E : ℕ → ℝ} {c : ℝ}
    (h : ∀ K, ∀ᶠ a in l, |g K a - f a| ≤ e K a) (hg : ∀ K, Tendsto (g K) l (𝓝 (G K))) (he : ∀ K, Tendsto (e K) l (𝓝 (E K)))
    (hG : Tendsto G atTop (𝓝 c)) (hE : Tendsto E atTop (𝓝 0)) : Tendsto f l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 hG (ε / 4) (by positivity)).and (Metric.tendsto_nhds.1 hE (ε / 4) (by positivity))
  obtain ⟨K, h2, h3⟩ := h1.exists
  filter_upwards [h K, Metric.tendsto_nhds.1 (hg K) (ε / 4) (by positivity), Metric.tendsto_nhds.1 (he K) (ε / 4) (by positivity)] with a a1 a2 a3
  rw [Real.dist_eq] at *
  rw [abs_lt] at *
  rw [abs_le] at a1
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, h2.1, h2.2, h3.1, h3.2]

lemma exp_partial (x : ℝ) : Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (x ^ k / k !)) atTop (𝓝 (Real.exp (-x))) := by
  have h : HasSum (fun k : ℕ => (-x) ^ k / k !) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have h2 := (tendsto_add_atTop_iff_nat 1).2 h.tendsto_sum_nat
  refine h2.congr fun K => sum_congr rfl fun k _ => ?_
  rw [neg_pow]; ring

lemma pow_fact (x : ℝ) : Tendsto (fun K : ℕ => x ^ K / K !) atTop (𝓝 0) := FloorSemiring.tendsto_pow_div_factorial_atTop x

end BallsGumbel
