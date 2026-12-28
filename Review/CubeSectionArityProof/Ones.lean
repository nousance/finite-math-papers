module

public import Review.CubeSectionLanguageProof.Modular

@[expose] public section
/-! # Binary ones and sums of powers of two -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionArity.ArityProof

open Finset CubeSectionExamples
open scoped Classical

/-- The number of binary ones. -/
def ones (x : ℕ) : ℕ := (Nat.digits 2 x).count 1

lemma ones_step (x b : ℕ) (hb : b < 2) : ones (b + 2*x) = ones x + b := by
  unfold ones
  by_cases h : b = 0 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [Nat.digits_add 2 (by norm_num) b x hb (by tauto)]
    interval_cases b <;> simp

lemma ones_succ (x : ℕ) : ones (x+1) ≤ ones x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · have h1 := ones_step y 0 (by norm_num)
      have h2 := ones_step y 1 (by norm_num)
      rw [zero_add] at h1
      rw [show 2*y+1 = 1+2*y by ring, h2, h1]
    · have h1 := ones_step y 1 (by norm_num)
      have h2 := ones_step (y+1) 0 (by norm_num)
      have h3 := ih y (by omega)
      rw [zero_add] at h2
      rw [show 2*y+1+1 = 2*(y+1) by ring, h2, show 2*y+1 = 1+2*y by ring, h1]
      omega

lemma ones_add_pow (j x : ℕ) : ones (x + 2^j) ≤ ones x + 1 := by
  induction j generalizing x with
  | zero => exact ones_succ x
  | succ j ih =>
    have hb := Nat.mod_lt x (show 0 < 2 by norm_num)
    have h1 := ones_step (x/2) (x%2) hb
    have h2 := ones_step (x/2 + 2^j) (x%2) hb
    have h3 := ih (x/2)
    rw [Nat.mod_add_div] at h1
    have h4 : x%2 + 2*(x/2+2^j) = x + 2^(j+1) := by
      have := Nat.mod_add_div x 2
      rw [pow_succ]; omega
    rw [h4] at h2
    omega

lemma ones_list (E : List ℕ) : ones (E.map (2 ^ ·)).sum ≤ E.length := by
  induction E with
  | nil => simp [ones]
  | cons j E ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [add_comm]
    exact (ones_add_pow j _).trans (by omega)

/-- The equation `x₁ + ⋯ + x_m = 0` modulo three gives a count on `m` variables. -/
lemma count_mem {m : ℕ} (hm : m % 6 = 3) : (2^m - 2)/3 ∈ counts modular m := by
  have h := (Modular.modular_counts_proof.2.2.1 m hm).1
  refine ⟨⟨1, fun _ => ⟨m, by omega, {x | ∑ i, (1 : ZMod 3) * ((x i).val : ZMod 3) = 0}⟩, fun _ i => i⟩,
    fun _ => ⟨fun _ => 1, 0, fun _ => (by decide : (1 : ZMod 3) ≠ 0), rfl⟩, ?_⟩
  rw [← h]
  congr 1
  ext x
  simp [Formula.solutions]

lemma count_real {m : ℕ} (hm : m % 6 = 3) : (((2^m - 2)/3 : ℕ) : ℝ) = ((2:ℝ)^m - 2)/3 := by
  have h2 : 2 ≤ 2^m := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ∣ 2^m - 2 := by
    obtain ⟨n, rfl⟩ : ∃ n, m = 6*n+3 := ⟨m/6, by omega⟩
    have h4 : (64:ℕ)^n % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h5 : 2^(6*n+3) = 64^n*8 := by rw [pow_add, pow_mul]; norm_num
    rw [h5] at h2 ⊢
    omega
  rw [Nat.cast_div h3 (by norm_num), Nat.cast_sub h2]
  push_cast; rfl

lemma many_ones (T : ℕ) : ∃ k, ∃ a ∈ counts modular k, (1/4 : ℝ) * 2^k ≤ a ∧
    ∀ E : List ℕ, E.length ≤ T → a ≠ (E.map (2 ^ ·)).sum := by
  have hm : (6*T+3) % 6 = 3 := by omega
  refine ⟨6*T+3, _, count_mem hm, ?_, ?_⟩
  · rw [count_real hm]
    have : (8:ℝ) ≤ 2^(6*T+3) := by
      calc (8:ℝ) = 2^3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · intro E hE h
    have h1 := (Modular.modular_counts_proof.2.2.1 _ hm).2
    have h2 := ones_list E
    rw [← h] at h2
    unfold ones at h2
    omega

lemma increasing : ∃ δ : ℕ → ℝ, StrictMono δ ∧ ∀ n, ∃ k, ∃ a ∈ counts modular k, δ n = a / 2^k := by
  refine ⟨_, Modular.modular_counts_proof.2.2.2, fun n => ⟨6*n+3, _, count_mem (by omega), ?_⟩⟩
  rw [count_real (by omega)]

lemma poly_of_sum {f : ℕ → ℕ} {N : ℕ}
    (h : ∀ k, f k ≤ ∑ c ∈ range N, 3^c * (k+1)^(3^c - 1)) : ∃ c D : ℕ, ∀ k, f k ≤ c * (k+1)^D := by
  refine ⟨∑ c ∈ range N, 3^c, 3^N, fun k => (h k).trans ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun c hc => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hc).le)

end FiniteMath.Verification.CubeSectionArity.ArityProof
