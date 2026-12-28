module

public import Review.ExpansionProof.SquareDeletion
public import Review.ExpansionProof.SmithDefs

@[expose] public section

/-! # Uniform square gap from compression and the arithmetic tail -/

noncomputable section
namespace FiniteMath.Boundary.Square

open Finset Filter

variable {m n d : ℕ} {r p b A B : ℝ}

private theorem or_bound (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    {E F : Sample n n → Prop} (hE : prob r p b E ≤ A) (hF : prob r p b F ≤ B) :
    prob r p b (fun x => E x ∨ F x) ≤ A + B :=
  (prob_or_le hr hp hb _ _).trans (add_le_add hE hF)

private theorem union_bound (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hd : d ≤ n)
    {E : Fin d → Sample n n → Prop} (hE : ∀ i, prob r p b (E i) ≤ A) (hA : 0 ≤ A) :
    prob r p b (fun x => ∃ i, E i x) ≤ n * A := by
  refine (prob_exists_le hr hp hb E).trans ((sum_le_sum fun i _ => hE i).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hA

/-- The union is over fixed positions. There are n row choices and fewer
than n² ordered choices for two columns. -/
theorem square_union {ρ δ α ν c : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hb : 0 ≤ b)
    (hheight : ∀ h : ℕ, 1 ≤ (3/5 : ℝ)^(m+2) * (2 * ((m+2 : ℕ) : ℝ) * h + 1) →
      Real.exp (κ * (m+2 : ℕ)) ≤ (h : ℝ))
    (hcomp : prob ρ (pos ρ δ) (neg ρ δ) (leftCompressed (n := m+2) α ν) ≤ c^(m+2))
    (hover : prob ρ (pos ρ δ) (neg ρ δ)
      (oversized (m := m+2) (l := m+2) ρ δ α ν (3/5)) ≤ (1/4 : ℝ)^(m+2))
    (hrow : ∀ i : Fin (m+2), prob ρ (pos ρ δ) (neg ρ δ) (rowTest α ν i) ≤
      (1/4 : ℝ)^(m+2) + b^(m+2))
    (htwo : ∀ (j : Fin (m+2)) (k : Fin (m+1)),
      prob ρ (pos ρ δ) (neg ρ δ) (twoTests α ν j k) ≤
        (1/4 : ℝ)^(m+2) + ((3/5 : ℝ)^(m+2))^2) :
    let n := m+2
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x) ≤
      c^n + (c^n + ((1/4 : ℝ)^n +
        ((n : ℝ) * ((1/4 : ℝ)^n + b^n) +
         (n : ℝ) * (n * ((1/4 : ℝ)^n + ((3/5 : ℝ)^n)^2))))) := by
  have hp := pos_nonneg hρ' hδ
  have hm := neg_nonneg hρ' hδ
  have htrans := (prob_transpose (r := ρ) (p := pos ρ δ) (b := neg ρ δ)
    (leftCompressed (n := m+2) α ν)).trans_le hcomp
  refine (prob_mono hρ hp hm (fun x => deletion_cover hρ hρ' hδ α ν x hheight)).trans ?_
  refine or_bound hρ hp hm hcomp (or_bound hρ hp hm htrans (or_bound hρ hp hm hover
    (or_bound hρ hp hm (union_bound hρ hp hm le_rfl hrow (by positivity)) ?_)))
  exact union_bound hρ hp hm le_rfl
    (fun j => union_bound hρ hp hm (Nat.le_succ _) (htwo j) (by positivity)) (by positivity)

/-- Fix the localization parameters and a common input window first. The
second atom slack uses the actual tail exponent returned by the arithmetic
theorem. The final window, base and onset are uniform in the entry law. -/
theorem gap_from_compression (hSmith : SmithTail) (T : ℝ) (hT : 0 ≤ T) :
    ∃ w C : ℝ, 0 < w ∧ 0 < C ∧ C < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ)*δ^2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x) ≤ C^n := by
  obtain ⟨α, ν, w₀, c, hα, hα', hν, hν', hw₀, hc, hc', hcomp⟩ := compression_gap T hT
  obtain ⟨w₁, hw₁, hw₁', hfirst⟩ := oversized_bound hα hα' hν hν'
    (show (1/2 : ℝ) < 3/5 by norm_num) T hT
  obtain ⟨w₂, γ, hw₂, hγ, htail⟩ := hSmith T κ κ_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  obtain ⟨a, b, ha, hb, hb', hfresh⟩ := exists_fresh_base γ hγ
  obtain ⟨w₃, hw₃, _, hsecond⟩ := oversized_bound hα hα' hν hν' ha T hT
  obtain ⟨C, hC, hC', hbase⟩ := union_base c b hc hc' hb hb'
  refine ⟨min (min w₀ w₁) (min w₂ w₃), C, by positivity, hC, hC', ?_⟩
  filter_upwards [eventually_ge_atTop (M+2), hcomp, hfirst, hsecond, hbase,
    eventually_height, eventually_bias_small T] with n hn hl h₁ h₂ hsum hh hd ρ δ hρ hρ' hT'
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2, by omega⟩
  simp only [le_min_iff] at hρ'
  have hδ := hd δ hT'
  have hρ₁ : ρ ≤ 1 := hρ'.1.2.trans (hw₁'.trans (by norm_num))
  have hatom := h₁ ρ δ hρ hρ'.1.2 hδ hT'
  refine (square_union hρ hρ₁ hδ hb.le hh (hl ρ δ hρ hρ'.1.1 hT')
    (hatom _ le_rfl (by omega)) ?_ ?_).trans hsum
  · intro i
    refine (rowTest_le hρ hρ₁ hδ (show 0 ≤ a by linarith) α ν i).trans
      (add_le_add (h₂ ρ δ hρ hρ'.2.2 hδ hT' (m+1) (by omega) (by omega)) ?_)
    have hδ' : ((m+1 : ℕ) : ℝ)*δ^2 ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (sq_nonneg δ)).trans hT'
    refine (mul_le_mul_of_nonneg_right
      (hM (m+1) (by omega) ρ δ hρ hρ'.2.1 hδ') (pow_nonneg (by linarith) _)).trans ?_
    exact hfresh (m+1) (Nat.succ_pos _)
  · intro j k
    refine (twoTests_le hρ hρ₁ hδ (show (0 : ℝ) ≤ 3/5 by norm_num) α ν j k).trans ?_
    exact add_le_add (hatom m (by omega) le_rfl) le_rfl

end FiniteMath.Boundary.Square
end
