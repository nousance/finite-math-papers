module

public import Review.CorankExtraProof.Laws

@[expose] public section

/-!
# Uniform rates for fair bits

The square upper bound is the binary estimate behind the theorem on signs. Rectangles follow by
appending rows, and the lower bounds count matrices of the exact rank.
-/

noncomputable section
namespace CorankExtra

variable {m n k : ℕ}

def error (n k : ℕ) (p : ℝ) : ℝ := |(-Real.logb 2 p) / ((n : ℝ) * k) - 1|

lemma error_le {p ε : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hl : (2 : ℝ) ^ (-(n : ℝ)*k) ≤ p) (hu : p ≤ (2 : ℝ) ^ (-(1-ε)*n*k)) : error n k p ≤ ε := by
  have hx : 0 < (n : ℝ) * k := by positivity
  have h := Corank.log_ratio (p := p) (ε := ε) hx (by rwa [← neg_mul]) (by rwa [← mul_assoc])
  unfold error Real.logb
  rwa [← neg_div, div_div]

theorem bits_rectangle (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k ≤ m → m ≤ n →
      let q := exact (bits m n) k
      let p := tail (bits m n) k
      (2 : ℝ) ^ (-(n : ℝ)*k) ≤ q ∧ q ≤ p ∧ p ≤ (2 : ℝ) ^ (-(1-ε)*n*k) ∧
      error n k q ≤ ε ∧ error n k p ≤ ε := by
  obtain ⟨N, h⟩ := Corank.binary ℝ hε
  refine ⟨N, fun m n k hn hk hkm hmn => ?_⟩
  have hl := bits_exact_lower hk hkm hmn
  have he := bits_exact_le m n k
  have hu := (bits_square_upper k hmn).trans
    ((bits_square n k).trans_le (h n k hn hk (hkm.trans hmn)).2)
  have hn' : 0 < n := by omega
  exact ⟨hl, he, hu, error_le hn' hk hl (he.trans hu), error_le hn' hk (hl.trans he) hu⟩

theorem bits_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k ≤ n →
      let p := tail (bits n n) k
      (2 : ℝ) ^ (-(n : ℝ)*k) ≤ p ∧ p ≤ (2 : ℝ) ^ (-(1-ε)*n*k) ∧ error n k p ≤ ε := by
  obtain ⟨N, h⟩ := bits_rectangle ε hε
  refine ⟨N, fun n k hn hk hkn => ?_⟩
  obtain ⟨hl, he, hu, _, hp⟩ := h n n k hn hk hkn le_rfl
  exact ⟨hl.trans he, hu, hp⟩

theorem bits_base (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k ≤ n → tail (bits n n) k ≤ (1/2 + ε) ^ (k*n) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let δ := Real.logb 2 (1 + 2 * ε)
  have hδ : 0 < δ := Real.logb_pos (by norm_num) (by linarith)
  have base : (2 : ℝ) ^ (δ - 1) = 1/2 + ε := by
    rw [Real.rpow_sub_one (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    ring
  obtain ⟨N, h⟩ := bits_uniform δ hδ
  refine ⟨N, fun n k hn hk hkn => (h n k hn hk hkn).2.1.trans (le_of_eq ?_)⟩
  rw [← base, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
  congr 1
  ring

end CorankExtra
