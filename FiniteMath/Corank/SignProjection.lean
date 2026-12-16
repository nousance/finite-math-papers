module

public import FiniteMath.Corank.ProjectionBound
public import FiniteMath.Corank.SignRows

@[expose] public section

/-!
# Column projections for rectangular signs

Any choice of l columns retains the rank upper bound. Applying the
finite projection inequality to the alphabet of entire sign columns
gives a power comparison for every 0 < l ≤ n.
-/

noncomputable section
namespace SignRectangle
open Finset Matrix
open scoped Classical

variable (K : Type*) [Field K] {m n l k : ℕ}

private def columns (x : Rows m n) : Rows n m := fun j i => x i j

private lemma columns_injective : Function.Injective (columns (m := m) (n := n)) := by
  intro x y h
  exact funext fun i => funext fun j => congrFun (congrFun h j) i

theorem projection_count (m k : ℕ) (hl : 0 < l) (hln : l ≤ n) :
    #(words K m n (fun r => r ≤ m-k)) ^ l ≤ #(words K m l (fun r => r ≤ m-k)) ^ n := by
  let W := words K m n (fun r => r ≤ m-k)
  let V := words K m l (fun r => r ≤ m-k)
  let F := W.image columns
  have hcov (e : Fin l ↪ Fin n) : #(F.image (fun x => x ∘ e)) ≤ #V := by
    rw [← card_image_of_injective V columns_injective]
    apply card_le_card
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    let cut : Rows m l := fun i j => x i (e j)
    refine mem_image.mpr ⟨cut, (mem_words K).mpr ?_, rfl⟩
    change ((matrix K x).submatrix id e).rank ≤ m-k
    exact ((matrix K x).rank_submatrix_le id e).trans ((mem_words K).mp hx)
  have hc := WordProjection.card_pow_le F hl hln hcov
  unfold F at hc
  rw [card_image_of_injective _ columns_injective] at hc
  exact hc

variable [CharZero K]

theorem projection_power (m k : ℕ) (hl : 0 < l) (hln : l ≤ n) :
    probability K m n k ^ l ≤ probability K m l k ^ n := by
  rw [probability, probability, fraction_words, fraction_words, div_pow, div_pow,
    ← pow_mul, ← pow_mul, show m*n*l = m*l*n by ring]
  exact div_le_div_of_nonneg_right (by exact_mod_cast projection_count K m k hl hln)
    (by positivity)

theorem projection (k : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    probability K m n k ≤ Corank.signProbability K m k ^ ((n : ℝ)/m) := by
  rw [← square_probability K]
  apply (pow_le_pow_iff_left₀ (probability_nonneg K)
    (Real.rpow_nonneg (probability_nonneg K) _) hm.ne').mp
  rw [← Real.rpow_mul_natCast (probability_nonneg K),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_natCast]
  exact projection_power K m k hm hmn

end SignRectangle
