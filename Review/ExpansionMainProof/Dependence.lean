module

public import Review.ExpansionProof.OneShapes
public import Review.ExpansionProof.Singularity
public import Review.ExpansionProof.LinkMass
public import Review.ExpansionProof.CubeProof
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! # Linear dependence of fewer than `n` sign vectors, uniformly in their number -/

noncomputable section
namespace FiniteMath.Boundary.Known

open Filter Finset Expansion OneSide
open scoped Classical

variable {m r n : ℕ}

def rows (x : SignArray r n) (i : Fin r) : Fin n → ℝ := fun j => if x i j then 1 else -1

/-- The share of the arrays with a property. -/
def share (r n : ℕ) (P : SignArray r n → Prop) : ℝ := ((univ.filter P).card : ℝ) / 2^(r*n)

theorem rank_lt_iff (x : SignArray r n) :
    (signMatrix x).rank < r ↔ ¬ LinearIndependent ℝ (rows x) := by
  have h : (Set.range (rows x)).finrank ℝ = (signMatrix x).rank := by
    rw [← Matrix.finrank_span_range_row]
    rfl
  rw [linearIndependent_iff_card_eq_finrank_span, h, Fintype.card_fin]
  have := Matrix.rank_le_height (signMatrix x)
  omega

def decode (y : Sample r n) : SignArray r n := fun i j => decide (y j i = 1)

theorem decode_sample (x : SignArray r n) : decode (signSample x) = x := by
  funext i j
  change decide ((if x i j then (1 : Fin 3) else 2) = 1) = x i j
  cases x i j <;> decide

theorem share_eq_prob (P : SignArray r n → Prop) :
    share r n P = prob 0 (1/2) (1/2) (fun y : Sample r n => P (decode y)) := by
  rw [prob_fair_eq_card]
  simp only [decode_sample]
  rfl

theorem share_mono {P Q : SignArray r n → Prop} (h : ∀ x, P x → Q x) : share r n P ≤ share r n Q :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_univ x, h x (mem_filter.mp hx).2⟩)) (by positivity)

theorem share_or (P Q : SignArray r n → Prop) :
    share r n (fun x => P x ∨ Q x) ≤ share r n P + share r n Q := by
  unfold share
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simpa using hx

theorem share_not (P : SignArray r n → Prop) : share r n P = 1 - share r n (fun x => ¬ P x) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (SignArray r n))) P
  have hc : (univ : Finset (SignArray r n)).card = 2^(r*n) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  rw [hc] at h
  unfold share
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
  norm_cast
  convert h

/-- Some of the rows of a larger array are again uniform. -/
theorem share_restrict {f : Fin r → Fin m} (hf : Function.Injective f) (P : SignArray r n → Prop) :
    share r n P = share m n (fun x => P (x ∘ f)) := by
  rw [share_eq_prob, share_eq_prob,
    ← prob_subSample (by norm_num) hf Function.injective_id fun y => P (decode y)]
  rfl

theorem dependence_bound :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ n-1 →
      |share r n (fun x => ¬ LinearIndependent ℝ (rows x)) - 2 * (r.choose 2 : ℝ) * (1/2)^n| ≤ γ^n := by
  obtain ⟨γ, ε, hγ, hγ', hε, -, h⟩ :=
    uniform_shapes true (fun _ => square_gap) false 0 (θ := 1/2) (by norm_num)
  refine ⟨γ, hγ, hγ', ?_⟩
  filter_upwards [h] with n hn r h1 h2
  have hp := (hn 0 0 le_rfl hε.le (by simp) (Or.inr rfl) (γ^n) le_rfl r n (r-1)
    (max_eq_right (by omega)) (by omega) (by omega) (by
      rw [rangeOK, ite_eq_left rfl]
      calc (1/2:ℝ)^(r-(r-1)+(n-(r-1))-1) ≤ (1/2)^1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/2 := pow_one _)).1
  have hz : sides false (1/2) r n (r-(r-1)) (n-(r-1)) 0 0 = 2 * (r.choose 2 : ℝ) * (1/2)^n := by
    have h0 : (1/2:ℝ)^(n-(r-1)) < 1/2 := by
      calc (1/2:ℝ)^(n-(r-1)) ≤ (1/2)^2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < 1/2 := by norm_num
    have hf := Links.fair_Z r 1 n h1
    rw [pow_one, pow_one, one_mul] at hf
    rw [sides, Z_above_pivot h0, add_zero, show r-(r-1) = 1 by omega]
    simp only [pos, neg, sub_zero, add_zero, one_mul]
    rw [hf]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.add_sub_cancel, Nat.stirlingSecond_succ_self_left]
  rw [hz] at hp
  refine le_trans (le_of_eq ?_) hp
  congr 2
  simp only [pos, neg, sub_zero, add_zero, one_mul]
  rw [prob_fair_eq_card]
  unfold share
  congr 3
  ext x
  simp only [mem_filter, mem_univ, true_and, ← rank_lt_iff, realMat_signSample]
  omega

end FiniteMath.Boundary.Known
end
