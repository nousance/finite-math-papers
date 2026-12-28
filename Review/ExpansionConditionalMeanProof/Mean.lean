module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Review.ExpansionConditionalMeanProof.Count

@[expose] public section

/-! # The conditional mean to first order -/

noncomputable section
namespace FiniteMath.WalkMean

open Finset Filter Topology
open scoped Classical
open FiniteMath.Boundary.Verification

variable {m n k : ℕ} {p : ℝ}

/-- A selection on the rows and, for a square, the same selection on the columns. -/
def other (S : ∀ m, Finset (Submodule ℝ (Fin m → ℝ))) (m n : ℕ) :
    Finset (Submodule ℝ (Fin n → ℝ)) := if m = n then S n else ∅

theorem share_eq (S : ∀ m, Finset (Submodule ℝ (Fin m → ℝ))) (m n k : ℕ) :
    (((S m).card : ℝ) + (other S m n).card) /
      ((Conditioning.family m k).card + ((Conditioning.colFamily m n k).card : ℝ)) =
      (S m).card / (Equality.maximizers m k).card := by
  unfold other Conditioning.colFamily
  rw [family_eq]
  by_cases h : m = n
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, family_eq, ← two_mul, ← two_mul,
      mul_div_mul_left _ _ two_ne_zero]
  · rw [ite_eq_right h, ite_eq_right h, card_empty, Nat.cast_zero, add_zero, add_zero]

theorem other_sub {S : ∀ m, Finset (Submodule ℝ (Fin m → ℝ))}
    (h : ∀ m, S m ⊆ Conditioning.family m k) (m n : ℕ) :
    other S m n ⊆ Conditioning.colFamily m n k := by
  unfold other Conditioning.colFamily
  split
  · exact h n
  · exact Subset.refl _

theorem other_mem {S : ∀ m, Finset (Submodule ℝ (Fin m → ℝ))} {V : Submodule ℝ (Fin n → ℝ)}
    (h : V ∈ other S m n) : V ∈ S n := by
  unfold other at h
  split at h
  · exact h
  · exact absurd h (notMem_empty V)

theorem mean_shares (hp : 0 < p) (hle : p ≤ 1/32) (hk : 2 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (point : Bool) {r : ℝ}
    (hsel : ∀ (F : Finset (Submodule ℝ (Fin m → ℝ))) (G : Finset (Submodule ℝ (Fin n → ℝ))),
      F ⊆ Conditioning.family m k → G ⊆ Conditioning.colFamily m n k →
      |Conditioning.conditional point k (Conditioning.selected k F G) -
        ((F.card : ℝ) + G.card) / ((Conditioning.family m k).card +
          ((Conditioning.colFamily m n k).card : ℝ))| ≤ r) :
    let A : ℝ := (Equality.maximizers m k).card
    let t := WalkNext.tripleScore p
    (1 - t) * ((tripleSpaces m k).card / A - r) ≤ mean point p k m n ∧
      mean point p k m n ≤ (1 - t) * ((tripleSpaces m k).card / A + r) +
        (1 - (pairSpaces m k).card / A - (tripleSpaces m k).card / A + 2*r) := by
  intro A t
  have sub1 : ∀ m, pairSpaces m k ⊆ Conditioning.family m k := fun m => by
    rw [family_eq]; exact filter_subset _ _
  have sub2 : ∀ m, tripleSpaces m k ⊆ Conditioning.family m k := fun m => by
    rw [family_eq]; exact filter_subset _ _
  have dis : ∀ m, Disjoint (pairSpaces m k) (tripleSpaces m k) := fun m =>
    disjoint_filter.mpr fun V _ h1 h2 => by omega
  have dis' : Disjoint (other (pairSpaces · k) m n) (other (tripleSpaces · k) m n) := by
    unfold other
    split
    · exact dis n
    · exact disjoint_empty_left _
  have hs1 {m} (V) (h : V ∈ pairSpaces m k) : score p V = 1 :=
    score_pairs hp hle V (mem_filter.mp h).1 (mem_filter.mp h).2
  have hs2 {m} (V) (h : V ∈ tripleSpaces m k) : score p V = t :=
    score_triple hp hle V (mem_filter.mp h).1 hk (mem_filter.mp h).2
  obtain ⟨ho1, ho2⟩ := WalkNext.score_order hp hle
  have hb := mean_between hp hle point hkm hmn (sub1 m) (other_sub sub1 m n) (sub2 m)
    (other_sub sub2 m n) (dis m) dis' ho2.le hs1 (fun V h => hs1 V (other_mem h)) hs2
    (fun V h => hs2 V (other_mem h))
  have e1 := hsel _ _ (sub1 m) (other_sub sub1 m n)
  have e2 := hsel _ _ (sub2 m) (other_sub sub2 m n)
  rw [share_eq (pairSpaces · k)] at e1
  rw [share_eq (tripleSpaces · k)] at e2
  rw [abs_le] at e1 e2
  have ht : 0 ≤ 1 - t := by linarith
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ht) hb.1
    linarith [e2.1]
  · refine hb.2.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ ht) ?_)
    · linarith [e2.2]
    · linarith [e1.1, e2.1]

theorem mean_bounds (hp : 0 < p) (hle : p ≤ 1/32) (point : Bool) (hkm : k < m) (hmn : m ≤ n) :
    0 ≤ mean point p k m n ∧ mean point p k m n ≤ 1 := by
  have hD := over_pos point k m n hkm hmn
  rw [mean, div_le_one hD]
  refine ⟨div_nonneg (sum_nonneg fun x _ => ?_) hD.le, over_mono fun X => ?_⟩
  · split
    · linarith [(value_bounds hp hle (Conditioning.matrix x)).2]
    · exact le_rfl
  · linarith [(value_bounds hp hle X).1]

theorem conditional_mean (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ m n : ℕ, k < m → m ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1/32 → ∀ point : Bool,
      |mean point p k m n - (1 - WalkNext.tripleScore p) * (rho k / m)| ≤ C / (m:ℝ)^2 := by
  obtain ⟨r, hr0, hr1, hev⟩ := Conditioning.selected_distribution k (by omega)
  obtain ⟨C, hC0, hC⟩ := shares hk
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1
  have hsmall : ∀ᶠ m : ℕ in atTop, (m:ℝ)^2 * r^m < 1 := hlim.eventually_lt_const one_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hev.and hsmall).and (eventually_ge_atTop (4*k)))
  have hρ := rho_pos hk
  refine ⟨2 * C + 3 + (1 + rho k) * (M:ℝ)^2, fun m n hkm hmn p hp hle point => ?_⟩
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
  obtain ⟨ho1, ho2⟩ := WalkNext.score_order hp hle
  have hc := (WalkNext.pinScore_bounds hp hle).1
  set t := WalkNext.tripleScore p with ht
  have ht0 : 0 ≤ 1 - t := by linarith
  have ht1 : 1 - t ≤ 1 := by linarith
  rcases le_or_gt M m with hMm | hMm
  · have hn := (hM n (hMm.trans hmn)).1.1 m hkm hmn point
    have hmm := (hM m hMm).1.2
    have h4 := (hM m hMm).2
    obtain ⟨hA, s1, s2, s3⟩ := hC m h4
    have hrn : r^n ≤ r^m := pow_le_pow_of_le_one hr0.le hr1.le hmn
    have hrm : r^m ≤ 1 / (m:ℝ)^2 := by
      rw [le_div_iff₀ hm2]; linarith
    have hrn0 : 0 ≤ r^n := by positivity
    obtain ⟨b1, b2⟩ := mean_shares hp hle hk hkm hmn point (r := r^n)
      fun F G hF hG => (hn F G hF hG).1
    rw [← ht] at b1 b2
    have hfinal : 2 * (C / (m:ℝ)^2) + 3 * (1 / (m:ℝ)^2) ≤
        (2 * C + 3 + (1 + rho k) * (M:ℝ)^2) / (m:ℝ)^2 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hm2.le
      have : 0 ≤ (1 + rho k) * (M:ℝ)^2 := by positivity
      linarith
    refine le_trans ?_ hfinal
    have hr' : r^n ≤ 1 / (m:ℝ)^2 := hrn.trans hrm
    set s := ((tripleSpaces m k).card : ℝ) / (Equality.maximizers m k).card
    have hC2 : 0 ≤ C / (m:ℝ)^2 := by positivity
    have q1 : (1 - t) * r^n ≤ r^n := mul_le_of_le_one_left hrn0 ht1
    have q2 : |(1 - t) * (s - rho k / m)| ≤ C / (m:ℝ)^2 := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans s3
    rw [abs_le] at q2 ⊢
    constructor
    · nlinarith [q2.1]
    · nlinarith [q2.2]
  · have hb := mean_bounds hp hle point hkm hmn
    have hR : rho k / m ≤ rho k := div_le_self hρ.le hm1
    have hR0 : 0 ≤ rho k / m := by positivity
    have q0 : 0 ≤ (1 - t) * (rho k / m) := mul_nonneg ht0 hR0
    have q1 : (1 - t) * (rho k / m) ≤ rho k := (mul_le_of_le_one_left hR0 ht1).trans hR
    have h1 : |mean point p k m n - (1 - t) * (rho k / m)| ≤ 1 + rho k := by
      rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
    refine h1.trans ?_
    rw [le_div_iff₀ hm2]
    have h2 : (m:ℝ)^2 ≤ (M:ℝ)^2 := pow_le_pow_left₀ hmpos.le (by exact_mod_cast hMm.le) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + rho k)
    linarith

/-! ### Scores of matrices -/

def matrixScore {N : Type} (p : ℝ) (A : Matrix N (Fin m) ℝ) : ℝ :=
  (2 * Equality.pairMass p)^A.rank *
      ((((univ : Finset (Fin m → Bool)).filter fun y =>
        A.mulVec (Equality.signs y) = 0).card : ℝ) / 2^m) /
    ∑ y : Fin m → Fin 3, if A.mulVec (fun i => ![(0:ℝ),1,-1] (y i)) = 0
      then ∏ i, ![1-2*p,p,p] (y i) else 0

theorem kernel_score {N : Type} [Fintype N] (p : ℝ) (A : Matrix N (Fin m) ℝ) :
    matrixScore p A = score p (LinearMap.ker A.mulVecLin) := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [matrixScore, score, show m - Module.finrank ℝ (LinearMap.ker A.mulVecLin) = A.rank by omega]
  simp only [Equality.fair, Equality.mass, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  congr!

end FiniteMath.WalkMean
