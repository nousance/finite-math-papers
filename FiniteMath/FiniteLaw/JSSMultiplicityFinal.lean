module

public import FiniteMath.FiniteLaw.JSSMultiplicityFiniteRate
public import FiniteMath.FiniteLaw.JSSMultiplicityPairs
public import FiniteMath.FiniteLaw.JSSShannonComplement
public import FiniteMath.FiniteLaw.JSSShannonCountingCoverage
public import FiniteMath.FiniteLaw.JSSShannonCountingMass
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Multiplicative fixed-corank asymptotics for a nonuniform finite law

This assembles the actual canonical event counts and masses, the proved
strict pair-intersection bounds, and the unconditional off-dominant bound.
The error has a strictly smaller exponential base than the leading terms.
The existing next-tail estimate transfers the same expansion to exact rank.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Filter Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] [Nontrivial ι]
variable {F : Type*} [Field F] [Algebra ℚ F]

/-- Cardinality of the multiplicative symmetry group of the finite law. -/
def symmetryCount (w : ι → ℝ) (a : ι → F) : ℕ :=
  Set.ncard {t | Multipliers.IsLawMultiplier w a t}

omit [Nontrivial ι] [Algebra ℚ F] in
theorem lawScalars_card (w : ι → ℝ) (a : ι → F) (hnz : ∃ i, a i ≠ 0) :
    (Shannon.Counting.lawScalars w a hnz).card = symmetryCount w a := by
  have he : (Shannon.Counting.lawScalars w a hnz : Set F) =
      {t | Multipliers.IsLawMultiplier w a t} := by
    ext t
    simp
  rw [symmetryCount, ← he, Set.ncard_coe_finset]

/-- The full tail has the two leading multiplicities, with an error bounded
by B^n for a fixed B strictly below M_k. All probability inputs are proved. -/
theorem tail_multiplicative (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ n : ℕ in atTop,
      |Exact.tail a w k n - mainTerm n k (symmetryCount w a)
        (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))| ≤ B^n := by
  have hnz : ∃ i, a i ≠ 0 := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    by_contra! hall
    exact hij (ha ((hall i).trans (hall j).symm))
  let G := Shannon.Counting.lawScalars w a hnz
  have hG : ∀ t ∈ G, Multipliers.IsLawMultiplier w a t :=
    fun t ht => (Shannon.Counting.mem_lawScalars hnz t).mp ht
  obtain ⟨C, θ, hC, hθ, hθM, hpairs⟩ :=
    label_pair_original_uniform_base (G := G) hpos hsum ha hnu hG hk
  obtain ⟨T, hT, hTM, hoff⟩ := Shannon.off_dominant_exponential a ha w hpos hsum hnu k hk
  let E (n : ℕ) (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) := labelEvent l (X.map a)
  let tail (n : ℕ) (X : Matrix (Fin n) (Fin n) ι) := (X.map a).rank + k ≤ n
  have hw (n : ℕ) (X : Matrix (Fin n) (Fin n) ι) : 0 ≤ JSS.Sparse.weight w X :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hpos _).le
  have hc (n : ℕ) (l : Label G n k) (X : Matrix (Fin n) (Fin n) ι) (h : E n l X) : tail n X :=
    dominant_rank ((Shannon.Counting.dominant_iff_labels hnz (X.map a)).mpr ⟨l, h⟩)
  have hr : ∀ᶠ n : ℕ in atTop,
      eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
        tail n X ∧ ¬∃ l : Label G n k, E n l X) ≤ T^n := by
    filter_upwards [hoff] with n hn
    have he (X : Matrix (Fin n) (Fin n) ι) :
        (∃ l : Label G n k, E n l X) ↔
          dominant {t | Multipliers.IsLawMultiplier w a t} k (X.map a) :=
      (Shannon.Counting.dominant_iff_labels hnz (X.map a)).symm
    simpa only [eventMass, he, tail, JSS.Sparse.weight] using hn
  obtain ⟨B, hB, hBM, hbnd⟩ := finite_tail_expansion
    (fun n (X : Matrix (Fin n) (Fin n) ι) => JSS.Sparse.weight w X) hw E tail
    hθ.le hθM hT hTM hC (k+1) (fun n => label_card_polynomial G n k) hc hpairs hr
  refine ⟨B, hB, hBM, ?_⟩
  filter_upwards [hbnd] with n hn
  have hf : (∑ l : Label G n k, eventMass (JSS.Sparse.weight w) (E n l)) =
      mainTerm n k (symmetryCount w a)
        (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1)) := by
    change (∑ l : Label G n k, JSS.Sparse.mass w
      (fun X : Matrix (Fin n) (Fin n) ι => labelEvent l (X.map a))) = _
    rw [Shannon.Counting.label_first_moment hpos hsum ha hG]
    exact congrArg (fun h => mainTerm n k h
      (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))) (lawScalars_card w a hnz)
  rw [hf] at hn
  have hm : eventMass (fun X : Matrix (Fin n) (Fin n) ι => JSS.Sparse.weight w X)
      (tail n) = Exact.tail a w k n := by
    unfold eventMass Exact.tail tail JSS.Sparse.weight
    apply sum_congr rfl
    intro X _
    by_cases h : (X.map a).rank + k ≤ n <;> simp [h]
  rw [hm] at hn
  exact hn

/-- The tail and exact-corank probabilities have the same two-term
expansion, with one common exponentially smaller error base. -/
theorem multiplicative_asymptotics (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ n : ℕ in atTop,
      |Exact.tail a w k n - mainTerm n k (symmetryCount w a)
        (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))| ≤ B^n ∧
      |Exact.mass a w k n - mainTerm n k (symmetryCount w a)
        (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))| ≤ B^n := by
  let L (n : ℕ) := mainTerm n k (symmetryCount w a)
    (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))
  obtain ⟨B, hB, hBM, htail⟩ := tail_multiplicative a ha w hpos hsum hnu k hk
  have htail' : ∀ᶠ n : ℕ in atTop, |Exact.tail a w k n - L n| ≤ 1 * B^n := by
    simpa only [one_mul] using htail
  obtain ⟨C, hC, hCM, hexact⟩ := exact_expansion_of_tail a ha w hpos hsum k L
    hB.le hBM zero_le_one htail'
  refine ⟨max B C, hB.trans_le (le_max_left _ _), max_lt hBM hCM, ?_⟩
  filter_upwards [htail, hexact] with n ht he
  exact ⟨ht.trans (pow_le_pow_left₀ hB.le (le_max_left _ _) n),
    he.trans (pow_le_pow_left₀ hC.le (le_max_right _ _) n)⟩

/-- Convert a strict probability-base gap into the exponential relative
error form used in the paper. -/
theorem geometric_error_eq {B M : ℝ} (hB : 0 < B) (hBM : B < M) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, B^n = M^n * Real.exp (-γ * n) := by
  have hM : 0 < M := hB.trans hBM
  refine ⟨Real.log M - Real.log B, sub_pos.mpr (Real.log_lt_log hB hBM), ?_⟩
  intro n
  have hMp : Real.exp ((n : ℝ) * Real.log M) = M^n := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hM n)]
  calc
    B^n = Real.exp ((n : ℝ) * Real.log B) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hB n)]
    _ = Real.exp ((n : ℝ) * Real.log M) *
        Real.exp (-(Real.log M - Real.log B) * n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := by rw [hMp]

/-- The paper's explicit multiplicative expansion, with a common
exponential error saving for the tail and exact corank probabilities. -/
theorem multiplicative_exponential_error (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      |Exact.tail a w k n - mainTerm n k (symmetryCount w a)
        (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))| ≤
          (Exact.base a w k)^n * Real.exp (-γ*n) ∧
      |Exact.mass a w k n - mainTerm n k (symmetryCount w a)
        (∑ i, if a i = 0 then w i else 0) (∑ i, w i^(k+1))| ≤
          (Exact.base a w k)^n * Real.exp (-γ*n) := by
  obtain ⟨B, hB, hBM, h⟩ := multiplicative_asymptotics a ha w hpos hsum hnu k hk
  obtain ⟨γ, hγ, he⟩ := geometric_error_eq hB hBM
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [h] with n hn
  simpa only [← he n] using hn

end JSS.Multiplicity
