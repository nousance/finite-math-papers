module

public import FiniteMath.FiniteLaw.JSSSparseEvents
public import FiniteMath.FiniteLaw.JSSSparseMass

@[expose] public section

/-!
# Sparse probability reduction with a deterministic pivot input

For each label, the exposed event contributes the beta power for its
sparse dimension. When this dimension is below k, independent resampling
supplies the dense probability for the remaining dimensions.
-/

noncomputable section
open Finset Matrix
open scoped Classical
namespace JSS

def sparseFactor (q W k : ℕ) : ℕ :=
  2 * (k + 1) * (pivotBound W k + 1) * 2 ^ (q ^ pivotBound W k)

namespace Sparse

variable {q n k W r d : ℕ} [Fact q.Prime]
variable {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {w : ι → ℝ} {β : ℝ}
variable {F : ℕ → ℕ → ℝ}

def DenseBound (w : ι → ℝ) (a : ι → ℤ_[q]) (W k n : ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ k → ∀ m h : ℕ, m ≤ n → h ≤ n →
    n ≤ m + pivotBound W k → n ≤ h + pivotBound W k →
    ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
      mass w (fun X : Matrix (Fin m) (Fin h) ι => DenseResidual W r (X.map a + U)) ≤ F r n

def cost (β : ℝ) (k n : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  (β ^ k) ^ n + ∑ d ∈ range k, (β ^ d) ^ n * F (k - d) n

lemma cost_terminal (hβ : 0 ≤ β) (hF : ∀ r, 0 ≤ F r n) :
    (β ^ k) ^ n ≤ cost β k n F :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (pow_nonneg hβ i) n) (hF _))

lemma cost_term (hβ : 0 ≤ β) (hF : ∀ r, 0 ≤ F r n) (hd : d < k) :
    (β ^ d) ^ n * F (k - d) n ≤ cost β k n F := by
  unfold cost
  exact le_trans (single_le_sum
    (f := fun i => (β ^ i) ^ n * F (k - i) n)
    (fun i _ => mul_nonneg (pow_nonneg (pow_nonneg hβ i) n) (hF _)) (mem_range.mpr hd))
    (le_add_of_nonneg_left (pow_nonneg (pow_nonneg hβ k) n))

lemma event_mass_le (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hF : ∀ r, 0 ≤ F r n) (hdense : DenseBound w a W k n F)
    (hd : d ≤ k) (R C : Finset (Fin n))
    (hR : R.card ≤ pivotBound W k) (hC : C.card ≤ pivotBound W k) (i j : Fin r → Fin n) :
    mass w (fun X : Square n ι => event W k d R C i j (X.map a)) ≤
      2 * (2 : ℝ) ^ (q ^ pivotBound W k) * cost β k n F := by
  let E (X : Square n ι) := eitherSide d R C (X.map a)
  let B (X : Square n ι) (Y : Remaining R C ι) :=
    DenseResidual W (k-d) (Y.map a + shift R C i j (X.map a))
  let A : ℝ := 2 * (2 : ℝ) ^ (q ^ pivotBound W k)
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : mass w E ≤ A * (β^d)^n :=
    mass_either_side (a := a) hpos hsum hβ hp hd R C hR hC
  rcases hd.eq_or_lt with hdk | hdk
  · refine le_trans (mass_mono hpos (F := E) (fun _ hx => hx.1)) (hE.trans ?_)
    rw [hdk]
    exact mul_le_mul_of_nonneg_left (cost_terminal hβ hF) hA
  have hsame (X : Square n ι) (Y : Remaining R C ι) (x y : Fin n) (h : x ∈ R ∨ y ∈ C) :
      ((replace (keep R) (keep C) X Y).map a) x y = (X.map a) x y :=
    congrArg a (exposed_unchanged R C X Y x y h)
  have h1 : ∀ X Y, E (replace (keep R) (keep C) X Y) ↔ E X :=
    fun X Y => eitherSide_congr d R C (hsame X Y)
  have h2 : ∀ X Y Z, B (replace (keep R) (keep C) X Y) Z ↔ B X Z := by
    intro X Y Z
    unfold B
    rw [shift_congr R C i j (hsame X Y)]
  have h3 : ∀ X, mass w (B X) ≤ F (k - d) n := by
    intro X
    exact hdense _ (by omega) (Nat.sub_le _ _) (n-R.card) (n-C.card)
      (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) (by omega) (shift R C i j (X.map a))
  refine le_trans (mass_mono hpos
    (F := fun X => E X ∧ B X (X.submatrix (keep R) (keep C)))
    (fun X hx => ⟨hx.1,hx.2 hdk⟩)) ?_
  refine le_trans (mass_rect_le (keep R) (keep C) hpos hsum E B h1 h2 h3) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hE (hF _)) ?_
  rw [mul_assoc A]
  exact mul_le_mul_of_nonneg_left (cost_term hβ hF hdk) hA

lemma labelled_mass_le (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hF : ∀ r, 0 ≤ F r n) (hdense : DenseBound w a W k n F)
    (l : Label n (pivotBound W k) k) :
    mass w (fun X : Square n ι => labelled W k l (X.map a)) ≤
      2 * (2 : ℝ) ^ (q ^ pivotBound W k) * cost β k n F :=
  event_mass_le hpos hsum hβ hp hF hdense (Nat.le_of_lt_succ l.2.2.2.isLt)
    l.1.val l.2.1.val l.1.property l.2.1.property l.2.2.1.2.1 l.2.2.1.2.2

lemma total_mass_le (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hF : ∀ r, 0 ≤ F r n) (hdense : DenseBound w a W k n F) :
    mass w (fun X : Square n ι => SparsePivotClaim W k (X.map a)) ≤
      (sparseFactor q W k : ℝ) * ((n : ℝ) + 1) ^ (4 * pivotBound W k) * cost β k n F := by
  have hcard : (Fintype.card (Label n (pivotBound W k) k) : ℝ) ≤
      ((k : ℝ)+1) * ((pivotBound W k : ℝ)+1) * ((n : ℝ)+1)^(4*pivotBound W k) := by
    exact_mod_cast card_label n (pivotBound W k) k
  have hcost : 0 ≤ cost β k n F :=
    (pow_nonneg (pow_nonneg hβ k) n).trans (cost_terminal hβ hF)
  refine le_trans (mass_union_le hpos _ (fun l X => labelled W k l (X.map a))
    (fun X hX => labelled_cover hX) (labelled_mass_le hpos hsum hβ hp hF hdense)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (by positivity) hcost)) ?_
  unfold sparseFactor
  push_cast
  exact le_of_eq (by ring)

/-- Use the native decidability instance of the displayed finite event. -/
lemma mass_eq {m h : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin h) ι → Prop)
    [DecidablePred E] :
    mass w E = ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0 := by
  unfold mass weight
  refine sum_congr rfl fun X _ => ?_
  by_cases hx : E X <;> simp [hx]

end Sparse

open Sparse

/-- Conditional form of the reduction. The only deterministic input is
the existence of the pair of exposed sets and the remaining pivot shift. -/
theorem sparse_reduction_of_pivots {q W k n : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {w : ι → ℝ} {β : ℝ}
    (hpiv : ∀ X : Matrix (Fin n) (Fin n) ℤ_[q],
      (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n → SparsePivotClaim W k X)
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if PadicInt.toZMod (a i) = 0 then w i else 0) ≤ β)
    (F : ℕ → ℕ → ℝ) (hF : ∀ r, 0 ≤ F r n)
    (hdense : ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, m ≤ n → h ≤ n →
        n ≤ m + pivotBound W k → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then
              ∏ i, ∏ j, w (X i j) else 0) ≤ F r n) :
    (∑ X : Matrix (Fin n) (Fin n) ι,
      if ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n then
        ∏ i, ∏ j, w (X i j) else 0) ≤
    (sparseFactor q W k : ℝ) * ((n : ℝ) + 1) ^ (4 * pivotBound W k) *
    ((β ^ k) ^ n + ∑ d ∈ range k, (β ^ d) ^ n * F (k - d) n) := by
  have hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k := by
    intro I _ _ S d hcod hdk
    exact sparse_subspace_le hpos hsum ha hk hβ hm hz S hcod hdk
  have hd : DenseBound w a W k n F := by
    intro r h1 h2 m h hm' hh hm'' hh' U
    rw [mass_eq]
    exact hdense r h1 h2 m h hm' hh hm'' hh' U
  let E (X : Square n ι) :=
    ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n
  have he : mass w E ≤ mass w (fun X : Square n ι => SparsePivotClaim W k (X.map a)) :=
    mass_mono hpos fun X hX => hpiv (X.map a) hX
  have ht := he.trans (total_mass_le hpos hsum hβ hp hF hd)
  unfold E at ht
  rw [mass_eq] at ht
  exact ht

end JSS
