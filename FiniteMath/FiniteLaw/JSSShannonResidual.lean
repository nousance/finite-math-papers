module

public import FiniteMath.FiniteLaw.JSSShannon
public import FiniteMath.FiniteLaw.JSSSparseReduction

@[expose] public section

/-!
# Sparse-to-dense reduction outside prescribed exceptional subspaces

The only new probabilistic input is a one-column mass bound for subspaces
outside a specified exceptional family. A separate deterministic hypothesis
says that columns lying in an exceptional space force the full-matrix event
being excluded. No estimate for the final matrix complement is assumed.
-/

noncomputable section
namespace JSS.Shannon.Residual
open Finset Matrix JSS.Sparse
open scoped Classical

variable {q k n W r d C : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℤ_[q]} {b : ι → ZMod q}
    {β τ : ℝ}

/-- A geometric exceptional family, defined on every finite coordinate set. -/
abbrev ExceptionalFamily (q : ℕ) [Fact q.Prime] :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Submodule (ZMod q) (I → ZMod q) → Prop

/-- A strict terminal gap is a single-column assertion, only in bounded dimension. -/
def SpaceGap (w : ι → ℝ) (b : ι → ZMod q) (k C : ℕ) (τ : ℝ)
    (Good : ExceptionalFamily q) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ C →
    ∀ S : Submodule (ZMod q) (I → ZMod q),
      Module.finrank (ZMod q) S + k ≤ Fintype.card I → ¬Good I S →
        (∑ x : I → ι, if (fun i => b (x i)) ∈ S then ∏ i, w (x i) else 0) ≤ τ

/-- Exceptional row-supported spaces force the specified full-matrix event. -/
def ForcesEvent (b : ι → ZMod q) (Good : ExceptionalFamily q)
    (D : Square n ι → Prop) : Prop :=
  ∀ (R : Finset (Fin n)) (S : Submodule (ZMod q) (R → ZMod q)) (X : Square n ι),
    Good R S → (∀ j, (fun i : R => b (X i.val j)) ∈ S) → D X

def badColumns {I : Type} [Fintype I] [DecidableEq I]
    (b : ι → ZMod q) (Good : ExceptionalFamily q) (k : ℕ)
    (X : Matrix I (Fin n) ι) : Prop :=
  ∃ S : Submodule (ZMod q) (I → ZMod q),
    Module.finrank (ZMod q) S + k ≤ Fintype.card I ∧ ¬Good I S ∧
      ∀ j, (fun i => b (X i j)) ∈ S

theorem mass_badColumns {I : Type} [Fintype I] [DecidableEq I]
    {Good : ExceptionalFamily q} (hpos : ∀ i, 0 < w i) (hτ : 0 ≤ τ)
    (hgap : SpaceGap w b k C τ Good) (hc : Fintype.card I ≤ C) :
    mass w (badColumns (n := n) b Good k : Matrix I (Fin n) ι → Prop) ≤
      (2 : ℝ) ^ (q ^ C) * τ ^ n := by
  let B (S : Submodule (ZMod q) (I → ZMod q)) (X : Matrix I (Fin n) ι) : Prop :=
    Module.finrank (ZMod q) S + k ≤ Fintype.card I ∧ ¬Good I S ∧
      ∀ j, (fun i => b (X i j)) ∈ S
  refine (mass_union_le hpos _ B (fun _ hx => hx) (b := τ ^ n) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hτ n))
  · intro S
    by_cases hs : Module.finrank (ZMod q) S + k ≤ Fintype.card I ∧ ¬Good I S
    · let E (x : I → ι) : Prop := (fun i => b (x i)) ∈ S
      refine (mass_mono hpos (F := fun X => ∀ j, E (X.col j)) (fun X hx => hx.2.2)).trans ?_
      rw [mass_columns]
      exact pow_le_pow_left₀ (sum_nonneg fun x _ =>
        ite_nonneg (prod_nonneg fun _ _ => (hpos _).le) le_rfl)
        (hgap I hc S hs.1 hs.2) n
    · have hfalse : ∀ X, ¬B S X := fun X hx => hs ⟨hx.1, hx.2.1⟩
      simpa [mass, hfalse] using pow_nonneg hτ n
  · exact_mod_cast count_subspaces I q hc

theorem mass_sparseRows_off {Good : ExceptionalFamily q} {D : Square n ι → Prop}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hτ : 0 ≤ τ)
    (hgap : SpaceGap w (fun i => PadicInt.toZMod (a i)) k C τ Good)
    (hforce : ForcesEvent (fun i => PadicInt.toZMod (a i)) Good D)
    (R : Finset (Fin n)) (hc : R.card ≤ C) :
    mass w (fun X : Square n ι => SparseRows k (X.map a) R ∧ ¬D X) ≤
      (2 : ℝ) ^ (q ^ C) * τ ^ n := by
  let e : R ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let f := Function.Embedding.refl (Fin n)
  let b : ι → ZMod q := fun i => PadicInt.toZMod (a i)
  let B : Matrix R (Fin n) ι → Prop := badColumns b Good k
  refine (mass_mono hpos (F := fun X => B (X.submatrix e f)) ?_).trans ?_
  · intro X hX
    let Z : Matrix R (Fin n) (ZMod q) := (X.submatrix e f).map b
    let S := Submodule.span (ZMod q) (Set.range Z.col)
    have hcols (j : Fin n) : (fun i : R => b (X i.val j)) ∈ S :=
      Submodule.subset_span ⟨j, rfl⟩
    refine ⟨S, ?_, ?_, hcols⟩
    · change Module.finrank (ZMod q) (Submodule.span (ZMod q) (Set.range Z.col)) + k ≤ _
      rw [Matrix.finrank_span_range_col]
      have hZ : Z = ((X.map a).map PadicInt.toZMod).submatrix (fun i : R => i.val) id := by
        ext i j
        rfl
      rw [hZ]
      simpa only [SparseRows, Fintype.card_coe] using hX.1
    · intro hgood
      exact hX.2 (hforce R S X hgood hcols)
  · rw [mass_submatrix e f hpos hsum B]
    exact mass_badColumns hpos hτ hgap (by simpa only [Fintype.card_coe] using hc)

theorem mass_either_side_off {Good : ExceptionalFamily q} {D : Square n ι → Prop}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hτ : 0 ≤ τ)
    (hgap : SpaceGap w (fun i => PadicInt.toZMod (a i)) k C τ Good)
    (hforce : ForcesEvent (fun i => PadicInt.toZMod (a i)) Good D)
    (hDt : ∀ X, D Xᵀ ↔ D X)
    (R S : Finset (Fin n)) (hR : R.card ≤ C) (hS : S.card ≤ C) :
    mass w (fun X : Square n ι => eitherSide k R S (X.map a) ∧ ¬D X) ≤
      2 * (2 : ℝ) ^ (q ^ C) * τ ^ n := by
  refine (mass_mono hpos (F := fun X =>
    (SparseRows k (X.map a) R ∧ ¬D X) ∨ (SparseRows k (X.map a)ᵀ S ∧ ¬D X))
    (fun X hx => hx.1.elim (fun h => Or.inl ⟨h, hx.2⟩) (fun h => Or.inr ⟨h, hx.2⟩))).trans ?_
  refine (mass_or_le hpos _ _).trans ?_
  have ht := mass_transpose (w := w)
    (fun X : Square n ι => SparseRows k (X.map a) S ∧ ¬D X)
  have hcol : mass w (fun X : Square n ι => SparseRows k (X.map a)ᵀ S ∧ ¬D X) ≤
      (2 : ℝ) ^ (q ^ C) * τ ^ n := by
    have ht' : mass w (fun X : Square n ι => SparseRows k (X.map a)ᵀ S ∧ ¬D X) =
        mass w (fun X : Square n ι => SparseRows k (X.map a) S ∧ ¬D X) := by
      simpa only [Matrix.transpose_map, hDt] using ht
    rw [ht']
    exact mass_sparseRows_off hpos hsum hτ hgap hforce S hS
  rw [mul_assoc, two_mul]
  exact add_le_add (mass_sparseRows_off hpos hsum hτ hgap hforce R hR) hcol

/-- The unmodified exposure argument for a nonterminal sparse deficiency. -/
theorem event_mass_residual {F : ℕ → ℕ → ℝ}
    (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hF : ∀ r, 0 ≤ F r n) (hdense : DenseBound w a W k n F)
    (hd : d < k) (R S : Finset (Fin n))
    (hR : R.card ≤ pivotBound W k) (hS : S.card ≤ pivotBound W k)
    (i j : Fin r → Fin n) :
    mass w (fun X : Square n ι => event W k d R S i j (X.map a)) ≤
      2 * (2 : ℝ) ^ (q ^ pivotBound W k) * ((β^d)^n * F (k-d) n) := by
  let E (X : Square n ι) := eitherSide d R S (X.map a)
  let B (X : Square n ι) (Y : Remaining R S ι) :=
    DenseResidual W (k-d) (Y.map a + shift R S i j (X.map a))
  have hE : mass w E ≤ (2 * (2 : ℝ) ^ (q ^ pivotBound W k)) * (β^d)^n :=
    mass_either_side (a := a) hpos hsum hβ hp hd.le R S hR hS
  have hsame (X : Square n ι) (Y : Remaining R S ι) (x y : Fin n) (h : x ∈ R ∨ y ∈ S) :
      ((replace (keep R) (keep S) X Y).map a) x y = (X.map a) x y :=
    congrArg a (exposed_unchanged R S X Y x y h)
  have h1 : ∀ X Y, E (replace (keep R) (keep S) X Y) ↔ E X :=
    fun X Y => eitherSide_congr d R S (hsame X Y)
  have h2 : ∀ X Y Z, B (replace (keep R) (keep S) X Y) Z ↔ B X Z := by
    intro X Y Z
    unfold B
    rw [shift_congr R S i j (hsame X Y)]
  have h3 : ∀ X, mass w (B X) ≤ F (k - d) n := by
    intro X
    exact hdense _ (by omega) (Nat.sub_le _ _) (n-R.card) (n-S.card)
      (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) (by omega) (shift R S i j (X.map a))
  refine (mass_mono hpos
    (F := fun X => E X ∧ B X (X.submatrix (keep R) (keep S)))
    (fun X hx => ⟨hx.1, hx.2 hd⟩)).trans ?_
  refine (mass_rect_le (keep R) (keep S) hpos hsum E B h1 h2 h3).trans ?_
  exact (mul_le_mul_of_nonneg_right hE (hF _)).trans_eq (mul_assoc _ _ _)

/-- Cost after replacing only the terminal sparse contribution by its strict gap. -/
def cost (τ β : ℝ) (k n : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  τ ^ n + ∑ d ∈ range k, (β ^ d) ^ n * F (k - d) n

theorem event_mass_off {Good : ExceptionalFamily q} {D : Square n ι → Prop}
    {F : ℕ → ℕ → ℝ}
    (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hgap : SpaceGap w (fun i => PadicInt.toZMod (a i)) k (pivotBound W k) τ Good)
    (hforce : ForcesEvent (fun i => PadicInt.toZMod (a i)) Good D)
    (hDt : ∀ X, D Xᵀ ↔ D X)
    (hF : ∀ r, 0 ≤ F r n) (hdense : DenseBound w a W k n F)
    (hd : d ≤ k) (R S : Finset (Fin n))
    (hR : R.card ≤ pivotBound W k) (hS : S.card ≤ pivotBound W k)
    (i j : Fin r → Fin n) :
    mass w (fun X : Square n ι => event W k d R S i j (X.map a) ∧ ¬D X) ≤
      2 * (2 : ℝ) ^ (q ^ pivotBound W k) * cost τ β k n F := by
  have hnonneg (d : ℕ) : 0 ≤ (β ^ d) ^ n * F (k-d) n :=
    mul_nonneg (pow_nonneg (pow_nonneg hβ d) n) (hF _)
  rcases hd.eq_or_lt with he | he
  · subst d
    refine (mass_mono hpos (fun X hx => ⟨hx.1.1, hx.2⟩)).trans
      ((mass_either_side_off hpos hsum hτ hgap hforce hDt R S hR hS).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (sum_nonneg fun d _ => hnonneg d)) (by positivity)
  · refine (mass_mono hpos (fun X hx => hx.1)).trans
      ((event_mass_residual hpos hsum hβ hp hF hdense he R S hR hS i j).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (single_le_sum (fun d _ => hnonneg d) (mem_range.mpr he)).trans
      (le_add_of_nonneg_left (pow_nonneg hτ n))

/-- Finite sparse-to-dense reduction for the complement of an explicit event.
The only new input concerns one-column subspace masses and their deterministic
exceptional patterns. -/
theorem reduction_off {Good : ExceptionalFamily q} {D : Square n ι → Prop}
    {F : ℕ → ℕ → ℝ}
    (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hgap : SpaceGap w (fun i => PadicInt.toZMod (a i)) k (pivotBound W k) τ Good)
    (hforce : ForcesEvent (fun i => PadicInt.toZMod (a i)) Good D)
    (hDt : ∀ X, D Xᵀ ↔ D X)
    (hF : ∀ r, 0 ≤ F r n) (hdense : DenseBound w a W k n F) :
    mass w (fun X : Square n ι =>
      ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n ∧ ¬D X) ≤
      (sparseFactor q W k : ℝ) * ((n : ℝ) + 1) ^ (4 * pivotBound W k) * cost τ β k n F := by
  have hcard : (Fintype.card (Label n (pivotBound W k) k) : ℝ) ≤
      ((k : ℝ)+1) * ((pivotBound W k : ℝ)+1) * ((n : ℝ)+1)^(4*pivotBound W k) := by
    exact_mod_cast card_label n (pivotBound W k) k
  have hcost : 0 ≤ cost τ β k n F := add_nonneg (pow_nonneg hτ n)
    (sum_nonneg fun d _ => mul_nonneg (pow_nonneg (pow_nonneg hβ d) n) (hF _))
  refine (mass_union_le hpos _ (fun l X => labelled W k l (X.map a) ∧ ¬D X)
    ?_ (b := 2 * (2 : ℝ) ^ (q ^ pivotBound W k) * cost τ β k n F) ?_).trans ?_
  · intro X hx
    obtain ⟨l, hl⟩ := labelled_cover (sparse_matrix_pivots W k (X.map a) hx.1)
    exact ⟨l, hl, hx.2⟩
  · intro l
    exact event_mass_off hpos hsum hβ hτ hp hgap hforce hDt hF hdense
      (Nat.le_of_lt_succ l.2.2.2.isLt)
      l.1.val l.2.1.val l.1.property l.2.1.property l.2.2.1.2.1 l.2.2.1.2.2
  · refine (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by positivity) hcost)).trans ?_
    unfold sparseFactor
    push_cast
    exact le_of_eq (by ring)

end JSS.Shannon.Residual
