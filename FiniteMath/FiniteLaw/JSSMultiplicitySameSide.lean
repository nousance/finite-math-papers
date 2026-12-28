module

public import FiniteMath.FiniteLaw.JSSMultiplicityLabels
public import FiniteMath.FiniteLaw.JSSExtremizerOverlap
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Same-orientation intersections of distinct dominant labels

The canonical labels determine distinct subspaces of codimension k.
Consequently two distinct labels impose at least k+1 independent column
constraints, giving the sharp smaller probability base at k+1.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Matrix
open scoped Classical

variable {F : Type*} [Field F] {G : Finset F} {n k : ℕ}

def zeroConstraint (Z : ZeroLabel n k) :
    (Fin n → F) →ₗ[F] (Z.val → F) :=
  LinearMap.pi fun i => LinearMap.proj i.val

def propConstraint (P : PropLabel G n k) :
    (Fin n → F) →ₗ[F] (P.1.val.erase (anchor P.1) → F) :=
  LinearMap.pi fun i => LinearMap.proj i.val -
    propMultiplier P i.val • LinearMap.proj (anchor P.1)

theorem zeroConstraint_surjective (Z : ZeroLabel n k) :
    Function.Surjective (zeroConstraint (F := F) Z) := by
  intro y
  refine ⟨fun i => if hi : i ∈ Z.val then y ⟨i, hi⟩ else 0, ?_⟩
  ext i
  simp [zeroConstraint, i.property]

theorem propConstraint_surjective (P : PropLabel G n k) :
    Function.Surjective (propConstraint P) := by
  intro y
  refine ⟨fun i => if hi : i ∈ P.1.val.erase (anchor P.1) then y ⟨i, hi⟩ else 0, ?_⟩
  ext i
  dsimp only [propConstraint, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [dite_eq_left i.property]
  simp only [notMem_erase, dite_false, mul_zero, sub_zero]

theorem ker_zeroConstraint (Z : ZeroLabel n k) :
    LinearMap.ker (zeroConstraint (F := F) Z) = zeroSpace Z := by
  ext x
  simp [LinearMap.mem_ker, zeroConstraint, funext_iff]

theorem ker_propConstraint (P : PropLabel G n k) :
    LinearMap.ker (propConstraint P) = propSpace P := by
  ext x
  rw [LinearMap.mem_ker]
  change ((fun i : P.1.val.erase (anchor P.1) =>
    x i.val - propMultiplier P i.val * x (anchor P.1)) = 0) ↔ _
  rw [funext_iff]
  change (∀ i : P.1.val.erase (anchor P.1),
    x i.val - propMultiplier P i.val * x (anchor P.1) = 0) ↔
    ∀ i ∈ P.1.val, x i = propMultiplier P i * x (anchor P.1)
  constructor
  · intro hx i hi
    by_cases he : i = anchor P.1
    · subst i; simp
    · exact sub_eq_zero.mp (hx ⟨i, mem_erase.mpr ⟨he, hi⟩⟩)
  · intro hx i
    exact sub_eq_zero.mpr (hx i.val (mem_of_mem_erase i.property))

theorem zeroSpace_codim (Z : ZeroLabel n k) :
    Module.finrank F ((Fin n → F) ⧸ zeroSpace (F := F) Z) = k := by
  rw [← ker_zeroConstraint]
  have he := ((zeroConstraint (F := F) Z).quotKerEquivOfSurjective
    (zeroConstraint_surjective Z)).finrank_eq
  exact he.trans (by rw [Module.finrank_pi, Fintype.card_coe]; exact Z.property)

theorem propSpace_codim (P : PropLabel G n k) :
    Module.finrank F ((Fin n → F) ⧸ propSpace P) = k := by
  rw [← ker_propConstraint]
  have he := ((propConstraint P).quotKerEquivOfSurjective
    (propConstraint_surjective P)).finrank_eq
  exact he.trans (by rw [Module.finrank_pi, Fintype.card_coe]; exact card_erase_anchor P.1)

theorem rowSpace_codim (L : RowLabel G n k) :
    Module.finrank F ((Fin n → F) ⧸ rowSpace L) = k := by
  cases L with
  | inl Z => exact zeroSpace_codim Z
  | inr P => exact propSpace_codim P

theorem propMultiplier_ne_zero (hG : (0 : F) ∉ G) (P : PropLabel G n k) (i : Fin n) :
    propMultiplier P i ≠ 0 := by
  unfold propMultiplier
  split
  · rename_i hi
    intro he
    exact hG (he ▸ (P.2 ⟨i, hi⟩).property)
  · exact one_ne_zero

theorem single_mem_zeroSpace (Z : ZeroLabel n k) (i : Fin n) :
    (Pi.single i 1 : Fin n → F) ∈ zeroSpace Z ↔ i ∉ Z.val := by
  constructor
  · intro hx hi
    have h := hx i hi
    simp at h
  · intro hi j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [hji]

theorem single_mem_propSpace (hG : (0 : F) ∉ G) (hk : 0 < k)
    (P : PropLabel G n k) (i : Fin n) :
    (Pi.single i 1 : Fin n → F) ∈ propSpace P ↔ i ∉ P.1.val := by
  constructor
  · intro hx hi
    by_cases he : i = anchor P.1
    · obtain ⟨j, hj, hji⟩ := exists_mem_ne (show 1 < P.1.val.card by rw [P.1.property]; omega) i
      have h := hx j hj
      have ha : anchor P.1 = i := he.symm
      have hz : propMultiplier P j = 0 := by simpa [ha, Pi.single_apply, hji, Ne.symm hji] using h.symm
      exact propMultiplier_ne_zero hG P j hz
    · have h := hx i hi
      have ha : anchor P.1 ≠ i := Ne.symm he
      simp [ha] at h
  · intro hi j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    have hai : anchor P.1 ≠ i := by rintro h; exact hi (h ▸ anchor_mem P.1)
    simp [hji, hai]

theorem single_mem_rowSpace (hG : (0 : F) ∉ G) (hk : 0 < k)
    (L : RowLabel G n k) (i : Fin n) :
    (Pi.single i 1 : Fin n → F) ∈ rowSpace L ↔ i ∉ rowSupport L := by
  cases L with
  | inl Z => exact single_mem_zeroSpace Z i
  | inr P => exact single_mem_propSpace hG hk P i

theorem rowSupport_eq_of_rowSpace_eq (hG : (0 : F) ∉ G) (hk : 0 < k)
    {L M : RowLabel G n k} (h : rowSpace L = rowSpace M) :
    rowSupport L = rowSupport M := by
  ext i
  have he := single_mem_rowSpace hG hk L i
  rw [h, single_mem_rowSpace hG hk M i] at he
  exact not_iff_not.mp he.symm

theorem propMultiplier_mem (P : PropLabel G n k) : propMultiplier P ∈ propSpace P := by
  intro i hi
  simp

theorem propLabel_eq_of_space_eq (hG : (0 : F) ∉ G) (hk : 0 < k)
    {P Q : PropLabel G n k} (h : propSpace P = propSpace Q) : P = Q := by
  have hsupport : P.1 = Q.1 := by
    apply Subtype.ext
    exact rowSupport_eq_of_rowSpace_eq hG hk (L := .inr P) (M := .inr Q) h
  rcases P with ⟨S, p⟩
  rcases Q with ⟨T, r⟩
  dsimp at hsupport
  subst T
  congr 1
  funext i
  apply Subtype.ext
  have hm := propMultiplier_mem (Sigma.mk S p)
  rw [h] at hm
  have he := hm i.val (mem_of_mem_erase i.property)
  have hanchor : propMultiplier (Sigma.mk S p) (anchor S) = 1 := propMultiplier_anchor _
  rw [hanchor, mul_one] at he
  simpa only [propMultiplier_erase] using he

theorem rowSpace_injective (hG : (0 : F) ∉ G) (hk : 0 < k) :
    Function.Injective (rowSpace (G := G) (n := n) (k := k)) := by
  intro L M h
  have hs := rowSupport_eq_of_rowSpace_eq hG hk h
  cases L with
  | inl Z =>
    cases M with
    | inl W => exact congrArg Sum.inl (Subtype.ext hs)
    | inr Q =>
      have hc := congrArg Finset.card hs
      simp only [rowSupport, Z.property, Q.1.property] at hc
      omega
  | inr P =>
    cases M with
    | inl W =>
      have hc := congrArg Finset.card hs
      simp only [rowSupport, P.1.property, W.property] at hc
      omega
    | inr Q => exact congrArg Sum.inr (propLabel_eq_of_space_eq hG hk h)

/-- Each canonical row event imposes at least k dimensions of rank loss. -/
theorem rowEvent_rank (L : RowLabel G n k) (X : Matrix (Fin n) (Fin n) F)
    (hX : rowEvent L X) : X.rank + k ≤ n := by
  have hspan : Submodule.span F (Set.range X.col) ≤ rowSpace L := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact hX j
  have hr := Submodule.finrank_mono hspan
  rw [Matrix.finrank_span_range_col] at hr
  have hd := (rowSpace L).finrank_quotient_add_finrank
  rw [rowSpace_codim, Module.finrank_pi, Fintype.card_fin] at hd
  omega

/-- Either orientation of a canonical event forces the requested rank loss. -/
theorem labelEvent_rank (L : Label G n k) (X : Matrix (Fin n) (Fin n) F)
    (hX : labelEvent L X) : X.rank + k ≤ n := by
  rcases L with ⟨e, L⟩
  cases e with
  | false => exact rowEvent_rank L X (by simpa only [labelEvent, Bool.false_eq_true, ite_false] using hX)
  | true =>
    have hr := rowEvent_rank L Xᵀ (by simpa only [labelEvent, ite_true] using hX)
    simpa only [Matrix.rank_transpose] using hr

section Probability

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι]
variable {w : ι → ℝ} {a : ι → ZMod q} {H : Finset (ZMod q)}

/-- Distinct canonical labels on the same side have the smaller base M_(k+1). -/
theorem same_side_mass_le (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hn : ∃ i j, w i ≠ w j)
    (hH : (0 : ZMod q) ∉ H) (hk : 0 < k)
    (L M : RowLabel H n k) (hne : L ≠ M) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      rowEvent L (X.map a) ∧ rowEvent M (X.map a)) ≤
      (max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
        (∑ i, w i ^ (k + 2))) ^ n := by
  exact JSS.Extremizer.distinct_subspace_columns_le hw hs ha hn (rowSpace L) (rowSpace M)
    (rowSpace_codim L) (rowSpace_codim M)
    (fun he => hne (rowSpace_injective hH hk he))

/-- The improvement is uniform over n and every pair of distinct labels. -/
theorem same_side_uniform_base (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hn : ∃ i j, w i ≠ w j)
    (hH : (0 : ZMod q) ∉ H) (hk : 0 < k) :
    ∃ θ : ℝ, 0 ≤ θ ∧
      θ < max ((∑ i, if a i = 0 then w i else 0) ^ k) (∑ i, w i ^ (k + 1)) ∧
      ∀ (n : ℕ) (L M : RowLabel H n k), L ≠ M →
        JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
          rowEvent L (X.map a) ∧ rowEvent M (X.map a)) ≤ θ ^ n := by
  refine ⟨max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
    (∑ i, w i ^ (k + 2)), ?_, ?_, ?_⟩
  · exact (sum_nonneg fun i _ => pow_nonneg (hw i).le _).trans (le_max_right _ _)
  · have h := JSS.Extremizer.optimal_base_succ_lt (JSS.symbolMass w a)
      (JSS.symbolMass_nonneg fun i => (hw i).le) (JSS.Extremizer.symbolMass_sum hs)
      (JSS.Extremizer.symbolMass_nonuniform ha hw hn) hk
    simpa only [JSS.Extremizer.symbolMass_zero, JSS.Extremizer.symbolMass_collision ha,
      Nat.add_assoc] using h
  · intro n L M hne
    exact same_side_mass_le hw hs ha hn hH hk L M hne

end Probability

end JSS.Multiplicity
