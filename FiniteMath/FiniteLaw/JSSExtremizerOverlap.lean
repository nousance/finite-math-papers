module

public import FiniteMath.FiniteLaw.JSSExtremizerAlphabet
public import FiniteMath.FiniteLaw.JSSSparseRows
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Strictly smaller bases for distinct relation spaces

Two distinct subspaces of the same codimension have intersection of at
least one larger codimension. The product-law bound at that larger
codimension gives an actual exponential improvement for their simultaneous
column events.
-/

noncomputable section
namespace JSS.Extremizer
open Finset Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime]

/-- The sharp weak graph bound, including the exceptional graphs. -/
theorem graph_mass_le (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    {F P : Type} [Fintype F] [Fintype P] [DecidableEq F] [DecidableEq P]
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q) (hd : 0 < Fintype.card P) :
    graphMass μ L ≤ max (μ 0 ^ Fintype.card P) (collision μ (Fintype.card P)) := by
  by_cases hz : IsZeroGraph L
  · rw [graph_zero_mass μ hs L hz]
    exact le_max_left _ _
  by_cases hb : IsBlockGraph μ L
  · rw [graph_block_mass μ hs L hb]
    exact le_max_right _ _
  obtain ⟨η, hη, hgap⟩ := graph_uniform_gap μ hμ hs hn _ hd
  exact (hgap F P rfl L hz hb).trans (sub_le_self _ hη.le)

/-- The sharp weak subspace bound at any requested positive codimension. -/
theorem subspace_mass_le (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    {J : Type} [Fintype J] [DecidableEq J]
    (S : Submodule (ZMod q) (J → ZMod q)) {d : ℕ} (hd : 0 < d)
    (hcod : d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S)) :
    (∑ x : J → ZMod q, if x ∈ S then JSS.maskMass μ x else 0) ≤
      max (μ 0 ^ d) (collision μ d) := by
  obtain ⟨p, hc, V, hV⟩ := JSS.sparse_pivots S hcod
  let L : {j // p j} → ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ZMod q :=
    fun i => (LinearMap.proj i).comp V
  have hm := pivot_mass_le_graph μ hμ p V (fun x => x ∈ S) hV
  have hg := graph_mass_le μ hμ hs hn L (by omega)
  rw [hc] at hg
  exact hm.trans hg

/-- Distinct subspaces of codimension k intersect in codimension at least k+1. -/
theorem inf_codim_succ {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (S T : Submodule K V) {k : ℕ}
    (hS : Module.finrank K (V ⧸ S) = k)
    (hT : Module.finrank K (V ⧸ T) = k) (hne : S ≠ T) :
    k + 1 ≤ Module.finrank K (V ⧸ (S ⊓ T)) := by
  have hs := S.finrank_quotient_add_finrank
  have ht := T.finrank_quotient_add_finrank
  have hi := (S ⊓ T).finrank_quotient_add_finrank
  have heq : Module.finrank K S = Module.finrank K T := by omega
  have hlt : S ⊓ T < S := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    have hle : S ≤ T := by rw [← he]; exact inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle heq)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- One extra constraint strictly decreases the optimal probability base. -/
theorem optimal_base_succ_lt (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    {k : ℕ} (hk : 0 < k) :
    max (μ 0 ^ (k + 1)) (collision μ (k + 1)) <
      max (μ 0 ^ k) (collision μ k) := by
  obtain ⟨ρ, hρ, hρ1, hmax⟩ := exists_atom_ceiling μ hμ hs hn
  have hlt (x : ZMod q) : μ x < 1 := (hmax x).trans_lt hρ1
  have hc : 0 < collision μ k := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hn
    exact lt_of_lt_of_le (pow_pos hx _) (single_le_sum (fun z _ => pow_nonneg (hμ z) _) (mem_univ x))
  have hcs : collision μ (k + 1) < collision μ k := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hn
    unfold collision
    apply sum_lt_sum
    · intro z _
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (hμ z) _) (hlt z).le
    · refine ⟨x, mem_univ x, ?_⟩
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hx _) (hlt x)
  apply max_lt
  · by_cases hz : μ 0 = 0
    · simp only [hz, zero_pow (by omega : k + 1 ≠ 0)]
      exact hc.trans_le (le_max_right _ _)
    · have hzpos := lt_of_le_of_ne (hμ 0) (Ne.symm hz)
      calc
        μ 0 ^ (k + 1) < μ 0 ^ k := by
          rw [pow_succ]
          exact mul_lt_of_lt_one_right (pow_pos hzpos _) (hlt 0)
        _ ≤ _ := le_max_left _ _
  · exact hcs.trans_le (le_max_right _ _)

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ZMod q}

theorem alphabet_subspace_mass_le (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hn : ∃ i j, w i ≠ w j)
    {J : Type} [Fintype J] [DecidableEq J]
    (S : Submodule (ZMod q) (J → ZMod q)) {d : ℕ} (hd : 0 < d)
    (hcod : d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S)) :
    (∑ x : J → ι, if a ∘ x ∈ S then JSS.maskMass w x else 0) ≤
      max ((∑ i, if a i = 0 then w i else 0) ^ d) (∑ i, w i ^ (d + 1)) := by
  rw [symbolMass_subspace_mass]
  have h := subspace_mass_le (JSS.symbolMass w a)
    (JSS.symbolMass_nonneg fun i => (hw i).le) (symbolMass_sum hs)
    (symbolMass_nonuniform ha hw hn) S hd hcod
  simpa only [symbolMass_collision ha, symbolMass_zero] using h

/-- The probability of all columns satisfying two distinct codimension-k
spaces has the strictly smaller base at k+1. -/
theorem distinct_subspace_columns_le (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hn : ∃ i j, w i ≠ w j)
    {J : Type} [Fintype J] [DecidableEq J] {n k : ℕ}
    (S T : Submodule (ZMod q) (J → ZMod q))
    (hS : Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) = k)
    (hT : Module.finrank (ZMod q) ((J → ZMod q) ⧸ T) = k) (hne : S ≠ T) :
    JSS.Sparse.mass w (fun X : Matrix J (Fin n) ι =>
      (∀ j, (X.map a).col j ∈ S) ∧ (∀ j, (X.map a).col j ∈ T)) ≤
      (max ((∑ i, if a i = 0 then w i else 0) ^ (k + 1))
        (∑ i, w i ^ (k + 2))) ^ n := by
  have he : (fun X : Matrix J (Fin n) ι =>
      (∀ j, (X.map a).col j ∈ S) ∧ (∀ j, (X.map a).col j ∈ T)) =
      (fun X => ∀ j, (fun i => a (X.col j i)) ∈ S ⊓ T) := by
    funext X
    apply propext
    simp only [Submodule.mem_inf]
    exact forall_and.symm
  rw [he]
  have hcols := JSS.Sparse.mass_columns (w := w) (n := n)
    (fun x : J → ι => a ∘ x ∈ S ⊓ T)
  simp only [Function.comp_def] at hcols
  rw [hcols]
  have hbound := alphabet_subspace_mass_le hw hs ha hn (S ⊓ T)
    (Nat.succ_pos k) (inf_codim_succ S T hS hT hne)
  apply pow_le_pow_left₀
  · exact sum_nonneg fun x _ => ite_nonneg (JSS.maskMass_nonneg (fun i => (hw i).le) x) le_rfl
  · simpa only [Function.comp_def, JSS.maskMass, Nat.succ_eq_add_one, Nat.add_assoc] using hbound

end JSS.Extremizer
