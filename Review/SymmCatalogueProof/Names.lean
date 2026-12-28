module

public import Review.SymmCatalogueProof.Chain
public import Review.SymmCatalogueProof.Interface
public import Review.SymmCountRecoveryProof.Cube

@[expose] public section

/-! # The name given by a successful sample -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix Module FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s : ℕ}

/-- The dictionary `{1-B, …, B-1}^s`. -/
def words (s B : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (1-(B:ℤ)) ((B:ℤ)-1)

theorem mem_words {B : ℕ} {h : Fin s → ℤ} : h ∈ words s B ↔ ∀ i, |h i| ≤ (B:ℤ)-1 := by
  unfold words
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem card_words (B : ℕ) (hB : 1 ≤ B) : (words s B).card = (2*B-1)^s := by
  unfold words
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

/-- The rational vector of an integer word. -/
def toQ (h : Fin s → ℤ) : Fin s → ℚ := fun i => (h i : ℚ)

/-- The common kernel of a finite set of words. -/
def kernelOf (W : Finset (Fin s → ℤ)) : Submodule ℚ (Fin s → ℚ) :=
  nameSpace (Matrix.of fun (k : Fin W.card) => (W.equivFin.symm k).1)

theorem mem_kernelOf (W : Finset (Fin s → ℤ)) (v : Fin s → ℚ) :
    v ∈ kernelOf W ↔ ∀ h ∈ W, toQ h ⬝ᵥ v = 0 := by
  unfold kernelOf
  rw [mem_nameSpace]
  constructor
  · intro h w hw
    have := h (W.equivFin ⟨w, hw⟩)
    simp only [Matrix.of_apply, Equiv.symm_apply_apply] at this
    exact this
  · intro h i; exact h _ (W.equivFin.symm i).2

theorem kernelOf_isName {W : Finset (Fin s → ℤ)} (h : ∀ w ∈ W, ∀ i, |w i| ≤ s) : IsName (kernelOf W) :=
  ⟨_, _, fun i j => h _ (W.equivFin.symm i).2 j, rfl⟩

/-- The differences as rational vectors, in the two descriptions. -/
theorem diffSpan_toRat (Y : Finset (Fin s → ℤ)) : diffSpan (toRat Y) =
    Submodule.span ℚ ((fun (v : Fin s → ℤ) (i : Fin s) => (v i : ℚ)) ''
      ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))) := by
  unfold diffSpan
  congr 1
  ext v
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨b', hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨a' - b', ⟨a', ha', b', hb', rfl⟩, by ext i; simp⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, mem_coe.2 (mem_image_of_mem _ ha), _, mem_coe.2 (mem_image_of_mem _ hb), by ext i; simp⟩

/-- The name of a sample. -/
def sampleName (B m : ℕ) (y₀ : Fin s → ℤ) (ys : Fin m → Fin s → ℤ) : Submodule ℚ (Fin s → ℚ) :=
  kernelOf ((words s B).filter fun h => ∀ i, h ⬝ᵥ (ys i - y₀) = 0)

/-- A successful sample names a space around `D_Y` of excess `u_B`. -/
theorem sampleName_good {B m : ℕ} (Y : Finset (Fin s → ℤ)) (y₀ : Fin s → ℤ) (ys : Fin m → Fin s → ℤ)
    (h : ∀ h ∈ words s B, (∀ i, h ⬝ᵥ (ys i - y₀) = 0) ↔ ∀ v ∈ diffSpan (toRat Y), toQ h ⬝ᵥ v = 0) :
    diffSpan (toRat Y) ≤ sampleName B m y₀ ys ∧
      finrank ℚ (sampleName B m y₀ ys) ≤ finrank ℚ (diffSpan (toRat Y)) + excess B (toRat Y) := by
  constructor
  · intro v hv
    refine (mem_kernelOf _ _).2 fun w hw => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    exact (h w h1).1 h2 v hv
  · have orthog : ∀ u ∈ shortSpan B (toRat Y), ∀ v ∈ sampleName B m y₀ ys, u ⬝ᵥ v = 0 := by
      intro u hu v hv
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨h1, h2⟩ := hu
        choose w hw using h1
        have e : u = toQ w := funext fun i => (hw i).1
        have hwB : w ∈ words s B := mem_words.2 fun i => (hw i).2
        rw [e]
        refine (mem_kernelOf _ _).1 hv w (mem_filter.2 ⟨hwB, (h w hwB).2 ?_⟩)
        rw [← e]; exact h2
      | zero => exact zero_dotProduct _
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul t a _ ha => rw [smul_dotProduct, ha, smul_zero]
    have dj : Disjoint (sampleName B m y₀ ys) (shortSpan B (toRat Y)) := by
      rw [Submodule.disjoint_def]
      intro v h1 h2
      exact dotProduct_self_eq_zero.1 (orthog v h2 v h1)
    have := Submodule.finrank_add_finrank_le_of_disjoint dj
    rw [Module.finrank_fin_fun] at this
    unfold excess
    omega

/-- A cube word as an integer vector. -/
def intPt (x : Cube s) : Fin s → ℤ := fun i => if x i then 1 else 0

theorem intPt_injective : Function.Injective (intPt : Cube s → Fin s → ℤ) := fun x y h => by
  funext i
  have := congrFun h i
  simp only [intPt] at this
  cases ha : x i <;> cases hb : y i <;> simp_all

theorem intPt_cube (x : Cube s) (i : Fin s) : intPt x i = 0 ∨ intPt x i = 1 := by
  unfold intPt; split <;> simp

theorem toQ_intPt (x : Cube s) : toQ (intPt x) = value x := by
  ext i; simp only [toQ, intPt, value]; split <;> simp

theorem diffs_eq (Y : Finset (Cube s)) : diffs Y = diffSpan (toRat (Y.image intPt)) := by
  unfold diffs diffSpan
  congr 1
  ext v
  constructor
  · rintro ⟨y, hy, y', hy', rfl⟩
    refine ⟨value y, mem_coe.2 (mem_image.2 ⟨intPt y, mem_image_of_mem _ hy, toQ_intPt y⟩),
      value y', mem_coe.2 (mem_image.2 ⟨intPt y', mem_image_of_mem _ hy', toQ_intPt y'⟩), rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨b', hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
    obtain ⟨a₁, ha₁, rfl⟩ := mem_image.1 ha'
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hb'
    exact ⟨a₁, ha₁, b₁, hb₁, by rw [← toQ_intPt, ← toQ_intPt]; rfl⟩

/-- Peeling for Boolean words. -/
theorem peel_cube {p : ℕ} {K a : ℝ} (h : ∀ X : Finset (Fin s → ℤ), IsCube X →
    X.Nonempty → ∃ Y ⊆ X, Y.Nonempty ∧ (∀ y₀ ∈ Y, LatSpread p K Y y₀) ∧
      Real.logb 2 ((X.card : ℝ) / Y.card) ≤ a) (P : Finset (Cube s)) (hP : P.Nonempty) :
    ∃ Y ⊆ P, Y.Nonempty ∧ (∀ y₀ ∈ Y.image intPt, LatSpread p K (Y.image intPt) y₀) ∧
      Real.logb 2 ((P.card : ℝ) / Y.card) ≤ a := by
  obtain ⟨Z, h1, h2, h3, h4⟩ := h (P.image intPt) (fun y hy i => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy; exact intPt_cube x i) (hP.image _)
  obtain ⟨Y, hY, rfl⟩ := subset_image_iff.1 h1
  rw [card_image_of_injective _ intPt_injective, card_image_of_injective _ intPt_injective] at h4
  exact ⟨Y, by exact_mod_cast hY, by simpa using h2, h3, h4⟩

/-- The two forms of the spread hypothesis. -/
theorem unifSpread_of_lat {p : ℕ} {K : ℝ} {Y : Finset (Fin s → ℤ)} (y₀ : Y)
    (h : LatSpread p K Y y₀.1) : UnifSpread p K (anchored Y y₀) := fun H hH x => by
  refine le_trans (le_of_eq ?_) (h H hH x)
  rw [Fintype.card_coe]
  congr 2
  refine card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro y hy
    exact mem_filter.2 ⟨y.2, _, (mem_filter.1 hy).2, rfl⟩
  · intro y hy
    obtain ⟨hy, v, hv, e⟩ := mem_filter.1 hy
    refine ⟨⟨y, hy⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    have : anchored Y y₀ ⟨y, hy⟩ - x = v := Subtype.ext e.symm
    rw [this]; exact hv

end FiniteMath.SymmCount
