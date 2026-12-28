module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Review.SymmNamingProof.Defs

@[expose] public section

/-! # Fibres of short restrictions (first half of the restriction count in Lemma 7.4)

A set of cube words `{0,…,B-1}^s` whose differences lie in a subspace `C` has at most
`B^(dim C)` elements, by projecting to `dim C` coordinates that are injective on `C`.
Hence the cube has at least `B^(s - dim C_B)` distinct restrictions to `D_Y`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Module Finset
open scoped Pointwise Classical

variable {s : ℕ}

/-- Some `dim C` coordinates are injective on `C`. -/
theorem coord_select (C : Submodule ℚ (Fin s → ℚ)) :
    ∃ J : Finset (Fin s), J.card ≤ finrank ℚ C ∧
      ∀ v ∈ C, (∀ i ∈ J, v i = 0) → v = 0 := by
  let f : Fin s → Module.Dual ℚ C := fun i => (LinearMap.proj i).comp C.subtype
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent'.{0} ℚ f
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  · intro v hv h0
    have key : ∀ g ∈ Submodule.span ℚ (Set.range (f ∘ a)), g ⟨v, hv⟩ = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    funext i
    have := key (f i) (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
    simpa [f] using this

/-- The cube `{0,…,B-1}^s` in `ℚ^s`. -/
def cubeF (s B : ℕ) : Finset (Fin s → ℚ) :=
  Fintype.piFinset fun _ => (Finset.range B).image (fun n : ℕ => (n:ℚ))

theorem card_cubeF (s B : ℕ) : (cubeF s B).card = B ^ s := by
  rw [cubeF, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

theorem mem_cubeF {B : ℕ} {v : Fin s → ℚ} : v ∈ cubeF s B ↔ ∀ i, ∃ n : ℕ, n < B ∧ (n:ℚ) = v i := by
  simp [cubeF]

/-- A set of cube words with differences in `C` has at most `B^(dim C)` elements. -/
theorem cube_fibre {B : ℕ} (hB : 1 ≤ B) (C : Submodule ℚ (Fin s → ℚ)) (F : Finset (Fin s → ℚ))
    (hF : F ⊆ cubeF s B) (hd : ∀ v ∈ F, ∀ w ∈ F, v - w ∈ C) :
    F.card ≤ B ^ finrank ℚ C := by
  obtain ⟨J, hJ, hinj⟩ := coord_select C
  let T : Finset (J → ℚ) := Fintype.piFinset fun _ => (Finset.range B).image (fun n : ℕ => (n:ℚ))
  have hT : T.card = B ^ J.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  calc F.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun v (j : J) => v j) ?_ ?_
        · intro v hv
          have hv' := mem_cubeF.mp (hF hv)
          simp only [T, Fintype.mem_piFinset, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
          intro j
          exact hv' j
        · intro v hv w hw e
          have := hinj (v - w) (hd v hv w hw) (fun i hi => by
            have := congrFun e ⟨i, hi⟩
            simp only at this
            simp [this])
          exact sub_eq_zero.mp this
    _ = B ^ J.card := hT
    _ ≤ B ^ finrank ℚ C := Nat.pow_le_pow_right hB hJ

/-- The number of distinct restrictions to `D_Y` of words of the cube `{0,…,B-1}^s`. -/
def restrictions (B : ℕ) (Y : Finset (Fin s → ℚ)) : ℕ :=
  ((cubeF s B).image (orth (diffSpan Y)).mkQ).card

/-- Differences of cube words are dictionary words. -/
theorem sub_mem_dict {B : ℕ} {v w : Fin s → ℚ} (hv : v ∈ cubeF s B) (hw : w ∈ cubeF s B) :
    v - w ∈ dict B := by
  intro i
  obtain ⟨n, hn, en⟩ := mem_cubeF.mp hv i
  obtain ⟨k, hk, ek⟩ := mem_cubeF.mp hw i
  refine ⟨(n:ℤ) - k, by simp [← en, ← ek], ?_⟩
  rw [abs_le]; constructor <;> omega

/-- The restriction count: `B^(s - dim C_B)` is at most the number of restrictions. -/
theorem restrictions_ge {B : ℕ} (hB : 1 ≤ B) (Y : Finset (Fin s → ℚ)) :
    B ^ (s - finrank ℚ (shortSpan B Y)) ≤ restrictions B Y := by
  set c := finrank ℚ (shortSpan B Y)
  have hc : c ≤ s := by
    have := Submodule.finrank_le (shortSpan B Y)
    simpa using this
  have hfib : ∀ r ∈ (cubeF s B).image (orth (diffSpan Y)).mkQ,
      ((cubeF s B).filter fun v => (orth (diffSpan Y)).mkQ v = r).card ≤ B ^ c := by
    intro r _
    refine cube_fibre hB _ _ (Finset.filter_subset _ _) ?_
    intro v hv w hw
    rw [Finset.mem_filter] at hv hw
    apply Submodule.subset_span
    refine ⟨sub_mem_dict hv.1 hw.1, ?_⟩
    have := hv.2.trans hw.2.symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    exact this
  have h1 : B ^ s ≤ restrictions B Y * B ^ c := by
    rw [← card_cubeF s B, Finset.card_eq_sum_card_image (orth (diffSpan Y)).mkQ]
    calc _ ≤ ∑ _r ∈ (cubeF s B).image (orth (diffSpan Y)).mkQ, B ^ c := Finset.sum_le_sum hfib
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, restrictions]
  have hpos : 0 < B ^ c := pow_pos (by omega) c
  have : B ^ (s - c) * B ^ c = B ^ s := by rw [← pow_add, Nat.sub_add_cancel hc]
  exact Nat.le_of_mul_le_mul_right (this ▸ h1) hpos

end FiniteMath.SymmNaming
