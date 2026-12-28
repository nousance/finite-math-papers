module

public import Review.SymmCountRecoveryProof.Recover
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-! # Lemmas 7.5 and 7.6 for cube sets -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical Pointwise

variable {s : ℕ}

/-- The lattice of the differences. -/
def latticeOf (Y : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))

/-- The anchored point `y - y₀` in the lattice. -/
def anchored (Y : Finset (Fin s → ℤ)) (y₀ y : Y) : latticeOf Y :=
  ⟨y.1 - y₀.1, Submodule.subset_span ⟨y.1, y.2, y₀.1, y₀.2, rfl⟩⟩

theorem lattice_coords (Y : Finset (Fin s → ℤ)) :
    ∃ r ≤ s, Nonempty (latticeOf Y ≃+ (Fin r → ℤ)) := by
  refine ⟨Module.finrank ℤ (latticeOf Y), ?_, ⟨(Module.finBasis ℤ (latticeOf Y)).equivFun.toAddEquiv⟩⟩
  have := Submodule.finrank_le (latticeOf Y)
  rwa [Module.finrank_fin_fun] at this

theorem anchored_generate (Y : Finset (Fin s → ℤ)) (y₀ : Y) :
    AddSubgroup.closure (Set.range (anchored Y y₀)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have : (⟨a - b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩⟩ : latticeOf Y) =
        anchored Y y₀ ⟨a, ha⟩ - anchored Y y₀ ⟨b, hb⟩ := by
      refine Subtype.ext ?_
      change a - b = (a - y₀.1) - (b - y₀.1)
      abel
    exact this ▸ AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨_, rfl⟩)
      (AddSubgroup.subset_closure ⟨_, rfl⟩)
  | zero => exact AddSubgroup.zero_mem _
  | add a b _ _ h1 h2 => exact AddSubgroup.add_mem _ h1 h2
  | smul t a _ h => exact AddSubgroup.zsmul_mem _ h t

theorem ceil_logT (s : ℕ) : (0:ℝ) < ⌈logT s ^ 2⌉₊ ∧ (⌈logT s ^ 2⌉₊ : ℝ) ≤ 2*logT s^2 := by
  have h1 : 1 ≤ logT s ^ 2 := one_le_pow₀ (one_le_logT s)
  refine ⟨by exact_mod_cast Nat.ceil_pos.2 (by linarith), ?_⟩
  have := (Nat.ceil_lt_add_one (a := logT s ^ 2) (by linarith)).le
  linarith

/-- Lemma 7.5. -/
theorem heavy_cube {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → ∀ (Y : Finset (Fin s → ℤ)) (y₀ : Y),
      UnifSpread p ⌈logT s ^ 2⌉₊ (anchored Y y₀) →
      {f : latticeOf Y →+ ℤ | (∀ y, |((f (anchored Y y₀ y) : ℤ) : ℝ)| ≤ (s:ℝ)^A) ∧
        (s:ℝ)^(-heavyExp c) ≤
          ((univ.filter fun y => f (anchored Y y₀ y) = 0).card : ℝ) / Y.card}.Finite ∧
      ({f : latticeOf Y →+ ℤ | (∀ y, |((f (anchored Y y₀ y) : ℤ) : ℝ)| ≤ (s:ℝ)^A) ∧
        (s:ℝ)^(-heavyExp c) ≤
          ((univ.filter fun y => f (anchored Y y₀ y) = 0).card : ℝ) / Y.card}.ncard : ℝ) ≤
        (2:ℝ)^(C*(s/logT s^10)) := by
  obtain ⟨C, hC, h⟩ := heavy_param hc A hA
  refine ⟨C, hC, fun s hs Y y₀ hX => ?_⟩
  haveI : Nonempty Y := ⟨y₀⟩
  have cY : (0:ℝ) < Y.card := by exact_mod_cast card_pos.2 ⟨_, y₀.2⟩
  obtain ⟨r, hr, ⟨e⟩⟩ := lattice_coords Y
  set S := {f : latticeOf Y →+ ℤ | (∀ y, |((f (anchored Y y₀ y) : ℤ) : ℝ)| ≤ (s:ℝ)^A) ∧
        (s:ℝ)^(-heavyExp c) ≤
          ((univ.filter fun y => f (anchored Y y₀ y) = 0).card : ℝ) / Y.card}
  have key : ∀ F : Finset (latticeOf Y →+ ℤ), (F : Set (latticeOf Y →+ ℤ)) ⊆ S →
      (F.card : ℝ) ≤ (2:ℝ)^(C*(s/logT s^10)) := fun F hF =>
    h s r hs hr _ (ceil_logT s).1 (ceil_logT s).2 Y (latticeOf Y) e (anchored Y y₀) hX
      (anchored_generate Y y₀) F (fun f hf => (hF hf).1) (fun f hf => by
        have := (hF hf).2
        rw [le_div_iff₀ cY] at this
        rw [Fintype.card_coe]; exact this)
  have fin : S.Finite := by
    by_contra hinf
    obtain ⟨F, h1, h2⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(2:ℝ)^(C*(s/logT s^10))⌋₊ + 1)
    have h3 := key F h1
    rw [h2] at h3
    have := Nat.lt_floor_add_one ((2:ℝ)^(C*(s/logT s^10)))
    push_cast at h3; linarith
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S fin]
  exact key _ (by rw [Set.Finite.coe_toFinset])

/-- The linear form of a word on the lattice. -/
def wordForm (Y : Finset (Fin s → ℤ)) (h : Fin s → ℤ) : latticeOf Y →+ ℤ :=
  AddMonoidHom.mk' (fun x => h ⬝ᵥ x.1) (fun a b => by
    rw [Submodule.coe_add, dotProduct_add])

theorem wordForm_apply (Y : Finset (Fin s → ℤ)) (h : Fin s → ℤ) (y₀ y : Y) :
    wordForm Y h (anchored Y y₀ y) = h ⬝ᵥ (y.1 - y₀.1) := rfl

theorem wordForm_zero (Y : Finset (Fin s → ℤ)) (h : Fin s → ℤ) :
    wordForm Y h = 0 ↔ ∀ v ∈ Submodule.span ℚ ((fun (v : Fin s → ℤ) (i : Fin s) => (v i : ℚ)) ''
      ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))), (fun i => (h i : ℚ)) ⬝ᵥ v = 0 := by
  have cast : ∀ v : Fin s → ℤ, (fun i => (h i : ℚ)) ⬝ᵥ (fun i => (v i : ℚ)) = ((h ⬝ᵥ v : ℤ) : ℚ) := by
    intro v; simp [dotProduct]
  constructor
  · intro h0 v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      change (fun i => (h i : ℚ)) ⬝ᵥ (fun i => (w i : ℚ)) = 0
      rw [cast]
      have : wordForm Y h ⟨w, Submodule.subset_span hw⟩ = 0 := by rw [h0]; rfl
      have h1 : h ⬝ᵥ w = 0 := this
      rw [h1, Int.cast_zero]
    | zero => rw [dotProduct_zero]
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul t a _ ha => rw [dotProduct_smul, ha, smul_zero]
  · intro h0
    ext ⟨x, hx⟩
    change h ⬝ᵥ x = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have := h0 _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      have h1 : ((h ⬝ᵥ x : ℤ) : ℚ) = 0 := (cast x).symm.trans this
      exact_mod_cast h1
    | zero => rw [dotProduct_zero]
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul t a _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- Recovery for cube sets at the cubic spread threshold. -/
theorem recover_cube_cubic {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 1 ≤ A) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → ∀ Y : Finset (Fin s → ℤ),
      (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → ∀ y₀ : Y, ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^3 →
      UnifSpread p K₀ (anchored Y y₀) → ∀ D : Finset (Fin s → ℤ), D.Nonempty →
      (∀ h ∈ D, ∀ i, |(h i : ℝ)| ≤ (s:ℝ)^(A-1)) → ∀ m : ℕ,
      (Real.logb 2 D.card + 2)/(heavyExp c * Real.logb 2 s) ≤ m → s/logT s^6 ≤ m →
      ∃ ys : Fin m → Y, ∀ h ∈ D, (∀ i, h ⬝ᵥ ((ys i).1 - y₀.1) = 0) ↔
        ∀ v ∈ Submodule.span ℚ ((fun (v : Fin s → ℤ) (i : Fin s) => (v i : ℚ)) ''
          ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))), (fun i => (h i : ℚ)) ⬝ᵥ v = 0 := by
  obtain ⟨s₀, h1, h⟩ := recover_param_cubic hc A (by linarith)
  refine ⟨s₀, h1, fun s hs Y hY y₀ K₀ K0 K2 hX D hD hval m hm₁ hm₂ => ?_⟩
  haveI : Nonempty Y := ⟨y₀⟩
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast h1.trans hs
  obtain ⟨r, hr, ⟨e⟩⟩ := lattice_coords Y
  obtain ⟨ys, hys⟩ := h s r hs hr K₀ K0 K2 Y (latticeOf Y) e (anchored Y y₀) hX
    (anchored_generate Y y₀) _ D (wordForm Y) hD (fun h hh y => by
      rw [wordForm_apply]
      unfold dotProduct
      push_cast
      calc _ ≤ ∑ i, |(h i : ℝ) * ((((y.1 - y₀.1) i : ℤ)) : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin s, (s:ℝ)^(A-1) := by
          refine sum_le_sum fun i _ => ?_
          have h3 : |(((y.1 - y₀.1) i : ℤ) : ℝ)| ≤ 1 := by
            rw [Pi.sub_apply]
            rcases hY _ y.2 i with a | a <;> rcases hY _ y₀.2 i with b | b <;> rw [a, b] <;> norm_num
          rw [abs_mul]
          calc _ ≤ (s:ℝ)^(A-1) * 1 := by gcongr; exact hval h hh i
            _ = _ := mul_one _
        _ = (s:ℝ)^A := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_sub (by linarith),
            Real.rpow_one]; field_simp) m hm₁ hm₂
  refine ⟨ys, fun h hh => ?_⟩
  rw [← wordForm_zero, ← hys h hh]
  rfl

/-- Lemma 7.6, for any `K₀ ≤ 2 T²`. -/
theorem recover_cube {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 1 ≤ A) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → ∀ Y : Finset (Fin s → ℤ),
      (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → ∀ y₀ : Y, ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^2 →
      UnifSpread p K₀ (anchored Y y₀) → ∀ D : Finset (Fin s → ℤ), D.Nonempty →
      (∀ h ∈ D, ∀ i, |(h i : ℝ)| ≤ (s:ℝ)^(A-1)) → ∀ m : ℕ,
      (Real.logb 2 D.card + 2)/(heavyExp c * Real.logb 2 s) ≤ m → s/logT s^6 ≤ m →
      ∃ ys : Fin m → Y, ∀ h ∈ D, (∀ i, h ⬝ᵥ ((ys i).1 - y₀.1) = 0) ↔
        ∀ v ∈ Submodule.span ℚ ((fun (v : Fin s → ℤ) (i : Fin s) => (v i : ℚ)) ''
          ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))), (fun i => (h i : ℚ)) ⬝ᵥ v = 0 := by
  obtain ⟨s₀,h₀,recov⟩ := recover_cube_cubic hc A hA
  refine ⟨s₀,h₀,fun s hs X hX x K k0 k2 => recov s hs X hX x K k0 (k2.trans ?_)⟩
  have t := one_le_logT s
  gcongr
  norm_num

end FiniteMath.SymmCount
