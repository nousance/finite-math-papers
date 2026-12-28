module

public import Review.BinaryProductProof.DirectionModel

@[expose] public section

/-! # Linear equivalence of pairs

An invertible linear map acts on one side and its inverse transpose on the other. If both
sides span, then the table of scalar products determines the pair up to this action. -/

noncomputable section
namespace SignProjection.Origin

open Set Polytope
open scoped Classical

variable {d : ℕ} {A B A' B' A'' B'' : Set (Space d)}

def Pair (A B : Set (Space d)) : Prop :=
  Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧ ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1

def Equivalent (A B A' B' : Set (Space d)) : Prop :=
  ∃ T S : Space d ≃ₗ[ℝ] Space d, (∀ x y, T x ⬝ᵥ S y = x ⬝ᵥ y) ∧
    ((T '' A = A' ∧ S '' B = B') ∨ (T '' A = B' ∧ S '' B = A'))

theorem Equivalent.refl : Equivalent A B A B :=
  ⟨.refl ℝ _, .refl ℝ _, fun _ _ => rfl, Or.inl ⟨image_id A, image_id B⟩⟩

theorem Equivalent.symm (h : Equivalent A B A' B') : Equivalent A' B' A B := by
  obtain ⟨T, S, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · refine ⟨T.symm, S.symm, fun x y => ?_, Or.inl ⟨by simp [image_image], by simp [image_image]⟩⟩
    rw [← e, T.apply_symm_apply, S.apply_symm_apply]
  · refine ⟨S.symm, T.symm, fun x y => ?_, Or.inr ⟨by simp [image_image], by simp [image_image]⟩⟩
    rw [dotProduct_comm, ← e, T.apply_symm_apply, S.apply_symm_apply, dotProduct_comm]

private theorem image_trans (T T' : Space d ≃ₗ[ℝ] Space d) (A : Set (Space d)) :
    (T.trans T') '' A = T' '' (T '' A) := by
  rw [image_image]; rfl

theorem Equivalent.trans (h : Equivalent A B A' B') (h' : Equivalent A' B' A'' B'') :
    Equivalent A B A'' B'' := by
  obtain ⟨T, S, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    obtain ⟨T', S', e', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h'
  · exact ⟨T.trans T', S.trans S', fun x y => by simp [e, e'],
      Or.inl ⟨image_trans _ _ _, image_trans _ _ _⟩⟩
  · exact ⟨T.trans T', S.trans S', fun x y => by simp [e, e'],
      Or.inr ⟨image_trans _ _ _, image_trans _ _ _⟩⟩
  · exact ⟨T.trans S', S.trans T', fun x y => by
      simp only [LinearEquiv.trans_apply]; rw [dotProduct_comm, e', dotProduct_comm, e],
      Or.inr ⟨image_trans _ _ _, image_trans _ _ _⟩⟩
  · exact ⟨T.trans S', S.trans T', fun x y => by
      simp only [LinearEquiv.trans_apply]; rw [dotProduct_comm, e', dotProduct_comm, e],
      Or.inl ⟨image_trans _ _ _, image_trans _ _ _⟩⟩

/-- The exchange of the two sides. -/
theorem Equivalent.swap (h : Equivalent B A A' B') : Equivalent A B A' B' := by
  obtain ⟨T, S, e, h⟩ := h
  exact ⟨S, T, fun x y => by rw [dotProduct_comm, e, dotProduct_comm], h.symm.imp
    (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩

theorem Equivalent.card (h : Equivalent A B A' B') :
    (A.ncard = A'.ncard ∧ B.ncard = B'.ncard) ∨ (A.ncard = B'.ncard ∧ B.ncard = A'.ncard) := by
  obtain ⟨T, S, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Or.inl ⟨(ncard_image_of_injective _ T.injective).symm,
      (ncard_image_of_injective _ S.injective).symm⟩
  · exact Or.inr ⟨(ncard_image_of_injective _ T.injective).symm,
      (ncard_image_of_injective _ S.injective).symm⟩

/-- Some test is one against every nonzero point. -/
def Special (A B : Set (Space d)) : Prop := ∃ y ∈ B, ∀ x ∈ A, x ≠ 0 → x ⬝ᵥ y = 1

theorem Equivalent.special (h : Equivalent A B A' B') (s : Special A' B' ∨ Special B' A') :
    Special A B ∨ Special B A := by
  obtain ⟨T, S, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rcases s with ⟨_, ⟨y, hy, rfl⟩, h⟩ | ⟨_, ⟨x, hx, rfl⟩, h⟩
    · refine Or.inl ⟨y, hy, fun x hx ne => ?_⟩
      rw [← e]; exact h _ ⟨x, hx, rfl⟩ (by simpa using ne)
    · refine Or.inr ⟨x, hx, fun y hy ne => ?_⟩
      rw [dotProduct_comm, ← e, dotProduct_comm]; exact h _ ⟨y, hy, rfl⟩ (by simpa using ne)
  · rcases s with ⟨_, ⟨x, hx, rfl⟩, h⟩ | ⟨_, ⟨y, hy, rfl⟩, h⟩
    · refine Or.inr ⟨x, hx, fun y hy ne => ?_⟩
      rw [dotProduct_comm, ← e, dotProduct_comm]; exact h _ ⟨y, hy, rfl⟩ (by simpa using ne)
    · refine Or.inl ⟨y, hy, fun x hx ne => ?_⟩
      rw [← e]; exact h _ ⟨x, hx, rfl⟩ (by simpa using ne)

/-! ## The table determines the pair -/

variable {I J : Type} {a a' : I → Space d} {b b' : J → Space d}

private theorem combine (e : ∀ i j, a' i ⬝ᵥ b' j = a i ⬝ᵥ b j) (c : I →₀ ℝ) (r : J →₀ ℝ) :
    Finsupp.linearCombination ℝ a' c ⬝ᵥ Finsupp.linearCombination ℝ b' r =
      Finsupp.linearCombination ℝ a c ⬝ᵥ Finsupp.linearCombination ℝ b r := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, add_dotProduct, h, h']
  | single i t =>
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add r r' h h' => simp only [map_add, dotProduct_add, h, h']
    | single j u => simp [e]

private theorem onto (h : Submodule.span ℝ (range a) = ⊤) :
    Function.Surjective (Finsupp.linearCombination ℝ a) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, h]

private theorem map_exists (e : ∀ i j, a' i ⬝ᵥ b' j = a i ⬝ᵥ b j)
    (sa : Submodule.span ℝ (range a) = ⊤) (sb : Submodule.span ℝ (range b) = ⊤)
    (sa' : Submodule.span ℝ (range a') = ⊤) (sb' : Submodule.span ℝ (range b') = ⊤) :
    ∃ T : Space d ≃ₗ[ℝ] Space d, ∀ c, T (Finsupp.linearCombination ℝ a c) =
      Finsupp.linearCombination ℝ a' c := by
  have ker : LinearMap.ker (Finsupp.linearCombination ℝ a) =
      LinearMap.ker (Finsupp.linearCombination ℝ a') := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro z
      refine zero_of_span sb' ?_
      rintro _ ⟨j, rfl⟩
      have := combine e c (Finsupp.single j 1)
      rw [z, zero_dotProduct] at this
      simpa [dotProduct_comm] using this
    · intro z
      refine zero_of_span sb ?_
      rintro _ ⟨j, rfl⟩
      have := combine e c (Finsupp.single j 1)
      rw [z, zero_dotProduct] at this
      simpa [dotProduct_comm] using this.symm
  refine ⟨((LinearMap.quotKerEquivOfSurjective _ (onto sa)).symm.trans
    (Submodule.quotEquivOfEq _ _ ker)).trans (LinearMap.quotKerEquivOfSurjective _ (onto sa')),
    fun c => ?_⟩
  have : (LinearMap.quotKerEquivOfSurjective _ (onto sa)).symm
      (Finsupp.linearCombination ℝ a c) = Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearEquiv.trans_apply, this]
  rfl

theorem equivalent_of_table (e : ∀ i j, a' i ⬝ᵥ b' j = a i ⬝ᵥ b j)
    (sa : Submodule.span ℝ (range a) = ⊤) (sb : Submodule.span ℝ (range b) = ⊤)
    (sa' : Submodule.span ℝ (range a') = ⊤) (sb' : Submodule.span ℝ (range b') = ⊤) :
    Equivalent (range a) (range b) (range a') (range b') := by
  obtain ⟨T, hT⟩ := map_exists e sa sb sa' sb'
  obtain ⟨S, hS⟩ := map_exists (a := b) (a' := b') (b := a) (b' := a')
    (fun j i => by rw [dotProduct_comm, e, dotProduct_comm]) sb sa sb' sa'
  refine ⟨T, S, fun x y => ?_, Or.inl ⟨?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := onto sa x
    obtain ⟨r, rfl⟩ := onto sb y
    rw [hT, hS, combine e]
  · rw [← range_comp]; congr 1; funext i
    simpa using hT (Finsupp.single i 1)
  · rw [← range_comp]; congr 1; funext i
    simpa using hS (Finsupp.single i 1)

end SignProjection.Origin
