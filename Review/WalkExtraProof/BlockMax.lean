module

public import Review.WalkExtraProof.BlockBase

@[expose] public section

/-!
# Equality in the bound on sign vectors

Take coordinates that determine a space. If every choice of signs on them extends to a
sign vector of the space, each other coordinate is a linear form with values ±1 on the
whole cube. Such a form is a signed coordinate.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Finset Module
open scoped Classical

variable {m k : ℕ}

private theorem abs_unit (c : ℝ) : ∃ s : Bool, c * unit s = |c| := by
  rcases le_total 0 c with h | h
  · exact ⟨true, by simp [unit, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [unit, abs_of_nonpos h]⟩

/-- A linear form with values ±1 at all sign vectors is a signed coordinate. -/
theorem cube_form {S : Type} [Fintype S] (c : S → ℝ)
    (h : ∀ σ : S → Bool, ∃ s : Bool, ∑ i, c i * unit (σ i) = unit s) :
    ∃ (i : S) (s : Bool), ∀ x : S → ℝ, ∑ j, c j * x j = unit s * x i := by
  choose σ hσ using fun i => abs_unit (c i)
  have total : ∑ i, |c i| = 1 := by
    obtain ⟨s, hs⟩ := h σ
    simp only [hσ] at hs
    cases s with
    | true => exact hs
    | false =>
      have := sum_nonneg fun i (_ : i ∈ (univ : Finset S)) => abs_nonneg (c i)
      rw [hs] at this
      norm_num [unit] at this
  have ex : ∃ i, c i ≠ 0 := by
    by_contra! hz
    simp [hz] at total
  obtain ⟨i, hi⟩ := ex
  have flip : ∑ j, c j * unit (Function.update σ i (!σ i) j) = 1 - 2*|c i| := by
    have h1 : ∀ j, c j * unit (Function.update σ i (!σ i) j) =
        |c j| - if j = i then 2*|c i| else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        have : unit (!σ i) = -unit (σ i) := by cases σ i <;> norm_num [unit]
        rw [Function.update_self, this, mul_neg, hσ, ite_eq_left rfl]
        ring
      · rw [Function.update_of_ne hj, hσ, ite_eq_right hj, sub_zero]
    simp only [h1]
    rw [sum_sub_distrib, total]
    simp
  have one : |c i| = 1 := by
    have hpos := abs_pos.mpr hi
    obtain ⟨s, hs⟩ := h (Function.update σ i (!σ i))
    rw [flip] at hs
    cases s <;> simp only [unit] at hs
    · norm_num at hs; linarith
    · norm_num at hs; exact absurd hs hi
  have rest : ∀ j, j ≠ i → c j = 0 := by
    intro j hj
    have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset S))
      fun x _ _ => abs_nonneg (c x)
    rw [sum_pair (Ne.symm hj), total, one] at h1
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hc : ∃ s, c i = unit s := by
    rcases (abs_eq one_pos.le).mp one with h1 | h1
    · exact ⟨true, by simp [unit, h1]⟩
    · exact ⟨false, by simp [unit, h1]⟩
  obtain ⟨s, hs⟩ := hc
  refine ⟨i, s, fun x => ?_⟩
  rw [sum_eq_single i (fun j _ hj => by rw [rest j hj, zero_mul])
    (fun h => absurd (mem_univ i) h), hs]

def Maximal (k : ℕ) (V : Submodule ℝ (Fin m → ℝ)) : Prop :=
  finrank ℝ V + k = m ∧
    ((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card = 2^(m-k)

def Determines (V : Submodule ℝ (Fin m → ℝ)) (S : Finset (Fin m)) : Prop :=
  ∀ x ∈ V, (∀ i ∈ S, x i = 0) → x = 0

/-- Restriction of V to the coordinates in S. -/
def restrict (V : Submodule ℝ (Fin m → ℝ)) (S : Finset (Fin m)) : V →ₗ[ℝ] (S → ℝ) where
  toFun x i := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every space is determined by some coordinates, one for each dimension. -/
theorem exists_determines (V : Submodule ℝ (Fin m → ℝ)) :
    ∃ S : Finset (Fin m), S.card = finrank ℝ V ∧ Determines V S := by
  let φ : Fin m → Dual ℝ V := fun i => (LinearMap.proj i).comp V.subtype
  have hφ : Submodule.span ℝ (Set.range φ) = ⊤ := by
    suffices hbot : (Submodule.span ℝ (Set.range φ)).dualCoannihilator = ⊥ by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (Set.range φ)),
        hbot, Submodule.dualAnnihilator_bot]
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i
    exact hx _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ φ
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  rw [hφ] at hspan
  refine ⟨univ.map ⟨a, ha⟩, ?_, ?_⟩
  · rw [card_map, card_univ, ← Subspace.dual_finrank_eq (K := ℝ) (V := V)]
    exact (finrank_eq_card_basis (Basis.mk hli hspan.ge)).symm
  · intro x hx h0
    have hz : ∀ ψ : Dual ℝ V, ψ ⟨x, hx⟩ = 0 := by
      intro ψ
      have hψ : ψ ∈ Submodule.span ℝ (Set.range (φ ∘ a)) := hspan ▸ Submodule.mem_top
      induction hψ using Submodule.span_induction with
      | mem ψ h =>
        obtain ⟨j, rfl⟩ := h
        exact h0 (a j) (mem_map.mpr ⟨j, mem_univ j, rfl⟩)
      | zero => rfl
      | add ψ ψ' _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
      | smul c ψ _ h => rw [LinearMap.smul_apply, h, smul_zero]
    funext i
    exact hz (φ i)

theorem copies_of_maximal {V : Submodule ℝ (Fin m → ℝ)} (h : Maximal k V)
    {S : Finset (Fin m)} (hS : S.card = m-k) (hd : Determines V S) (j : Fin m) :
    ∃ i ∈ S, ∃ s : Bool, ∀ x ∈ V, x j = unit s * x i := by
  have hinj : Function.Injective (restrict V S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hd x.1 x.2 fun i hi => congrFun hx ⟨i, hi⟩)
  have hrank : finrank ℝ V = finrank ℝ (S → ℝ) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe, hS]
    have := h.1
    omega
  let R := LinearEquiv.ofInjectiveOfFinrankEq (restrict V S) hinj hrank
  have hR : ∀ x : V, ∀ i, R x i = x.1 i := fun _ _ => rfl
  let L : (S → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (V.subtype.comp R.symm.toLinearMap)
  have hL : ∀ x : V, L (R x) = x.1 j := fun x => by simp [L]
  let c : S → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ z : S → ℝ, ∑ i, c i * z i = L z := by
    intro z
    conv_rhs => rw [pi_eq_sum_univ' z]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let Z := (univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V
  let ρ : (Fin m → Bool) → (S → Bool) := fun y i => y i
  have hρ : Set.InjOn ρ Z := by
    intro y hy y' hy' he
    have hy := (mem_filter.mp hy).2
    have hy' := (mem_filter.mp hy').2
    have h1 : (⟨signs y, hy⟩ : V) = ⟨signs y', hy'⟩ := hinj (by
      funext i
      exact congrArg unit (congrFun he i))
    funext i
    exact unit_injective (congrFun (congrArg Subtype.val h1) i)
  have hsurj : Z.image ρ = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hρ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hS]
    exact h.2
  obtain ⟨i, s, hi⟩ := cube_form c fun σ => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hsurj ▸ mem_univ σ)
    refine ⟨y j, ?_⟩
    rw [hc]
    exact hL ⟨signs y, (mem_filter.mp hy).2⟩
  refine ⟨i.1, i.2, s, fun x hx => ?_⟩
  have h1 := hL ⟨x, hx⟩
  rw [← hc, hi] at h1
  exact h1.symm

theorem glue_maximal {f : Fin m → Fin (m-k)} (hk : k ≤ m) (e : Fin m → Bool)
    (hf : Function.Surjective f) : Maximal k (glue f e) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_glue hf, Fintype.card_fin]; omega
  · rw [card_signs hf, Fintype.card_fin]

/-- The coordinates in S and the signed copy taken by every coordinate. -/
theorem maximal_data {V : Submodule ℝ (Fin m → ℝ)} (h : Maximal k V) :
    ∃ (S : Finset (Fin m)) (g : Fin m → S) (e : Fin m → Bool), S.card = m-k ∧
      (∀ j (hj : j ∈ S), g j = ⟨j, hj⟩ ∧ e j = true) ∧ V = glue g e := by
  obtain ⟨S, hcard, hd⟩ := exists_determines V
  have hS : S.card = m-k := by have := h.1; omega
  choose g hg s hs using fun j => copies_of_maximal h hS hd j
  let f₀ : Fin m → S := fun j => if hj : j ∈ S then ⟨j, hj⟩ else ⟨g j, hg j⟩
  let e : Fin m → Bool := fun j => if j ∈ S then true else s j
  have copy : ∀ x ∈ V, ∀ j, x j = unit (e j) * x (f₀ j) := by
    intro x hx j
    by_cases hj : j ∈ S
    · simp [e, f₀, hj, unit]
    · simp only [e, f₀, hj, dite_false, ite_false]
      exact hs j x hx
  have hf : Function.Surjective f₀ := fun i => ⟨i.1, by simp [f₀]⟩
  refine ⟨S, f₀, e, hS, fun j hj => by simp [f₀, e, hj], ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · intro x hx a b hab
    rw [copy x hx a, copy x hx b, ← mul_assoc, ← mul_assoc, unit_sq, unit_sq, hab]
  · rw [finrank_glue hf, Fintype.card_coe]
    have := h.1
    omega

theorem data_surjective {S : Finset (Fin m)} {g : Fin m → S} {e : Fin m → Bool}
    (h : ∀ j (hj : j ∈ S), g j = ⟨j, hj⟩ ∧ e j = true) : Function.Surjective g :=
  fun i => ⟨i.1, (h i.1 i.2).1⟩

theorem maximal_glue {V : Submodule ℝ (Fin m → ℝ)} (h : Maximal k V) :
    ∃ (f : Fin m → Fin (m-k)) (e : Fin m → Bool), Function.Surjective f ∧ V = glue f e := by
  obtain ⟨S, g, e, hS, hg, rfl⟩ := maximal_data h
  let E : S ≃ Fin (m-k) := S.equivFinOfCardEq hS
  refine ⟨E ∘ g, e, E.surjective.comp (data_surjective hg), ?_⟩
  ext x
  simp only [mem_glue, Function.comp_apply, E.injective.eq_iff]

theorem maximal_rational {V : Submodule ℝ (Fin m → ℝ)} (h : Maximal k V) :
    ∃ A : Matrix (Fin k) (Fin m) ℚ, V = LinearMap.ker (A.map ((↑) : ℚ → ℝ)).mulVecLin := by
  obtain ⟨S, g, e, hS, hg, hV⟩ := maximal_data h
  have hc : Sᶜ.card = k := by
    rw [card_compl, Fintype.card_fin, hS]
    have := h.1
    omega
  let E : {j // j ∈ Sᶜ} ≃ Fin k := (Sᶜ).equivFinOfCardEq hc
  let A : Matrix (Fin k) (Fin m) ℚ := Matrix.of fun r i =>
    (if i = (E.symm r).1 then 1 else 0) -
      (if e (E.symm r).1 then 1 else -1) * if i = (g (E.symm r).1).1 then 1 else 0
  have hA (x : Fin m → ℝ) (r : Fin k) : (A.map ((↑) : ℚ → ℝ)).mulVec x r =
      x (E.symm r).1 - unit (e (E.symm r).1) * x (g (E.symm r).1).1 := by
    have h1 : ∀ i, ((A r i : ℚ) : ℝ) * x i = (if i = (E.symm r).1 then x i else 0) -
        unit (e (E.symm r).1) * if i = (g (E.symm r).1).1 then x i else 0 := by
      intro i
      simp only [A, Matrix.of_apply, unit]
      push_cast
      split_ifs <;> ring
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, h1]
    rw [sum_sub_distrib, ← mul_sum]
    simp
  refine ⟨A, ?_⟩
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [hA, Pi.zero_apply, sub_eq_zero]
  have copy : x ∈ V ↔ ∀ j, x j = unit (e j) * x (g j).1 := by
    rw [hV]
    constructor
    · intro hx j
      have hgg := hg (g j).1 (g j).2
      have := hx j (g j).1 hgg.1.symm
      rw [hgg.2] at this
      calc
        x j = unit (e j) * (unit (e j) * x j) := by rw [← mul_assoc, unit_sq, one_mul]
        _ = _ := by rw [this]; simp [unit]
    · intro hx a b hab
      rw [hx a, hx b, ← mul_assoc, ← mul_assoc, unit_sq, unit_sq, hab]
  rw [copy]
  constructor
  · intro hx r
    exact hx _
  · intro hx j
    by_cases hj : j ∈ S
    · rw [(hg j hj).1, (hg j hj).2]; simp [unit]
    · have := hx (E ⟨j, mem_compl.mpr hj⟩)
      simpa using this

end FiniteMath.WalkExtra
