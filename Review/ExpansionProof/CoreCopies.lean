module
public import Review.ExpansionProof.Core

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

/-!
# Equality in the sign pivot bound

A normalized signed copy system has one free coordinate per block,
a distinguished representative for that coordinate, and an orientation
for every label. No choice of coordinate chart is part of the hypothesis.
-/

@[simp] theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem form_sum (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) (x : Fin k → ℝ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, Pi.basisFun_apply] using
    (congrArg f ((Pi.basisFun ℝ (Fin k)).sum_repr x)).symm

/-- A real linear form which sends the whole sign cube to signs is a signed projection.
Comparing each single flip with the all-ones assignment identifies all nonzero
coefficients, and their sum then gives the exact size of the support. -/
theorem form_copy (f : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ x : Fin k → Bool, ∃ b, f (signs x) = sign b) :
    ∃ (j : Fin k) (o : Bool), ∀ x, f x = sign o * x j := by
  obtain ⟨o,ho⟩ := hf (fun _ => true)
  change f 1 = sign o at ho
  let c := fun j : Fin k => f (Pi.single j 1)
  have hc (j : Fin k) : c j ≠ 0 → c j = sign o := by
    obtain ⟨b,hb⟩ := hf (fun i => decide (i ≠ j))
    have he : signs (fun i => decide (i ≠ j)) = 1 - (2 : ℝ) • Pi.single j (1 : ℝ) := by
      funext i
      by_cases hij : i = j <;>
        norm_num [signs, sign, FiniteMath.Review.ExpansionGeometry.sign, Pi.single_apply, hij]
    rw [he, map_sub, map_smul, ho, smul_eq_mul] at hb
    change sign o - 2 * c j = sign b at hb
    intro hj
    rcases sign_cases o with h|h <;> rcases sign_cases b with g|g <;> grind
  let S := univ.filter (fun j => c j ≠ 0)
  have hs : (S.card : ℝ) * sign o = sign o := by
    calc
      _ = ∑ j ∈ S, c j := by
        rw [sum_eq_card_nsmul (b := sign o) (fun j hj => hc j (mem_filter.mp hj).2), nsmul_eq_mul]
      _ = ∑ j, c j := by
        rw [show S = univ.filter _ from rfl, sum_filter]
        exact sum_congr rfl fun i _ => by by_cases h : c i = 0 <;> simp [h]
      _ = f 1 := by simpa [c] using (form_sum f 1).symm
      _ = sign o := ho
  have hs' : (S.card : ℝ) = 1 := mul_right_cancel₀ (sign_ne_zero o) (by simpa using hs)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show S.card = 1 by exact_mod_cast hs')
  have hj' : c j = sign o := hc j ((mem_filter.mp (show j ∈ S by simp [hj])).2)
  refine ⟨j,o,fun x => ?_⟩
  rw [form_sum f x, Fintype.sum_eq_single j]
  · exact (congrArg (fun a => x j * a) hj').trans (mul_comm ..)
  · intro i hi
    have hz : c i = 0 := by
      by_contra hne
      have : i ∈ S := mem_filter.mpr ⟨mem_univ _,hne⟩
      exact hi (by simpa [hj] using this)
    exact mul_eq_zero_of_right _ hz

structure SignedCopy (m k : ℕ) where
  block : Fin m → Fin k
  rep : Fin k → Fin m
  orient : Fin m → Bool
  block_rep : ∀ j, block (rep j) = j
  orient_rep : ∀ j, orient (rep j) = true

namespace SignedCopy

variable (C : SignedCopy m k)

/-- The real block-constant words, after applying the prescribed orientations. -/
def lift : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := sign (C.orient i) * x (C.block i)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

@[simp] theorem lift_apply (x : Fin k → ℝ) (i : Fin m) :
    C.lift x i = sign (C.orient i) * x (C.block i) := rfl

@[simp] theorem lift_rep (x : Fin k → ℝ) (j : Fin k) :
    C.lift x (C.rep j) = x j := by
  simp [C.orient_rep, C.block_rep, sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem lift_injective : Injective C.lift := by
  intro x y h
  funext j
  simpa only [lift_rep] using congrFun h (C.rep j)

def space : Space m := LinearMap.range C.lift

@[simp] theorem dim : finrank ℝ C.space = k := by
  rw [space, LinearMap.finrank_range_of_inj C.lift_injective, finrank_pi, Fintype.card_fin]

theorem mem_iff {x : Fin m → ℝ} :
    x ∈ C.space ↔ ∀ i, x i = sign (C.orient i) * x (C.rep (C.block i)) := by
  constructor
  · rintro ⟨z,rfl⟩ i
    rw [C.lift_rep,C.lift_apply]
  · exact fun h => ⟨x ∘ C.rep, (funext h).symm⟩

def duplicate (x : Fin k → Bool) (i : Fin m) : Bool :=
  if C.orient i then x (C.block i) else !(x (C.block i))

theorem signs_duplicate (x : Fin k → Bool) : signs (C.duplicate x) = C.lift (signs x) := by
  funext i
  simp only [signs, duplicate, comp_apply, lift_apply]
  cases C.orient i <;> cases x (C.block i) <;>
    norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem card : (accepted C.space).card = 2 ^ k := by
  refine le_antisymm (by simpa using card_le C.space) ?_
  have hi : Injective C.duplicate := by
    intro x y h
    funext j
    simpa [duplicate, C.orient_rep, C.block_rep] using congrFun h (C.rep j)
  have he : univ.image C.duplicate ⊆ accepted C.space := by
    intro _ h
    obtain ⟨x,-,rfl⟩ := mem_image.mp h
    exact mem_accepted.mpr ⟨signs x, (C.signs_duplicate x).symm⟩
  simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] using card_le_card he

@[simp] theorem span_eq : signSpan C.space = C.space := by
  apply span_eq_of_strict
  rw [C.card,C.dim]
  have : 0 < 2 ^ k := by positivity
  omega

end SignedCopy

namespace Chart

variable {V : Space m} (P : Chart V k)

def form (i : Fin m) : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  ((LinearMap.proj i).domRestrict V).comp P.read.symm.toLinearMap

theorem form_apply (i : Fin m) (z : Fin k → ℝ) :
    P.form i z = (P.read.symm z).val i := rfl

@[simp] theorem form_idx (j : Fin k) (z : Fin k → ℝ) : P.form (P.idx j) z = z j := by
  rw [P.form_apply, ← P.read_apply, LinearEquiv.apply_symm_apply]

/-- Restriction to the chosen free coordinates exactly tests all output forms. -/
theorem mem_project {x : Fin k → Bool} :
    x ∈ (accepted V).image P.project ↔ ∀ i, ∃ b, P.form i (signs x) = sign b := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    intro i
    refine ⟨y i,?_⟩
    rw [P.form_apply, ← P.read_signs y (mem_accepted.mp hy), LinearEquiv.symm_apply_apply]
    rfl
  · intro h
    choose y hy using h
    have hz : (P.read.symm (signs x)).val = signs y := funext hy
    refine mem_image.mpr ⟨y, mem_accepted.mpr (hz ▸ (P.read.symm (signs x)).property), ?_⟩
    funext j
    apply FiniteMath.Review.ExpansionGeometry.sign_injective
    exact (hy (P.idx j)).symm.trans (P.form_idx j _)

include P in
theorem copy_of_full (h : (accepted V).card = 2 ^ k) :
    ∃ C : SignedCopy m k, C.space = V := by
  have hu : (accepted V).image P.project = univ := by
    apply eq_univ_of_card
    rw [P.card_project,h,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have hs (i : Fin m) : ∃ (j : Fin k) (o : Bool), ∀ x, P.form i x = sign o * x j := by
    apply form_copy
    intro x
    exact P.mem_project.mp (by simp [hu]) i
  choose block orient hs using hs
  have hb (j : Fin k) : block (P.idx j) = j := by
    by_contra he
    have ht := hs (P.idx j) (Pi.single j 1)
    simp [he] at ht
  have ho (j : Fin k) : orient (P.idx j) = true := by
    have ht := hs (P.idx j) 1
    cases he : orient (P.idx j)
    · norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign, he] at ht
    · rfl
  let C : SignedCopy m k := ⟨block,P.idx,orient,hb,ho⟩
  have he (z : Fin k → ℝ) : (P.read.symm z).val = C.lift z := funext fun i => hs i z
  refine ⟨C, le_antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [← he]
    exact (P.read.symm z).property
  · intro z hz
    refine ⟨P.read ⟨z,hz⟩,?_⟩
    rw [← he,LinearEquiv.symm_apply_apply]

end Chart

theorem maximal_iff (V : Space m) :
    (accepted V).card = 2 ^ finrank ℝ V ↔
      ∃ C : SignedCopy m (finrank ℝ V), C.space = V := by
  obtain ⟨P⟩ := exists_chart V
  refine ⟨P.copy_of_full, ?_⟩
  rintro ⟨C,hC⟩
  exact (congrArg (fun W => (accepted W).card) hC).symm.trans C.card

/-- The nonspanning alternative at half the maximal sign section.
The actual subspace of signed copies is determined by the section,
even though the labelling and representatives of its blocks are not. -/
theorem half_copy {V : Space m} (h : 2 * (accepted V).card = 2 ^ finrank ℝ V)
    (hne : signSpan V ≠ V) :
    ∃ (k : ℕ) (C : SignedCopy m k), k + 1 = finrank ℝ V ∧ C.space = signSpan V ∧
      C.space < V ∧ accepted C.space = accepted V ∧
      ∀ (l : ℕ) (D : SignedCopy m l), accepted D.space = accepted V → D.space = C.space := by
  obtain ⟨hk,hc⟩ := maximal_span_of_half h hne
  obtain ⟨C,hC⟩ := (maximal_iff _).mp hc
  refine ⟨_,C,hk,hC,?_, ?_, ?_⟩
  · rw [hC]
    exact lt_of_le_of_ne (signSpan_le V) hne
  · rw [hC,accepted_signSpan]
  · intro l D hd
    rw [hC, ← D.span_eq, signSpan, signSpan, hd]

end FiniteMath.Boundary.Core
end
