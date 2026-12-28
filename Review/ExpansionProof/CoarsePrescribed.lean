module

public import Review.ExpansionProof.CoarseRectangular
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Exposing a specified set of rows

The conditioning event may have zero mass. The resulting inequality
keeps its probability as a factor and never divides by that factor.
-/

noncomputable section
namespace FiniteMath.Boundary.Coarse

open Finset Matrix Filter
open _root_.NearFair (AugmentedRelation)
open scoped Classical

variable {n m i : ℕ}

/-- The prescribed real rows in the order of their finite labels. -/
def family (y : Sample i n) : Fin i → Fin n → ℝ :=
  fun k j => (vector (y j) k : ℝ)

/-- Split a singularity relation along any partition of the rows. -/
theorem augmented_of_not_full (e : Fin i ⊕ Fin m ≃ Fin n) (x : Sample n n)
    (hx : ¬ full (mat x)) :
    AugmentedRelation
      ((mat (subSample (fun k => e (.inr k)) id x)).map (Int.castRingHom ℝ))
      (family (subSample (fun k => e (.inl k)) id x)) := by
  let A := (mat x).map (Int.castRingHom ℝ)
  have hnot : ¬ Function.Injective A.vecMul := by
    rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun h => hx ((full_iff_det_real_ne_zero _).mpr h)
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hnot
  let z := u - v
  have hz : z ᵥ* A = 0 := by rw [show z = u - v from rfl, sub_vecMul, huv, sub_self]
  have hn : z ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨fun k => z (e (.inr k)), fun k => -z (e (.inl k)), ?_, ?_⟩
  · funext j
    have h := congrFun hz j
    change ∑ k, z k * A k j = 0 at h
    rw [← e.sum_comp (fun k => z k * A k j), Fintype.sum_sum_type] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right h
  · by_contra! h
    apply hn
    funext j
    obtain ⟨k, rfl⟩ := e.surjective j
    cases k with
    | inl k =>
      have hk := congrFun h.2 k
      exact neg_eq_zero.mp hk
    | inr k => exact congrFun h.1 k

/-- Choose an ordering of the head and of its complement, respecting
the original labels even when either set is empty. -/
theorem split_exists (I : Finset (Fin n)) (hm : m + I.card = n) :
    ∃ e : Fin I.card ⊕ Fin m ≃ Fin n,
      Set.range (fun k => e (.inl k)) = (I : Set (Fin n)) := by
  let e₁ : Fin I.card ≃ ↥I := Fintype.equivOfCardEq (by simp)
  let e₂ : Fin m ≃ ↥(Iᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega)
  let e₃ : ↥(Iᶜ) ≃ {j // j ∉ I} := Equiv.subtypeEquivRight fun _ => Finset.mem_compl
  refine ⟨(Equiv.sumCongr e₁ (e₂.trans e₃)).trans (Equiv.sumCompl (· ∈ I)), ?_⟩
  apply Set.ext
  intro j
  change (∃ k, (e₁ k).val = j) ↔ j ∈ I
  constructor
  · rintro ⟨k, rfl⟩
    exact (e₁ k).property
  · intro hj
    exact ⟨e₁.symm ⟨j, hj⟩, congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj⟩)⟩

/-- Transfer a uniform fixed-span bound to an arbitrary event measurable
from the specified head. -/
theorem conditional_dependence {r p b a : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hsum : r + p + b = 1) (ha : 0 ≤ a)
    (I : Finset (Fin n)) (hm : m + I.card = n)
    (E : Sample n n → Prop)
    (hE : ∀ x y, (∀ j i, i ∈ I → x j i = y j i) → E x → E y)
    (hspan : ∀ g : Fin I.card → Fin n → ℝ, LinearIndependent ℝ g →
      prob r p b (fun z : Sample m n =>
        AugmentedRelation ((mat z).map (Int.castRingHom ℝ)) g) ≤ a) :
    prob r p b (fun x => E x ∧ independentRows I x ∧ ¬ full (mat x)) ≤ prob r p b E * a := by
  obtain ⟨e, he⟩ := split_exists I hm
  let s (j : Fin I.card) := e (.inl j)
  let t (j : Fin m) := e (.inr j)
  have hs : Function.Injective s := e.injective.comp Sum.inl_injective
  have ht : Function.Injective t := e.injective.comp Sum.inr_injective
  have hst (j k) : s j ≠ t k := fun h => Sum.inl_ne_inr (e.injective h)
  have hmem (k : Fin I.card) : s k ∈ I := by
    change s k ∈ (I : Set (Fin n))
    rw [← he]
    exact ⟨k, rfl⟩
  let P (y : Sample I.card n) :=
    (∃ x, subSample s id x = y ∧ E x) ∧ LinearIndependent ℝ (family y)
  let Q (y : Sample I.card n) (z : Sample m n) :=
    AugmentedRelation ((mat z).map (Int.castRingHom ℝ)) (family y)
  have hP : prob r p b P ≤ prob r p b E := by
    rw [← prob_subSample hsum hs Function.injective_id P]
    refine prob_mono hr hp hb ?_
    rintro x ⟨⟨y, hy, hy'⟩, _⟩
    refine hE y x ?_ hy'
    intro j k hk
    have hk' : k ∈ Set.range s := (show Set.range s = (I : Set (Fin n)) from he).symm ▸
      (show k ∈ (I : Set (Fin n)) from hk)
    obtain ⟨k, rfl⟩ := hk'
    exact congrFun (congrFun hy j) k
  have hCQ : prob r p b (fun x =>
      P (subSample s id x) ∧ Q (subSample s id x) (subSample t id x)) ≤ prob r p b P * a := by
    exact prob_blocks_and_le hr hp hb hsum (Function.injective_id.prodMap hs)
      (Function.injective_id.prodMap ht)
      (fun j k h => hst j.2 k.2 (congrArg Prod.snd h)) P Q (fun y hy => hspan _ hy.2)
  refine le_trans ?_ (hCQ.trans (mul_le_mul_of_nonneg_right hP ha))
  refine prob_mono hr hp hb ?_
  rintro x ⟨hx, hind, hfail⟩
  refine ⟨⟨⟨x, rfl, hx⟩, ?_⟩, augmented_of_not_full e x hfail⟩
  let f : Fin I.card → ↥I := fun k => ⟨s k, hmem k⟩
  have hf : Function.Injective f := fun _ _ h => hs (congrArg Subtype.val h)
  exact (show LinearIndependent ℝ (fun i : ↥I => fun j => (vector (x j) i.val : ℝ))
    from hind).comp f hf

end FiniteMath.Boundary.Coarse
end
