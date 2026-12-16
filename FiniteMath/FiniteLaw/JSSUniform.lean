module

public import FiniteMath.FiniteLaw.JSSMaskBase
public import FiniteMath.FiniteLaw.JSSReduce

@[expose] public section

/-!
# Independent rows give uniform joint images

A right inverse over the prime field can be lifted digit by digit on
any abelian group killed by a power of the prime. This extends the
binary construction of Smooth to arbitrary natural coefficients.
-/

noncomputable section
namespace JSS

open Finset
open scoped Classical BigOperators

variable {I κ A : Type*} [Fintype I] [Fintype κ] [AddCommGroup A]
variable {q J b r j : ℕ} [Fact q.Prime]

/-- The coefficients have natural lifts, so the target only needs an additive structure. -/
def natTupleMap (C : κ → I → ℕ) : (I → A) →+ (κ → A) where
  toFun v l := ∑ i, C l i • v i
  map_zero' := by ext; simp
  map_add' v w := by ext; simp [smul_add, sum_add_distrib]

private lemma primeDual {t : κ → I → ZMod q} (ht : LinearIndependent (ZMod q) t) :
    ∃ w : I → κ → ZMod q, ∀ k l, ∑ i, t k i * w i l = if l = k then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination (ZMod q) t).exists_leftInverse_of_injective
    (by rw [LinearMap.ker_eq_bot]; exact ht.fintypeLinearCombination_injective)
  refine ⟨fun i => g (Pi.single i 1), ?_⟩
  intro k l
  have h : g (t k) = Pi.single k 1 := by
    simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply_single,
      one_smul, LinearMap.id_apply] using LinearMap.congr_fun hg (Pi.single k 1)
  have he : ∑ i, t k i • (Pi.single i (1 : ZMod q)) = t k := by
    funext p
    simp [Pi.smul_apply, Pi.single_apply]
  have hw := congrArg g he
  rw [h, map_sum] at hw
  simpa only [Fintype.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    using congrFun hw l

variable {C : κ → I → ℕ}

private lemma liftedDual (ht : LinearIndependent (ZMod q) (fun k i => (C k i : ZMod q))) :
    ∃ (w : I → κ → ℕ) (e : κ → κ → ℕ),
      ∀ k l, ∑ i, C k i * w i l = (if l = k then 1 else 0) + q * e k l := by
  obtain ⟨u, hu⟩ := primeDual ht
  let n := fun k l => ∑ i, C k i * (u i l).val
  refine ⟨fun i l => (u i l).val, fun k l => n k l / q, ?_⟩
  intro k l
  have hc : (n k l : ZMod q) = if l = k then 1 else 0 := by
    simp only [n, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, hu]
  have hm : n k l % q = if l = k then 1 else 0 := by
    rw [← ZMod.val_natCast, hc]
    have : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
    split <;> simp [ZMod.val_one]
  exact (Nat.mod_add_div (n k l) q).symm.trans (congrArg (· + q * (n k l / q)) hm)

private lemma solvePrime (ht : LinearIndependent (ZMod q) (fun k i => (C k i : ZMod q)))
    (y : κ → A) : ∃ v u, natTupleMap C v = y + q • u := by
  obtain ⟨w, e, he⟩ := liftedDual ht
  refine ⟨fun i => ∑ l, w i l • y l, fun k => ∑ l, e k l • y l, ?_⟩
  funext k
  change ∑ i, C k i • (∑ l, w i l • y l) = y k + q • ∑ l, e k l • y l
  simp_rw [smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, he, add_smul, sum_add_distrib]
  simp [ite_smul]

private lemma solvePrecision (ht : LinearIndependent (ZMod q) (fun k i => (C k i : ZMod q)))
    (y : κ → A) (n : ℕ) : ∃ v u, natTupleMap C v = y + (q ^ n : ℕ) • u := by
  induction n with
  | zero => exact ⟨0, -y, by simp⟩
  | succ n ih =>
    obtain ⟨v, u, hv⟩ := ih
    obtain ⟨w, z, hw⟩ := solvePrime ht u
    refine ⟨v - (q ^ n : ℕ) • w, -z, ?_⟩
    rw [map_sub, map_nsmul, hv, hw, smul_add, smul_smul, pow_succ,
      ← sub_sub, add_sub_cancel_right, sub_eq_add_neg, smul_neg]

/-- Any independent system modulo q is onto every target killed by q^J. -/
theorem nat_tuple_onto (ht : LinearIndependent (ZMod q) (fun k i => (C k i : ZMod q)))
    (hA : ∀ y : A, (q ^ J : ℕ) • y = 0) :
    Function.Surjective (natTupleMap C : (I → A) →+ (κ → A)) := by
  intro y
  obtain ⟨v, z, hv⟩ := solvePrecision ht y J
  have hz : (q ^ J : ℕ) • z = 0 := funext fun i => hA (z i)
  exact ⟨v, by rw [hv, hz, add_zero]⟩

/-- Joint uniformity for a prescribed finite array of coefficients.
Targets may couple the rows by an arbitrary predicate. -/
theorem residue_tuple_uniform [DecidableEq I] [DecidableEq κ]
    (hJ : 0 < J) (W : κ → I → D q J)
    (ht : LinearIndependent (ZMod q) (fun k i => modQ hJ (W k i)))
    (P : (κ → G q J r) → Prop) :
    pr (fun v : I → G q J r => P (fun k => ∑ i, (W k i).val • v i)) = pr P := by
  let C := fun k i => (W k i).val
  have h : LinearIndependent (ZMod q) (fun k i => (C k i : ZMod q)) := by
    simpa only [C, modQ_val hJ] using ht
  exact Smooth.pr_onto (natTupleMap C) (nat_tuple_onto h G_killed) P

theorem residue_tuple_target [DecidableEq I] [DecidableEq κ]
    (hJ : 0 < J) (W : κ → I → D q J)
    (ht : LinearIndependent (ZMod q) (fun k i => modQ hJ (W k i))) (z : κ → G q J r) :
    pr (fun v : I → G q J r => (fun k => ∑ i, (W k i).val • v i) = z) =
      1 / (Fintype.card (G q J r) : ℝ) ^ Fintype.card κ := by
  refine (residue_tuple_uniform hJ W ht (fun x => x = z)).trans ?_
  rw [Smooth.pr_singleton, Fintype.card_fun, Nat.cast_pow]

variable {ι : Type} {a : ι → ℤ_[q]} {t : Fin j → Fin b → ι}

def maskTupleMap (a : ι → ℤ_[q]) (t : Fin j → Fin b → ι) :
    (Fin b → G q J r) →+ (Fin j → G q J r) :=
  natTupleMap (fun k i => (PadicInt.toZModPow J (a (t k i))).val)

@[simp] lemma maskTupleMap_apply (v : Fin b → G q J r) (k : Fin j) :
    maskTupleMap a t v k = maskSum a v (t k) := rfl

theorem mask_tuple_onto (ht : LinearIndependent (ZMod q) (maskRow a ∘ t)) :
    Function.Surjective (maskTupleMap a t : (Fin b → G q J r) →+ (Fin j → G q J r)) := by
  by_cases hJ : 0 < J
  · apply nat_tuple_onto (q := q) _ (G_killed (J := J))
    simp only [modQ_val hJ, modQ_toZModPow]
    exact ht
  · have : J = 0 := Nat.eq_zero_of_not_pos hJ
    subst J
    have : Subsingleton (D q 0) := by unfold D; rw [pow_zero]; infer_instance
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

theorem mask_tuple_uniform (ht : LinearIndependent (ZMod q) (maskRow a ∘ t))
    (P : (Fin j → G q J r) → Prop) :
    pr (fun v : Fin b → G q J r => P (fun k => maskSum a v (t k))) = pr P :=
  Smooth.pr_onto (maskTupleMap a t) (mask_tuple_onto ht) P

/-- Product targets give the familiar density to the j-th power. -/
theorem mask_tuple_hits (ht : LinearIndependent (ZMod q) (maskRow a ∘ t))
    (E : G q J r → Prop) :
    pr (fun v : Fin b → G q J r => ∀ k, E (maskSum a v (t k))) = (pr E) ^ j := by
  refine (mask_tuple_uniform ht (fun y => ∀ k, E (y k))).trans ?_
  rw [pr, pr, expect_pow, Fintype.piFinset_univ]
  apply expect_congr rfl
  intro x _
  by_cases h : ∀ k, E (x k) <;> simp [flag, prod_boole, h]

end JSS
