module

public import FiniteMath.Corank.Witness
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# Counting subgroups of a dyadic product

Sections 3 and 5 of the dyadic argument. Each subgroup is the kernel of a
map onto its quotient. There are at most `k` nontrivial cyclic factors in
the quotient, by counting the available homomorphisms modulo two.
-/

noncomputable section
namespace DyadicSubgroups

abbrev Ambient (J k : ℕ) := Fin k → ZMod (2 ^ J)

abbrev Shape (J k : ℕ) := Fin k → Fin (J + 1)

variable {J k : ℕ} {A : Type*} [AddCommGroup A]

/-- A list of exponents, padded with zeros for trivial factors. -/
abbrev Model (r : Shape J k) := (i : Fin k) → ZMod (2 ^ (r i).val)

lemma finite_subgroups (J k : ℕ) : Finite (AddSubgroup (Ambient J k)) :=
  Finite.of_injective (fun H => (H : Set (Ambient J k))) SetLike.coe_injective

/-- The images of the standard generators determine a homomorphism. -/
theorem generators_injective :
    Function.Injective (fun f : Ambient J k →+ A => fun i => f (Pi.single i 1)) := by
  intro f g he
  apply AddMonoidHom.ext
  intro x
  refine Pi.single_induction (fun x => f x = g x) x (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro i m
    have hm : m.val • (1 : ZMod (2 ^ J)) = m := by rw [nsmul_one, ZMod.natCast_zmod_val]
    have hi : f (Pi.single i 1) = g (Pi.single i 1) := congrFun he i
    rw [← hm, Pi.single_smul', map_nsmul, map_nsmul, hi]

lemma finite_hom [Finite A] : Finite (Ambient J k →+ A) :=
  Finite.of_injective _ generators_injective

theorem count_hom [Finite A] : Nat.card (Ambient J k →+ A) ≤ Nat.card A ^ k := by
  have h := Nat.card_le_card_of_injective _ (generators_injective (J := J) (k := k) (A := A))
  rwa [Nat.card_fun, Nat.card_fin] at h

/-- A quotient with `d` nontrivial dyadic factors supplies `2^d` distinct
homomorphisms to the two-element group, even after pullback. -/
theorem quotient_rank {I : Type*} [Fintype I]
    (q : Ambient J k →+ A) (surj : Function.Surjective q)
    (r : I → ℕ) (e : A ≃+ ((i : I) → ZMod (2 ^ r i))) (pos : ∀ i, 1 ≤ r i) :
    Fintype.card I ≤ k := by
  classical
  let u (i : I) := e.symm (Pi.single i 1)
  have hu : Witness.Prescribes (ZMod 2) u :=
    Witness.diagonal_grid r e (Function.Embedding.refl I) pos (fun _ => e.apply_symm_apply _)
  choose v hv using hu
  have inj : Function.Injective (fun b => (v b).comp q) := by
    intro a b he
    funext i
    obtain ⟨x, hx⟩ := surj (u i)
    have eq := DFunLike.congr_fun he x
    simpa only [AddMonoidHom.comp_apply, hx, hv] using eq
  let : Finite (Ambient J k →+ ZMod 2) := finite_hom
  have h := (Nat.card_le_card_of_injective _ inj).trans count_hom
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at h
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp h

/-- Reindex the nontrivial factors and append trivial factors to reach
the ambient number of coordinates. -/
private theorem pad {I : Type*} [Fintype I] (r : I → ℕ) (hr : ∀ i, r i ≤ J)
    (hlen : Fintype.card I ≤ k) :
    ∃ s : Shape J k, Nonempty (((i : I) → ZMod (2 ^ r i)) ≃+ Model s) := by
  let T := I ⊕ Fin (k - Fintype.card I)
  let d : T → ℕ := Sum.elim r (fun _ => 0)
  have hd (i : T) : d i ≤ J := by
    cases i with
    | inl i => exact hr i
    | inr _ => exact Nat.zero_le _
  let ext : ((i : I) → ZMod (2 ^ r i)) ≃+ ((i : T) → ZMod (2 ^ d i)) :=
    { toFun := fun x i => match i with
        | .inl j => x j
        | .inr _ => 0
      invFun := fun x i => x (.inl i)
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        funext i
        cases i with
        | inl _ => rfl
        | inr _ => exact Subsingleton.elim (α := ZMod 1) _ _
      map_add' := by
        intro x y
        funext i
        cases i with
        | inl _ => rfl
        | inr _ => exact Subsingleton.elim (α := ZMod 1) _ _ }
  have card : Fintype.card T = Fintype.card (Fin k) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hlen]
  let σ := Fintype.equivOfCardEq card
  refine ⟨fun i => ⟨d (σ.symm i), Nat.lt_succ_of_le (hd _)⟩, ⟨ext.trans ?_⟩⟩
  exact ⟨Equiv.piCongrLeft' (fun i => ZMod (2 ^ d i)) σ, fun _ _ => rfl⟩

/-- Classify the quotient by its padded list of cyclic factors. -/
theorem quotient_model (P : AddSubgroup (Ambient J k)) :
    ∃ r : Shape J k, Nonempty ((Ambient J k ⧸ P) ≃+ Model r) := by
  let q := QuotientAddGroup.mk' P
  have surj : Function.Surjective q := QuotientAddGroup.mk'_surjective P
  have killed (a : Ambient J k ⧸ P) : (2 ^ J : ℕ) • a = 0 := by
    obtain ⟨x, rfl⟩ := surj a
    rw [← map_nsmul, show (2 ^ J : ℕ) • x = 0 from funext fun i => Witness.grid_killed J (x i),
      map_zero]
  obtain ⟨I, fi, r, hr, ⟨e⟩⟩ := Witness.dyadic_factors killed
  have rank := quotient_rank q surj r e (fun i => (hr i).1)
  obtain ⟨s, ⟨a⟩⟩ := pad r (fun i => (hr i).2) rank
  exact ⟨s, ⟨e.trans a⟩⟩

theorem quotient_kernel (P : AddSubgroup (Ambient J k)) :
    ∃ (r : Shape J k) (f : Ambient J k →+ Model r), Nat.card (Model r) = P.index ∧ f.ker = P := by
  obtain ⟨r, ⟨e⟩⟩ := quotient_model P
  refine ⟨r, e.toAddMonoidHom.comp (QuotientAddGroup.mk' P), ?_, ?_⟩
  · rw [P.index_eq_card, Nat.card_congr e.toEquiv]
  · rw [AddMonoidHom.ker_comp_of_injective _ _ e.injective, QuotientAddGroup.ker_mk']

lemma card_ambient (J k : ℕ) : Nat.card (Ambient J k) = 2 ^ (J * k) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]

lemma index_power (P : AddSubgroup (Ambient J k)) :
    ∃ D ≤ J * k, P.index = 2 ^ D := by
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  rw [← card_ambient J k, ← P.index_mul_card]
  exact dvd_mul_right _ _

/-- Encoding a subgroup by the list of quotient factors and the images
of the ambient generators works for all indices up to a bound at once. -/
theorem count_index_le (J k n : ℕ) :
    Nat.card {P : AddSubgroup (Ambient J k) // P.index ≤ n} ≤ (J + 1) ^ k * n ^ k := by
  classical
  let S := {r : Shape J k // Nat.card (Model r) ≤ n}
  let M (s : S) := Ambient J k →+ Model s.val
  let : ∀ s, Finite (M s) := fun _ => finite_hom
  let ker (a : Σ s, M s) := a.2.ker
  have cover (P : {P : AddSubgroup (Ambient J k) // P.index ≤ n}) :
      ∃ a, ker a = P.val := by
    obtain ⟨r, f, hcard, hf⟩ := quotient_kernel P.val
    exact ⟨⟨⟨r, hcard.trans_le P.property⟩, f⟩, hf⟩
  choose encode hencode using cover
  have inj : Function.Injective encode := by
    intro P Q he
    exact Subtype.ext ((hencode P).symm.trans ((congrArg ker he).trans (hencode Q)))
  have types : Nat.card S ≤ (J + 1) ^ k := by
    have h := Nat.card_le_card_of_injective (fun s : S => s.val) Subtype.val_injective
    rwa [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
  calc
    _ ≤ Nat.card (Σ s, M s) := Nat.card_le_card_of_injective encode inj
    _ = ∑ s : S, Nat.card (M s) := Nat.card_sigma
    _ ≤ ∑ _s : S, n ^ k := Finset.sum_le_sum fun s _ =>
      count_hom.trans (Nat.pow_le_pow_left s.property k)
    _ = Nat.card S * n ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ types

theorem count_bounded (D : ℕ) (p : AddSubgroup (Ambient J k) → Prop)
    (bound : ∀ P, p P → P.index ≤ 2 ^ D) :
    Nat.card {P // p P} ≤ (J + 1) ^ k * 2 ^ (k * D) := by
  let : Finite (AddSubgroup (Ambient J k)) := finite_subgroups J k
  let incl := Subtype.impEmbedding p (fun P => P.index ≤ 2 ^ D) bound
  rw [mul_comm k D, pow_mul]
  exact (Nat.card_le_card_of_injective incl incl.injective).trans (count_index_le J k (2 ^ D))

/-- The bound at exactly the index used in the witness count. -/
theorem count_index (J k D : ℕ) :
    Nat.card {P : AddSubgroup (Ambient J k) // P.index = 2 ^ D} ≤
      (J + 1) ^ k * 2 ^ (k * D) :=
  count_bounded D _ (fun _ h => h.le)

/-- The sum of the missing cyclic lengths is the base-two logarithm of the index. -/
lemma index_deficit {P : AddSubgroup (Ambient J k)} (r : Fin k → ℕ)
    (e : P ≃+ ((i : Fin k) → ZMod (2 ^ r i))) (hr : ∀ i, r i ≤ J) :
    P.index = 2 ^ ∑ i, (J - r i) := by
  have sum : (∑ i, (J - r i)) + ∑ i, r i = J * k := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.sub_add_cancel (hr _), mul_comm]
  have card := P.index_mul_card
  rw [card_ambient, Witness.card_factors r e, ← sum, pow_add] at card
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos zero_lt_two) card

/-- The cyclic factors of the subgroup itself, with exactly `b` lengths
strictly below the ambient length. The choice of decomposition need not be unique. -/
def HasDeficiency (b : ℕ) (P : AddSubgroup (Ambient J k)) : Prop :=
  ∃ r : Fin k → ℕ, (∀ i, r i ≤ J) ∧ Fintype.card {i // r i < J} = b ∧
    Nonempty (P ≃+ ((i : Fin k) → ZMod (2 ^ r i)))

lemma HasDeficiency.index_le {P : AddSubgroup (Ambient J k)} {b : ℕ} (h : HasDeficiency b P) :
    P.index ≤ 2 ^ (b * J) := by
  obtain ⟨r, hr, hb, ⟨e⟩⟩ := h
  rw [index_deficit r e hr, ← hb]
  exact Nat.pow_le_pow_right zero_lt_two (Witness.deficit_bound J r)

lemma HasDeficiency.card_bound {P : AddSubgroup (Ambient J k)} {b : ℕ} (h : HasDeficiency b P) :
    2 ^ (J * k) ≤ 2 ^ (b * J) * Nat.card P := by
  rw [← card_ambient J k, ← P.index_mul_card]
  exact Nat.mul_le_mul_right _ h.index_le

/-- The bound used in Section 5 counts all indices compatible with a given
number of deficient factors together. -/
theorem count_deficient (J k b : ℕ) :
    Nat.card {P : AddSubgroup (Ambient J k) // HasDeficiency b P} ≤
      (J + 1) ^ k * 2 ^ (k * b * J) := by
  rw [mul_assoc k b J]
  exact count_bounded _ _ (fun _ h => h.index_le)

/-- Use a fixed index type for the witness tuple in each deficiency class.
This permits taking a union over all tuples before knowing a diagonalization. -/
theorem select {L : ℕ} {F : Set (Ambient J k)}
    (hL : 1 ≤ L) (hJ : L ≤ J) (safe : ∀ x, (2 ^ L : ℕ) • x = 0 → x ∉ F) :
    ∃ (b : Fin (k + 1)) (P : AddSubgroup (Ambient J k)),
      Witness.low _ L ≤ P ∧ Maximal (Witness.Avoids F) P ∧ HasDeficiency b.val P ∧
      ∃ (w : Fin b.val → Ambient J k) (z : Fin b.val → P),
        (∀ i, w i ∈ F) ∧ (∀ i, 2 • w i = (z i).val) ∧ Witness.Prescribes (ZMod (2 ^ L)) z := by
  obtain ⟨P, r, e, incl, hmax, hr, _, w, z, hw, hd, _, hz⟩ :=
    Witness.maximal_grid hL hJ safe
  let I := {i : Fin k // r i < J}
  have le : Fintype.card I ≤ k :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin k)
  let b : Fin (k + 1) := ⟨Fintype.card I, Nat.lt_succ_of_le le⟩
  let σ : Fin b.val ≃ I := (Fintype.equivFin I).symm
  refine ⟨b, P, incl, hmax, ⟨r, fun i => (hr i).2, rfl, ⟨e⟩⟩,
    w ∘ σ, z ∘ σ, fun i => hw (σ i), fun i => hd (σ i), ?_⟩
  intro a
  obtain ⟨v, hv⟩ := hz (fun i => a (σ.symm i))
  exact ⟨v, fun i => (hv (σ i)).trans (congrArg a (σ.symm_apply_apply i))⟩

/-- Identify the grid of order `2^L` with the corresponding torsion
subgroup of a larger grid. -/
def gridEquiv {L : ℕ} (h : L ≤ J) :
    ZMod (2 ^ L) ≃+ Witness.low (ZMod (2 ^ J)) L := by
  apply addEquivOfAddCyclicCardEq
  change Nat.card (ZMod (2 ^ L)) = Nat.card (nsmulAddMonoidHom (2 ^ L) : ZMod (2 ^ J) →+ _).ker
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.card_zmod,
    Nat.gcd_eq_right (pow_dvd_pow 2 h)]

def gridMap {L : ℕ} (h : L ≤ J) : ZMod (2 ^ L) →+ ZMod (2 ^ J) :=
  (Witness.low (ZMod (2 ^ J)) L).subtype.comp (gridEquiv h).toAddMonoidHom

lemma gridMap_injective {L : ℕ} (h : L ≤ J) : Function.Injective (gridMap h) :=
  fun _ _ he => (gridEquiv h).injective (Subtype.ext he)

/-- All padded quotient types embed into the original ambient product. -/
theorem model_embedding (r : Shape J k) :
    ∃ f : Model r →+ Ambient J k, Function.Injective f := by
  let h (i : Fin k) := Nat.le_of_lt_succ (r i).isLt
  let f : Model r →+ Ambient J k :=
    { toFun := fun x i => gridMap (h i) (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  exact ⟨f, fun _ _ he => funext fun i => gridMap_injective (h i) (congrFun he i)⟩

/-- Every subgroup occurs as the kernel of some endomorphism. -/
theorem kernel_surjective (J k : ℕ) :
    Function.Surjective (fun f : Ambient J k →+ Ambient J k => f.ker) := by
  intro P
  obtain ⟨r, f, _, hf⟩ := quotient_kernel P
  obtain ⟨g, hg⟩ := model_embedding r
  exact ⟨g.comp f, (AddMonoidHom.ker_comp_of_injective f g hg).trans hf⟩

/-- The unrestricted subgroup count needed at the first crossing. -/
theorem count_all (J k : ℕ) : Nat.card (AddSubgroup (Ambient J k)) ≤ 2 ^ (J * k * k) := by
  let : Finite (Ambient J k →+ Ambient J k) := finite_hom
  have h := (Nat.card_le_card_of_surjective _ (kernel_surjective J k)).trans count_hom
  rwa [card_ambient, ← pow_mul] at h

end DyadicSubgroups
