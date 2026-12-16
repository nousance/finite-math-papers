module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section

/-!
# Index-two steps and simultaneous dyadic witnesses

Sections 3–4 of the dyadic argument. The ambient group can be the graph itself,
or its isomorphic pivot projection with the forbidden set transported along it.
The forbidden set and the antitone row probability are parameters.
-/

noncomputable section
namespace Witness

variable {G I : Type*} [AddCommGroup G]

/-- The two cosets obtained by adjoining a half of an element of `H`. -/
def adjoinHalf (H : AddSubgroup G) (y : G) (h : 2 • y ∈ H) : AddSubgroup G where
  carrier := {x | x ∈ H ∨ x - y ∈ H}
  zero_mem' := Or.inl H.zero_mem
  add_mem' := by
    intro x z hx hz
    rcases hx with hx | hx <;> rcases hz with hz | hz
    · exact Or.inl (H.add_mem hx hz)
    · right
      rw [add_sub_assoc]
      exact H.add_mem hx hz
    · right
      rw [add_comm, add_sub_assoc]
      exact H.add_mem hz hx
    · left
      rw [show x + z = (x - y) + (z - y) + 2 • y by abel]
      exact H.add_mem (H.add_mem hx hz) h
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (H.neg_mem hx)
    · right
      rw [show -x - y = -(x - y) - 2 • y by abel]
      exact H.sub_mem (H.neg_mem hx) h

variable {H : AddSubgroup G} {y : G}

lemma le_adjoinHalf (h : 2 • y ∈ H) : H ≤ adjoinHalf H y h :=
  fun _ hx => Or.inl hx

lemma mem_adjoinHalf (h : 2 • y ∈ H) : y ∈ adjoinHalf H y h :=
  Or.inr (by rw [sub_self]; exact H.zero_mem)

theorem card_adjoinHalf (hy : y ∉ H) (h : 2 • y ∈ H) :
    Nat.card (adjoinHalf H y h) = 2 * Nat.card H := by
  let f : Bool × H → adjoinHalf H y h
    | (false, x) => ⟨x, Or.inl x.property⟩
    | (true, x) => ⟨x.val + y, Or.inr (by simp)⟩
  have separate (x z : H) (he : x.val = z.val + y) : False := by
    apply hy
    have hx := x.property
    rw [he] at hx
    simpa using H.sub_mem hx z.property
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨b,x⟩ ⟨c,z⟩ he
      have eq := congrArg Subtype.val he
      cases b <;> cases c
      · exact Prod.ext rfl (Subtype.ext eq)
      · exact (separate x z eq).elim
      · exact (separate z x eq.symm).elim
      · exact Prod.ext rfl (Subtype.ext (add_right_cancel (b := y) eq))
    · rintro ⟨x, hx | hx⟩
      · exact ⟨(false, ⟨x, hx⟩), rfl⟩
      · exact ⟨(true, ⟨x - y, hx⟩), Subtype.ext (sub_add_cancel x y)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

private lemma exists_maximal [Finite G] (P : AddSubgroup G → Prop)
    (hne : ∃ H, P H) : ∃ H, Maximal P H := by
  let : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  exact {H | P H}.toFinite.exists_maximal hne

/-- A proper subgroup in a dyadic group admits a strict index-two extension. -/
lemma exists_half (dyadic : ∀ x : G, ∃ j : ℕ, (2 ^ j : ℕ) • x = 0)
    (proper : H ≠ ⊤) : ∃ y : G, y ∉ H ∧ 2 • y ∈ H := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt H.eq_top_iff'.mpr proper)
  obtain ⟨j, hj⟩ := dyadic x
  induction j generalizing x with
  | zero =>
    have he : x = 0 := by simpa using hj
    exact (hx (he ▸ H.zero_mem)).elim
  | succ j ih =>
    by_cases h : 2 • x ∈ H
    · exact ⟨x, hx, h⟩
    · rw [pow_succ, mul_nsmul'] at hj
      exact ih (2 • x) h hj

/-- The first crossing estimate only requires the row probability to be antitone.
Here `G` is any eligible graph for which the threshold is exceeded. -/
theorem first_crossing [Finite G] {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]
    (dyadic : ∀ x : G, ∃ j : ℕ, (2 ^ j : ℕ) • x = 0)
    (π : AddSubgroup G → R) (anti : Antitone π) (c : R)
    (start : π ⊥ ≤ c) (finish : c < (Nat.card (⊤ : AddSubgroup G) : R) * π ⊤) :
    ∃ P : AddSubgroup G, c < (Nat.card P : R) * π P ∧ (Nat.card P : R) * π P ≤ 2 * c := by
  obtain ⟨H, hH, hmax⟩ := exists_maximal (fun H : AddSubgroup G => (Nat.card H : R) * π H ≤ c)
    ⟨⊥, by simpa [AddSubgroup.card_bot] using start⟩
  have proper : H ≠ ⊤ := by
    intro he
    rw [he] at hH
    exact (not_le_of_gt finish) hH
  obtain ⟨y, hy, h⟩ := exists_half dyadic proper
  refine ⟨adjoinHalf H y h, lt_of_not_ge (fun hlo => hy ?_), ?_⟩
  · exact hmax hlo (le_adjoinHalf h) (mem_adjoinHalf h)
  · calc
      _ ≤ (Nat.card (adjoinHalf H y h) : R) * π H :=
        mul_le_mul_of_nonneg_left (anti (le_adjoinHalf h)) (Nat.cast_nonneg _)
      _ = 2 * ((Nat.card H : R) * π H) := by
        rw [card_adjoinHalf hy, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      _ ≤ 2 * c := by rw [two_mul, two_mul]; exact add_le_add hH hH

/-- Elements killed by `2^L`. -/
def low (G : Type*) [AddCommGroup G] (L : ℕ) : AddSubgroup G where
  carrier := {x | (2 ^ L : ℕ) • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x z hx hz
    exact (nsmul_add x z _).trans (by rw [hx, hz, add_zero])
  neg_mem' := by
    intro x hx
    exact (smul_neg _ x).trans (by rw [hx, neg_zero])

def Avoids (F : Set G) (H : AddSubgroup G) : Prop := ∀ x ∈ H, x ∉ F

variable {F : Set G} {L : ℕ}

/-- Starting at the low torsion gives a globally maximal avoiding subgroup. -/
theorem maximal_avoiding [Finite G] (safe : ∀ x : G, (2 ^ L : ℕ) • x = 0 → x ∉ F) :
    ∃ H : AddSubgroup G, low G L ≤ H ∧ Maximal (Avoids F) H := by
  obtain ⟨H, ⟨hL, ha⟩, hmax⟩ := exists_maximal
    (fun H : AddSubgroup G => low G L ≤ H ∧ Avoids F H) ⟨low G L, le_rfl, safe⟩
  exact ⟨H, hL, ha, fun _ hB hle => hmax ⟨hL.trans hle, hB⟩ hle⟩

/-- Maximality forces a forbidden vector in each new coset. -/
lemma forbidden_in_coset (hmax : Maximal (Avoids F) H) (hy : y ∉ H) (h : 2 • y ∈ H) :
    ∃ t : H, y + t.val ∈ F := by
  by_contra none
  apply hy
  apply hmax.2 (y := adjoinHalf H y h) _ (le_adjoinHalf h) (mem_adjoinHalf h)
  intro w hw bad
  rcases hw with hw | hw
  · exact hmax.1 w hw bad
  · exact none ⟨⟨w - y, hw⟩, by simpa using bad⟩

/-- Congruence in the subgroup, so that the entire error term is twice an
element of `H`. -/
def Congruent {P : Type*} [AddCommGroup P] (u z : I → P) : Prop :=
  ∀ i, ∃ t : P, z i = u i + 2 • t

theorem simultaneous (hmax : Maximal (Avoids F) H) (u : I → H) (y : I → G)
    (out : ∀ i, y i ∉ H) (half : ∀ i, 2 • y i = (u i).val) :
    ∃ (w : I → G) (z : I → H), (∀ i, w i ∈ F) ∧
      (∀ i, 2 • w i = (z i).val) ∧ Congruent u z := by
  have bad (i : I) := forbidden_in_coset hmax (out i) (by rw [half]; exact (u i).property)
  choose t ht using bad
  refine ⟨fun i => y i + (t i).val, fun i => u i + 2 • t i, ht, ?_, fun i => ⟨t i, rfl⟩⟩
  intro i
  simp only [nsmul_add, half, AddSubgroup.coe_add, AddSubgroup.coe_nsmul]

lemma count_witnesses [Finite I] [Finite G] (u : I → G) :
    Nat.card {z : I → G // Congruent u z} ≤ Nat.card G ^ Nat.card I := by
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

section Grids

variable {A T R : Type*} [AddCommGroup A] [AddCommGroup T] [CommSemiring R]
variable {u z : I → G}

/-- Evaluation on the indicated family maps onto the whole product grid. -/
def Prescribes (A : Type*) [AddCommGroup A] (u : I → G) : Prop :=
  ∀ b : I → A, ∃ v : G →+ A, ∀ i, v (u i) = b i

/-- Every prescribed tuple has exactly the same number of preimages. -/
theorem card_grid [Finite I] (hz : Prescribes A z) (b : I → A) :
    Nat.card {v : G →+ A // ∀ i, v (z i) = b i} * Nat.card A ^ Nat.card I =
      Nat.card (G →+ A) := by
  let E : (G →+ A) →+ (I → A) :=
    { toFun := fun v i => v (z i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have surj : Function.Surjective E := by
    intro x
    obtain ⟨v, hv⟩ := hz x
    exact ⟨v, funext hv⟩
  obtain ⟨a, rfl⟩ := surj b
  have he := E.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj, AddSubgroup.card_top,
    Nat.card_fun, ← Nat.card_congr (E.fiberEquivKer a)] at he
  simp_rw [← funext_iff]
  exact he

/-- Lift one binary digit at a time. Prescribing the current error on `u`
corrects that error on `z` modulo the next power of two. -/
theorem Prescribes.congruent (hu : Prescribes A u) (hz : Congruent u z)
    (killed : ∀ a : A, (2 ^ L : ℕ) • a = 0) : Prescribes A z := by
  intro b
  choose t ht using hz
  have lift (j : ℕ) : ∃ (v : G →+ A) (c : I → A),
      ∀ i, v (z i) = b i + (2 ^ j : ℕ) • c i := by
    induction j with
    | zero => exact ⟨0, -b, by simp⟩
    | succ j ih =>
      obtain ⟨v, c, hv⟩ := ih
      obtain ⟨w, hw⟩ := hu c
      refine ⟨v - (2 ^ j : ℕ) • w, fun i => -w (t i), ?_⟩
      intro i
      rw [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, hv, ht i, map_add,
        map_nsmul, hw, nsmul_add, pow_succ, mul_nsmul', smul_neg, smul_neg]
      abel
  obtain ⟨v, c, hv⟩ := lift L
  exact ⟨v, fun i => by rw [hv, killed, add_zero]⟩

lemma grid_killed (L : ℕ) (a : ZMod (2 ^ L)) : (2 ^ L : ℕ) • a = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- In diagonal coordinates, reduce just the selected factors modulo `2^L`.
The coordinate decomposition and lengths are hypotheses. -/
theorem diagonal_grid [Fintype I] {K : Type*} [DecidableEq K]
    (r : K → ℕ) (e : G ≃+ ((j : K) → ZMod (2 ^ r j))) (idx : I ↪ K)
    (long : ∀ i, L ≤ r (idx i)) (basis : ∀ i, e (u i) = Pi.single (idx i) 1) :
    Prescribes (ZMod (2 ^ L)) u := by
  intro b
  let coord (i : I) (x : G) : ZMod (2 ^ L) :=
    ZMod.castHom (pow_dvd_pow 2 (long i)) (ZMod (2 ^ L)) (e x (idx i))
  let v : G →+ ZMod (2 ^ L) :=
    { toFun := fun x => ∑ i, b i * coord i x
      map_zero' := by simp [coord]
      map_add' := by
        intro x y
        simp only [coord, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  refine ⟨v, fun i => ?_⟩
  change ∑ j, b j * coord j (u i) = b i
  rw [Fintype.sum_eq_single i]
  · simp only [coord, basis, Pi.single_eq_same, map_one, mul_one]
  · intro j hji
    simp [coord, basis, Pi.single_eq_of_ne (idx.injective.ne hji)]

/-- The zero-th binary digit already detects that the external half
of a generator cannot belong to the subgroup. -/
lemma half_outside {u : I → H} (hu : Prescribes (ZMod 2) u)
    (i : I) (half : 2 • y = (u i).val) : y ∉ H := by
  intro hy
  obtain ⟨v, hv⟩ := hu (fun _ => 1)
  have he : 2 • (⟨y, hy⟩ : H) = u i := Subtype.ext half
  have hzero : 2 • v ⟨y, hy⟩ = 0 := grid_killed 1 _
  rw [← map_nsmul, he, hv] at hzero
  exact one_ne_zero hzero

/-- Given the diagonal form of `H` and ambient halves of the selected
generators, maximality supplies simultaneous witnesses with full grid image. -/
theorem simultaneous_grid [Fintype I] {K : Type*} [DecidableEq K]
    (hmax : Maximal (Avoids F) H) (hL : 1 ≤ L)
    (r : K → ℕ) (e : H ≃+ ((j : K) → ZMod (2 ^ r j))) (idx : I ↪ K)
    (long : ∀ i, L ≤ r (idx i)) (u : I → H) (basis : ∀ i, e (u i) = Pi.single (idx i) 1)
    (y : I → G) (half : ∀ i, 2 • y i = (u i).val) :
    ∃ (w : I → G) (z : I → H), (∀ i, w i ∈ F) ∧ (∀ i, 2 • w i = (z i).val) ∧
      Congruent u z ∧ Prescribes (ZMod (2 ^ L)) z := by
  have hu : Prescribes (ZMod 2) u :=
    diagonal_grid r e idx (fun i => hL.trans (long i)) basis
  obtain ⟨w, z, bad, hd, hz⟩ :=
    simultaneous hmax u y (fun i => half_outside hu i (half i)) half
  exact ⟨w, z, bad, hd, hz, (diagonal_grid r e idx long basis).congruent hz (grid_killed L)⟩

variable [Fintype I] [Fintype A]

/-- Averaging the product over a uniform homomorphism is unchanged by
independently adding any uniform grid point at each of the witnesses.
The identity allows a general ambient target and includes the empty family. -/
theorem grid_average [Fintype (G →+ T)] (hz : Prescribes A z) (φ : A →+ T)
    (f : I → T → R) :
    (Fintype.card A ^ Fintype.card I) • (∑ v : G →+ T, ∏ i, f i (v (z i))) =
      ∑ v : G →+ T, ∏ i, ∑ a : A, f i (v (z i) + φ a) := by
  classical
  have shift (a : I → A) :
      (∑ v : G →+ T, ∏ i, f i (v (z i) + φ (a i))) =
      ∑ v : G →+ T, ∏ i, f i (v (z i)) := by
    obtain ⟨w, hw⟩ := hz a
    simpa only [Equiv.coe_addRight, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, hw]
      using Equiv.sum_comp (Equiv.addRight (φ.comp w)) (fun v : G →+ T => ∏ i, f i (v (z i)))
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  simp_rw [shift, Finset.sum_const, Finset.card_univ, Fintype.card_fun]

/-- The low-torsion draw gives an exact product of independent shifted grid
averages. Clearing the two denominators works over any commutative semiring. -/
theorem grid_independent [Fintype (G →+ A)] (hz : Prescribes A z) (φ : A →+ T)
    (t : I → T) (f : I → T → R) :
    (Fintype.card A ^ Fintype.card I) • (∑ v : G →+ A, ∏ i, f i (t i + φ (v (z i)))) =
      Fintype.card (G →+ A) • (∏ i, ∑ a : A, f i (t i + φ a)) := by
  rw [grid_average hz (AddMonoidHom.id A) (fun i a => f i (t i + φ a))]
  have shift (i : I) (b : A) :
      ∑ a : A, f i (t i + φ (b + a)) = ∑ a : A, f i (t i + φ a) :=
    Equiv.sum_comp (Equiv.addLeft b) (fun a => f i (t i + φ a))
  simp_rw [AddMonoidHom.id_apply, shift, Finset.sum_const, Finset.card_univ]

/-- Counting version of independence for arbitrary coordinate events.
The homomorphism into the ambient group need not be injective. -/
theorem count_shifted [Finite G] (hz : Prescribes A z) (φ : A →+ T)
    (t : I → T) (B : I → Set T) :
    (Fintype.card A ^ Fintype.card I) *
        Nat.card {v : G →+ A // ∀ i, t i + φ (v (z i)) ∈ B i} =
      Nat.card (G →+ A) * ∏ i, Nat.card {a : A // t i + φ a ∈ B i} := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (G →+ A) := Fintype.ofInjective (fun v => (v : G → A)) DFunLike.coe_injective
  have h := grid_independent hz φ t (fun i x => if x ∈ B i then (1 : ℕ) else 0)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Finset.prod_boole, Finset.mem_univ, forall_const, Nat.nsmul_eq_mul] using h

end Grids

section Decomposition

variable {J : ℕ}

lemma low_mono (h : L ≤ J) : low G L ≤ low G J := by
  intro x hx
  obtain ⟨a, ha⟩ := pow_dvd_pow 2 h
  change (2 ^ J : ℕ) • x = 0
  rw [ha, mul_nsmul, show (2 ^ L : ℕ) • x = 0 from hx, smul_zero]

/-- Cyclic decomposition with all trivial factors discarded. -/
theorem dyadic_factors [Finite G] (killed : ∀ x : G, (2 ^ J : ℕ) • x = 0) :
    ∃ (K : Type) (_ : Fintype K) (r : K → ℕ), (∀ i, 1 ≤ r i ∧ r i ≤ J) ∧
      Nonempty (G ≃+ ((i : K) → ZMod (2 ^ r i))) := by
  classical
  obtain ⟨K, fi, n, hn, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let e := e₀.trans (DirectSum.addEquivProd _)
  have hdiv (i : K) : n i ∣ 2 ^ J := by
    have hi := congrArg (fun x => e x i) (killed (e.symm (Pi.single i 1)))
    simp only [map_nsmul, e.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
      map_zero, Pi.zero_apply, nsmul_one] at hi
    exact (ZMod.natCast_eq_zero_iff _ _).mp hi
  choose r hle hr using fun i => (Nat.dvd_prime_pow Nat.prime_two).mp (hdiv i)
  have pos (i : K) : 1 ≤ r i := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    have := hn i
    simp [hr i, he] at this
  refine ⟨K, fi, r, fun i => ⟨pos i, hle i⟩, ⟨?_⟩⟩
  exact e.trans (AddEquiv.piCongrRight (fun i => (ZMod.ringEquivCongr (hr i)).toAddEquiv))

lemma card_factors [Fintype I] (r : I → ℕ) (e : G ≃+ ((i : I) → ZMod (2 ^ r i))) :
    Nat.card G = 2 ^ ∑ i, r i := by
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp_rw [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_pow_eq_pow_sum]

lemma card_low [Fintype I] (r : I → ℕ) (e : G ≃+ ((i : I) → ZMod (2 ^ r i)))
    (long : ∀ i, L ≤ r i) :
    Nat.card (low G L) = (2 ^ L) ^ Fintype.card I := by
  let f : low G L ≃ ((i : I) → low (ZMod (2 ^ r i)) L) :=
    { toFun := fun x i => ⟨e x.val i, by
        change (2 ^ L : ℕ) • e x.val i = 0
        have he := congrArg (fun x => e x i) (show (2 ^ L : ℕ) • x.val = 0 from x.property)
        simpa only [map_nsmul, Pi.smul_apply, map_zero, Pi.zero_apply] using he⟩
      invFun := fun x => ⟨e.symm (fun i => (x i).val), by
        change (2 ^ L : ℕ) • _ = 0
        apply e.injective
        rw [map_nsmul, e.apply_symm_apply, map_zero]
        exact funext fun i => (x i).property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => funext fun i =>
        Subtype.ext (congrFun (e.apply_symm_apply (fun j => (x j).val)) i) }
  have card (i : I) : Nat.card (low (ZMod (2 ^ r i)) L) = 2 ^ L := by
    change Nat.card (nsmulAddMonoidHom (2 ^ L) : ZMod (2 ^ r i) →+ _).ker = _
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card,
      Nat.gcd_eq_right (pow_dvd_pow 2 (long i))]
  rw [Nat.card_congr f, Nat.card_pi]
  simp [card]

lemma card_low_subgroup (h : low G L ≤ H) : Nat.card (low H L) = Nat.card (low G L) := by
  let f : low H L ≃ low G L :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val
        (show (2 ^ L : ℕ) • x.val = 0 from x.property)⟩
      invFun := fun x => ⟨⟨x.val, h x.property⟩, Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr f

lemma basis_killed [DecidableEq I] (r : I → ℕ) (e : G ≃+ ((i : I) → ZMod (2 ^ r i)))
    {x : G} {i : I} (basis : e x = Pi.single i 1) : (2 ^ r i : ℕ) • x = 0 := by
  apply e.injective
  rw [map_nsmul, basis, map_zero]
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.smul_apply, Pi.single_eq_same, grid_killed, Pi.zero_apply]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, Pi.zero_apply]

/-- In a cyclic ambient factor any element of lower order has an even
representative, hence a half in that factor. -/
lemma cyclic_half {d : ℕ} (hd : d < J) (x : ZMod (2 ^ J)) (hx : (2 ^ d : ℕ) • x = 0) :
    ∃ y : ZMod (2 ^ J), 2 • y = x := by
  have hdiv : 2 ^ J ∣ 2 ^ d * x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
  have hmul := (pow_dvd_pow 2 hd).trans hdiv
  rw [pow_succ] at hmul
  obtain ⟨q, hq⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos zero_lt_two) hmul
  exact ⟨q, by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩

variable {K : Type*}

lemma ambient_half {d : ℕ} (hd : d < J) (x : K → ZMod (2 ^ J)) (hx : (2 ^ d : ℕ) • x = 0) :
    ∃ y : K → ZMod (2 ^ J), 2 • y = x := by
  choose y hy using fun i => cyclic_half hd (x i) (congrFun hx i)
  exact ⟨y, funext hy⟩

variable [Fintype K] {P : AddSubgroup (K → ZMod (2 ^ J))}

/-- The deficit is supported on the deficient factors. -/
lemma deficit_bound (J : ℕ) (r : K → ℕ) :
    (∑ i, (J - r i)) ≤ Fintype.card {i // r i < J} * J := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => r i < J) (fun i => J - r i)]
  have hzero (i : {i // ¬r i < J}) : J - r i.val = 0 :=
    Nat.sub_eq_zero_of_le (le_of_not_gt i.property)
  simp only [hzero, Finset.sum_const_zero, add_zero]
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i : {i // r i < J} => J - r i.val) J (fun i _ => Nat.sub_le _ _)

lemma card_deficit (r : K → ℕ) (e : P ≃+ ((i : K) → ZMod (2 ^ r i)))
    (hr : ∀ i, r i ≤ J) :
    Nat.card P = 2 ^ (J * Fintype.card K - ∑ i, (J - r i)) := by
  have hs : (∑ i, (J - r i)) + ∑ i, r i = J * Fintype.card K := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.sub_add_cancel (hr _), mul_comm]
  rw [card_factors r e, ← hs, Nat.add_sub_cancel_left]

/-- The subgroup has as many nontrivial factors as the ambient group, by
counting elements killed by two. A shorter factor than `L` would have a half
inside the low torsion, contradicting primitivity of its generator. -/
theorem subgroup_factors (hL : 1 ≤ L) (hJ : L ≤ J) (incl : low _ L ≤ P) :
    ∃ r : K → ℕ, (∀ i, L ≤ r i ∧ r i ≤ J) ∧ Nonempty (P ≃+ ((i : K) → ZMod (2 ^ r i))) := by
  classical
  have killed (x : P) : (2 ^ J : ℕ) • x = 0 :=
    Subtype.ext (funext fun i => grid_killed J (x.val i))
  obtain ⟨I, fi, r, hr, ⟨e⟩⟩ := dyadic_factors killed
  have rank : Fintype.card I = Fintype.card K := by
    have ha := card_low r e (fun i => (hr i).1)
    have hb := card_low (fun _ : K => J) (AddEquiv.refl _) (fun _ => hL.trans hJ)
    have he := ha.symm.trans ((card_low_subgroup ((low_mono hL).trans incl)).trans hb)
    exact Nat.pow_right_injective (a := 2) le_rfl (by simpa only [pow_one] using he)
  let u (i : I) : P := e.symm (Pi.single i 1)
  have basis (i : I) : e (u i) = Pi.single i 1 := e.apply_symm_apply _
  have hu : Prescribes (ZMod 2) u :=
    diagonal_grid r e (Function.Embedding.refl I) (fun i => (hr i).1) basis
  have long (i : I) : L ≤ r i := by
    apply le_of_not_gt
    intro short
    have hx := basis_killed r e (basis i)
    obtain ⟨y, hy⟩ := ambient_half (short.trans_le hJ) (u i).val (congrArg Subtype.val hx)
    apply half_outside hu i hy
    apply incl
    apply low_mono short
    change (2 ^ (r i + 1) : ℕ) • y = 0
    rw [pow_succ, mul_nsmul', hy, ← AddSubgroup.coe_nsmul, hx, AddSubgroup.coe_zero]
  let σ := Fintype.equivOfCardEq rank
  refine ⟨fun i => r (σ.symm i), fun _ => ⟨long _, (hr _).2⟩, ⟨e.trans ?_⟩⟩
  exact ⟨Equiv.piCongrLeft' (fun i => ZMod (2 ^ r i)) σ, fun _ _ => rfl⟩

/-- The entire selection in the pivot group. Every deficient factor is used
at once, including when the index type of deficient factors is empty. -/
theorem maximal_grid [DecidableEq K] {F : Set (K → ZMod (2 ^ J))}
    (hL : 1 ≤ L) (hJ : L ≤ J) (safe : ∀ x, (2 ^ L : ℕ) • x = 0 → x ∉ F) :
    ∃ (P : AddSubgroup (K → ZMod (2 ^ J))) (r : K → ℕ)
      (e : P ≃+ ((i : K) → ZMod (2 ^ r i))),
      low _ L ≤ P ∧ Maximal (Avoids F) P ∧ (∀ i, L ≤ r i ∧ r i ≤ J) ∧
      Nat.card P = 2 ^ ∑ i, r i ∧
      ∃ (w : {i // r i < J} → K → ZMod (2 ^ J)) (z : {i // r i < J} → P),
        (∀ i, w i ∈ F) ∧ (∀ i, 2 • w i = (z i).val) ∧
        Congruent (fun i => e.symm (Pi.single i.val 1)) z ∧ Prescribes (ZMod (2 ^ L)) z := by
  obtain ⟨P, incl, hmax⟩ := maximal_avoiding safe
  obtain ⟨r, hr, ⟨e⟩⟩ := subgroup_factors hL hJ incl
  let idx := Function.Embedding.subtype (fun i => r i < J)
  let u (i : {i // r i < J}) : P := e.symm (Pi.single (idx i) 1)
  have basis (i) : e (u i) = Pi.single (idx i) 1 := e.apply_symm_apply _
  have half (i) := ambient_half i.property (u i).val
    (congrArg Subtype.val (basis_killed r e (basis i)))
  choose y hy using half
  exact ⟨P, r, e, incl, hmax, hr, card_factors r e,
    simultaneous_grid hmax hL r e idx (fun i => (hr (idx i)).1) u basis y hy⟩

end Decomposition
end Witness
