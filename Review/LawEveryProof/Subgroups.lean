module

public import Review.LawEveryProof.Graphs
public import FiniteMath.Corank.Witness
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# Small coranks: counting subgroups

Finite abelian groups killed by `q^J` are products of cyclic groups `ZMod (q^r)`. This gives the two counts of
subgroups of `U = (ZMod (q^J))^k` that the section "Summing and deleting columns" uses: all subgroups, at most
`q^(J k^2)`, and the subgroups with `b` cyclic factors shorter than `J`, at most `(J+1)^k q^(k b J)`. Each subgroup
is the kernel of a map onto its quotient, and the quotient has at most `k` cyclic factors. This is Paper 1's count
with the prime `q` in place of `2`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset

variable {q : ℕ} [Fact q.Prime]

section Factors

variable {G I : Type*} [AddCommGroup G] {J L : ℕ}

/-- The elements killed by `q^L`; the paper writes `G[q^L]`. -/
def low (q : ℕ) (G : Type*) [AddCommGroup G] (L : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) (q ^ L)).ker

omit [Fact q.Prime] in
lemma mem_low {x : G} : x ∈ low q G L ↔ (q ^ L : ℕ) • x = 0 := by
  simp [low]

omit [Fact q.Prime] in
lemma killed_zmod (L : ℕ) (a : ZMod (q ^ L)) : (q ^ L : ℕ) • a = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit [Fact q.Prime] in
lemma low_mono (h : L ≤ J) : low q G L ≤ low q G J := by
  intro x hx
  rw [mem_low] at hx ⊢
  obtain ⟨a, ha⟩ := pow_dvd_pow q h
  rw [ha, mul_nsmul, hx, smul_zero]

/-- Cyclic decomposition of a group killed by `q^J`, with the trivial factors left out. -/
theorem prime_factors [Finite G] (killed : ∀ x : G, (q ^ J : ℕ) • x = 0) :
    ∃ (K : Type) (_ : Fintype K) (r : K → ℕ), (∀ i, 1 ≤ r i ∧ r i ≤ J) ∧
      Nonempty (G ≃+ ((i : K) → ZMod (q ^ r i))) := by
  classical
  obtain ⟨K, fi, n, hn, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let e := e₀.trans (DirectSum.addEquivProd _)
  have hdiv (i : K) : n i ∣ q ^ J := by
    have hi := congrArg (fun x => e x i) (killed (e.symm (Pi.single i 1)))
    simp only [map_nsmul, e.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
      map_zero, Pi.zero_apply, nsmul_one] at hi
    exact (ZMod.natCast_eq_zero_iff _ _).mp hi
  choose r hle hr using fun i => (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp (hdiv i)
  have pos (i : K) : 1 ≤ r i := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    have := hn i
    simp [hr i, he] at this
  refine ⟨K, fi, r, fun i => ⟨pos i, hle i⟩, ⟨?_⟩⟩
  exact e.trans (AddEquiv.piCongrRight (fun i => (ZMod.ringEquivCongr (hr i)).toAddEquiv))

omit [Fact q.Prime] in
lemma card_factors [Fintype I] (r : I → ℕ) (e : G ≃+ ((i : I) → ZMod (q ^ r i))) :
    Nat.card G = q ^ ∑ i, r i := by
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp_rw [Nat.card_zmod, Finset.prod_pow_eq_pow_sum]

lemma card_low [Fintype I] (r : I → ℕ) (e : G ≃+ ((i : I) → ZMod (q ^ r i)))
    (long : ∀ i, L ≤ r i) :
    Nat.card (low q G L) = (q ^ L) ^ Fintype.card I := by
  let f : low q G L ≃ ((i : I) → low q (ZMod (q ^ r i)) L) :=
    { toFun := fun x i => ⟨e x.val i, by
        rw [mem_low]
        have he := congrArg (fun x => e x i) (mem_low.mp x.property)
        simpa only [map_nsmul, Pi.smul_apply, map_zero, Pi.zero_apply] using he⟩
      invFun := fun x => ⟨e.symm (fun i => (x i).val), by
        rw [mem_low]
        apply e.injective
        rw [map_nsmul, e.apply_symm_apply, map_zero]
        exact funext fun i => mem_low.mp (x i).property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => funext fun i =>
        Subtype.ext (congrFun (e.apply_symm_apply (fun j => (x j).val)) i) }
  have card (i : I) : Nat.card (low q (ZMod (q ^ r i)) L) = q ^ L := by
    rw [low, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod,
      Nat.gcd_eq_right (pow_dvd_pow q (long i))]
  rw [Nat.card_congr f, Nat.card_pi]
  simp [card]

omit [Fact q.Prime] in
lemma card_low_subgroup {H : AddSubgroup G} (h : low q G L ≤ H) :
    Nat.card (low q H L) = Nat.card (low q G L) := by
  let f : low q H L ≃ low q G L :=
    { toFun := fun x => ⟨x.val.val, mem_low.mpr (congrArg Subtype.val (mem_low.mp x.property))⟩
      invFun := fun x => ⟨⟨x.val, h x.property⟩, mem_low.mpr (Subtype.ext (mem_low.mp x.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr f

omit [Fact q.Prime] in
lemma basis_killed [DecidableEq I] (r : I → ℕ) (e : G ≃+ ((i : I) → ZMod (q ^ r i)))
    {x : G} {i : I} (basis : e x = Pi.single i 1) : (q ^ r i : ℕ) • x = 0 := by
  apply e.injective
  rw [map_nsmul, basis, map_zero]
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.smul_apply, Pi.single_eq_same, killed_zmod, Pi.zero_apply]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, Pi.zero_apply]

/-- In `ZMod (q^J)` an element killed by a smaller power of `q` is `q` times an element. -/
lemma cyclic_root {d : ℕ} (hd : d < J) (x : ZMod (q ^ J)) (hx : (q ^ d : ℕ) • x = 0) :
    ∃ y : ZMod (q ^ J), q • y = x := by
  have hq := (Fact.out : q.Prime).pos
  have hdiv : q ^ J ∣ q ^ d * x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
  have hmul := (pow_dvd_pow q hd).trans hdiv
  rw [pow_succ] at hmul
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hq) hmul
  exact ⟨t, by rw [nsmul_eq_mul, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]⟩

lemma ambient_root {K : Type*} {d : ℕ} (hd : d < J) (x : K → ZMod (q ^ J)) (hx : (q ^ d : ℕ) • x = 0) :
    ∃ y : K → ZMod (q ^ J), q • y = x := by
  choose y hy using fun i => cyclic_root hd (x i) (congrFun hx i)
  exact ⟨y, funext hy⟩

omit [Fact q.Prime] in
/-- In diagonal coordinates, reduce the selected factors modulo `q^L`. -/
theorem diagonal_grid [Fintype I] {K : Type*} [DecidableEq K]
    (r : K → ℕ) (e : G ≃+ ((j : K) → ZMod (q ^ r j))) (idx : I ↪ K)
    (long : ∀ i, L ≤ r (idx i)) {u : I → G} (basis : ∀ i, e (u i) = Pi.single (idx i) 1) :
    Witness.Prescribes (ZMod (q ^ L)) u := by
  intro b
  let coord (i : I) (x : G) : ZMod (q ^ L) :=
    ZMod.castHom (pow_dvd_pow q (long i)) (ZMod (q ^ L)) (e x (idx i))
  let v : G →+ ZMod (q ^ L) :=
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

end Factors

section Count

variable {J k : ℕ} {A : Type*} [AddCommGroup A]

/-- A list of exponents, padded with zeros for trivial factors. -/
abbrev Shape (J k : ℕ) := Fin k → Fin (J + 1)

/-- The product of cyclic groups of a shape. -/
abbrev Model (q : ℕ) {J k : ℕ} (r : Shape J k) := (i : Fin k) → ZMod (q ^ (r i).val)

omit [Fact q.Prime] in
lemma finite_subgroups (N k : ℕ) [NeZero N] : Finite (AddSubgroup (Host N k)) :=
  Finite.of_injective (fun H => (H : Set (Host N k))) SetLike.coe_injective

omit [Fact q.Prime] in
/-- The images of the standard generators determine a homomorphism. -/
theorem generators_injective {N : ℕ} [NeZero N] :
    Function.Injective (fun f : Host N k →+ A => fun i => f (Pi.single i 1)) := by
  intro f g he
  apply AddMonoidHom.ext
  intro x
  refine Pi.single_induction (fun x => f x = g x) x (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro i m
    have hm : m.val • (1 : ZMod N) = m := by rw [nsmul_one, ZMod.natCast_zmod_val]
    have hi : f (Pi.single i 1) = g (Pi.single i 1) := congrFun he i
    rw [← hm, Pi.single_smul', map_nsmul, map_nsmul, hi]

omit [Fact q.Prime] in
lemma finite_hom {N : ℕ} [NeZero N] [Finite A] : Finite (Host N k →+ A) :=
  Finite.of_injective _ generators_injective

omit [Fact q.Prime] in
theorem count_hom {N : ℕ} [NeZero N] [Finite A] : Nat.card (Host N k →+ A) ≤ Nat.card A ^ k := by
  have h := Nat.card_le_card_of_injective _ (generators_injective (N := N) (k := k) (A := A))
  rwa [Nat.card_fun, Nat.card_fin] at h

/-- A quotient with `d` nontrivial cyclic factors gives `q^d` homomorphisms to `ZMod q`, so `d ≤ k`. -/
theorem quotient_rank {I : Type*} [Fintype I] (f : Host (q ^ J) k →+ A) (surj : Function.Surjective f)
    (r : I → ℕ) (e : A ≃+ ((i : I) → ZMod (q ^ r i))) (pos : ∀ i, 1 ≤ r i) :
    Fintype.card I ≤ k := by
  classical
  let u (i : I) := e.symm (Pi.single i 1)
  have hu : Witness.Prescribes (ZMod (q ^ 1)) u :=
    diagonal_grid r e (Function.Embedding.refl I) pos (fun _ => e.apply_symm_apply _)
  choose v hv using hu
  have inj : Function.Injective (fun b => (v b).comp f) := by
    intro a b he
    funext i
    obtain ⟨x, hx⟩ := surj (u i)
    have eq := DFunLike.congr_fun he x
    simpa only [AddMonoidHom.comp_apply, hx, hv] using eq
  let : Finite (Host (q ^ J) k →+ ZMod (q ^ 1)) := finite_hom
  have h := (Nat.card_le_card_of_injective _ inj).trans count_hom
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at h
  have h1 : 1 < q ^ 1 := by rw [pow_one]; exact (Fact.out : q.Prime).one_lt
  exact (Nat.pow_le_pow_iff_right h1).mp h

omit [Fact q.Prime] in
/-- Reindex the nontrivial factors and append trivial factors up to `k` factors. -/
private theorem pad {I : Type*} [Fintype I] (r : I → ℕ) (hr : ∀ i, r i ≤ J) (hlen : Fintype.card I ≤ k) :
    ∃ s : Shape J k, Nonempty (((i : I) → ZMod (q ^ r i)) ≃+ Model q s) := by
  let T := I ⊕ Fin (k - Fintype.card I)
  let d : T → ℕ := Sum.elim r (fun _ => 0)
  have hd (i : T) : d i ≤ J := by
    cases i with
    | inl i => exact hr i
    | inr _ => exact Nat.zero_le _
  let ext : ((i : I) → ZMod (q ^ r i)) ≃+ ((i : T) → ZMod (q ^ d i)) :=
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
  exact ⟨Equiv.piCongrLeft' (fun i => ZMod (q ^ d i)) σ, fun _ _ => rfl⟩

/-- Classify the quotient by its padded list of cyclic factors. -/
theorem quotient_model (P : AddSubgroup (Host (q ^ J) k)) :
    ∃ r : Shape J k, Nonempty ((Host (q ^ J) k ⧸ P) ≃+ Model q r) := by
  let f := QuotientAddGroup.mk' P
  have surj : Function.Surjective f := QuotientAddGroup.mk'_surjective P
  have killed (a : Host (q ^ J) k ⧸ P) : (q ^ J : ℕ) • a = 0 := by
    obtain ⟨x, rfl⟩ := surj a
    rw [← map_nsmul, show (q ^ J : ℕ) • x = 0 from funext fun i => killed_zmod J (x i), map_zero]
  obtain ⟨I, fi, r, hr, ⟨e⟩⟩ := prime_factors killed
  have rank := quotient_rank f surj r e (fun i => (hr i).1)
  obtain ⟨s, ⟨a⟩⟩ := pad r (fun i => (hr i).2) rank
  exact ⟨s, ⟨e.trans a⟩⟩

theorem quotient_kernel (P : AddSubgroup (Host (q ^ J) k)) :
    ∃ (r : Shape J k) (f : Host (q ^ J) k →+ Model q r), Nat.card (Model q r) = P.index ∧ f.ker = P := by
  obtain ⟨r, ⟨e⟩⟩ := quotient_model P
  refine ⟨r, e.toAddMonoidHom.comp (QuotientAddGroup.mk' P), ?_, ?_⟩
  · rw [P.index_eq_card, Nat.card_congr e.toEquiv]
  · rw [AddMonoidHom.ker_comp_of_injective _ _ e.injective, QuotientAddGroup.ker_mk']

omit [Fact q.Prime] in
lemma card_ambient (J k : ℕ) : Nat.card (Host (q ^ J) k) = q ^ (J * k) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]

/-- Encode a subgroup by the shape of its quotient and the images of the generators. -/
theorem count_index_le (J k n : ℕ) :
    Nat.card {P : AddSubgroup (Host (q ^ J) k) // P.index ≤ n} ≤ (J + 1) ^ k * n ^ k := by
  classical
  let S := {r : Shape J k // Nat.card (Model q r) ≤ n}
  let M (s : S) := Host (q ^ J) k →+ Model q s.val
  let : ∀ s, Finite (M s) := fun _ => finite_hom
  let ker (a : Σ s, M s) := a.2.ker
  have cover (P : {P : AddSubgroup (Host (q ^ J) k) // P.index ≤ n}) : ∃ a, ker a = P.val := by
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
    _ ≤ ∑ _s : S, n ^ k := Finset.sum_le_sum fun s _ => count_hom.trans (Nat.pow_le_pow_left s.property k)
    _ = Nat.card S * n ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ types

theorem count_bounded (D : ℕ) (p : AddSubgroup (Host (q ^ J) k) → Prop) (bound : ∀ P, p P → P.index ≤ q ^ D) :
    Nat.card {P // p P} ≤ (J + 1) ^ k * q ^ (k * D) := by
  let : Finite (AddSubgroup (Host (q ^ J) k)) := finite_subgroups _ k
  let incl := Subtype.impEmbedding p (fun P => P.index ≤ q ^ D) bound
  rw [mul_comm k D, pow_mul]
  exact (Nat.card_le_card_of_injective incl incl.injective).trans (count_index_le J k (q ^ D))

/-- The sum of the missing lengths of the cyclic factors is the exponent of the index. -/
lemma index_deficit {P : AddSubgroup (Host (q ^ J) k)} (r : Fin k → ℕ)
    (e : P ≃+ ((i : Fin k) → ZMod (q ^ r i))) (hr : ∀ i, r i ≤ J) :
    P.index = q ^ ∑ i, (J - r i) := by
  have sum : (∑ i, (J - r i)) + ∑ i, r i = J * k := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.sub_add_cancel (hr _), mul_comm]
  have card := P.index_mul_card
  rw [card_ambient, card_factors r e, ← sum, pow_add] at card
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Fact.out : q.Prime).pos) card

/-- A decomposition of `P` into `k` cyclic factors with exactly `b` lengths below `J`. -/
def HasDeficiency (q : ℕ) (b : ℕ) (P : AddSubgroup (Host (q ^ J) k)) : Prop :=
  ∃ r : Fin k → ℕ, (∀ i, r i ≤ J) ∧ Fintype.card {i // r i < J} = b ∧
    Nonempty (P ≃+ ((i : Fin k) → ZMod (q ^ r i)))

lemma HasDeficiency.index_le {P : AddSubgroup (Host (q ^ J) k)} {b : ℕ} (h : HasDeficiency q b P) :
    P.index ≤ q ^ (b * J) := by
  obtain ⟨r, hr, hb, ⟨e⟩⟩ := h
  rw [index_deficit r e hr, ← hb]
  exact Nat.pow_le_pow_right (Fact.out : q.Prime).pos (Witness.deficit_bound J r)

/-- A subgroup with `b` short factors has at least `q^(J k - b J)` elements. -/
lemma HasDeficiency.card_bound {P : AddSubgroup (Host (q ^ J) k)} {b : ℕ} (h : HasDeficiency q b P) :
    q ^ (J * k) ≤ q ^ (b * J) * Nat.card P := by
  rw [← card_ambient J k, ← P.index_mul_card]
  exact Nat.mul_le_mul_right _ h.index_le

/-- At most `(J+1)^k q^(k b J)` subgroups have `b` short factors. -/
theorem count_deficient (J k b : ℕ) :
    Nat.card {P : AddSubgroup (Host (q ^ J) k) // HasDeficiency q b P} ≤ (J + 1) ^ k * q ^ (k * b * J) := by
  rw [mul_assoc k b J]
  exact count_bounded _ _ (fun _ h => h.index_le)

/-- The grid `ZMod (q^L)` as the elements of `ZMod (q^J)` killed by `q^L`. -/
def gridEquiv {L : ℕ} (h : L ≤ J) : ZMod (q ^ L) ≃+ low q (ZMod (q ^ J)) L := by
  apply addEquivOfAddCyclicCardEq
  rw [low, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.card_zmod,
    Nat.gcd_eq_right (pow_dvd_pow q h)]

def gridMap {L : ℕ} (h : L ≤ J) : ZMod (q ^ L) →+ ZMod (q ^ J) :=
  (low q (ZMod (q ^ J)) L).subtype.comp (gridEquiv h).toAddMonoidHom

lemma gridMap_injective {L : ℕ} (h : L ≤ J) : Function.Injective (gridMap (q := q) h) :=
  fun _ _ he => (gridEquiv h).injective (Subtype.ext he)

/-- Every model embeds into the ambient group. -/
theorem model_embedding (r : Shape J k) : ∃ f : Model q r →+ Host (q ^ J) k, Function.Injective f := by
  let h (i : Fin k) := Nat.le_of_lt_succ (r i).isLt
  let f : Model q r →+ Host (q ^ J) k :=
    { toFun := fun x i => gridMap (h i) (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  exact ⟨f, fun _ _ he => funext fun i => gridMap_injective (h i) (congrFun he i)⟩

/-- Every subgroup is the kernel of an endomorphism. -/
theorem kernel_surjective (J k : ℕ) :
    Function.Surjective (fun f : Host (q ^ J) k →+ Host (q ^ J) k => f.ker) := by
  intro P
  obtain ⟨r, f, _, hf⟩ := quotient_kernel P
  obtain ⟨g, hg⟩ := model_embedding (q := q) r
  exact ⟨g.comp f, (AddMonoidHom.ker_comp_of_injective f g hg).trans hf⟩

/-- There are at most `q^(J k^2)` subgroups. -/
theorem count_all (J k : ℕ) : Nat.card (AddSubgroup (Host (q ^ J) k)) ≤ q ^ (J * k * k) := by
  let : Finite (Host (q ^ J) k →+ Host (q ^ J) k) := finite_hom
  have h := (Nat.card_le_card_of_surjective _ (kernel_surjective (q := q) J k)).trans count_hom
  rwa [card_ambient, ← pow_mul] at h

end Count

end FiniteMath.LawEvery.Small
