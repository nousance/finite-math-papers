module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Duality for graphs over finite groups of bounded exponent

For a group killed by `N`, composing a homomorphism to `ZMod N` with the
standard character identifies it with an ordinary complex character.
Consequently characters of the homomorphism group are exactly evaluations.
The dyadic argument uses `N = 2 ^ J`.
-/

noncomputable section
namespace DyadicDual
open Function

/-- The homomorphisms giving the nonpivot coordinates of a graph. -/
abbrev Dual (P : Type*) [AddCommGroup P] (N : ℕ) := P →+ ZMod N

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] {N : ℕ}

lemma killed (v : Dual P N) : N • v = 0 := by
  ext z
  rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddMonoidHom.zero_apply]

variable [NeZero N]

/-- Activate with `open scoped DyadicDual` when taking a uniform average. -/
scoped instance fintype [Finite P] : Fintype (Dual P N) :=
  Fintype.ofInjective (fun v : Dual P N ↦ ZMod.stdAddChar.compAddMonoidHom v)
    (AddChar.compAddMonoidHom_injective_right _ ZMod.injective_stdAddChar)

lemma exists_phase {x : ℂ} (hx : x ^ N = 1) :
    ∃ a : ZMod N, ZMod.stdAddChar a = x := by
  obtain ⟨a, ha⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar N
    (rootsOfUnity.mkOfPowEq x hx)
  exact ⟨a, congrArg (fun z : rootsOfUnity N ℂ ↦ (z.val : ℂ)) ha⟩

/-- The finite cyclic target captures every character when the exponent divides `N`. -/
def charEquiv (hP : ∀ z : P, N • z = 0) : Dual P N ≃+ AddChar P ℂ := by
  let f : Dual P N →+ AddChar P ℂ :=
    { toFun := fun v ↦ ZMod.stdAddChar.compAddMonoidHom v
      map_zero' := by ext; simp
      map_add' := fun v w ↦ by ext; simp [AddChar.map_add_eq_mul] }
  refine AddEquiv.ofBijective f
    ⟨AddChar.compAddMonoidHom_injective_right _ ZMod.injective_stdAddChar, ?_⟩
  intro χ
  choose v hv using fun z ↦ exists_phase (x := χ z) (N := N)
    (by rw [← AddChar.map_nsmul_eq_pow, hP, AddChar.map_zero_eq_one])
  let g : Dual P N :=
    { toFun := v
      map_zero' := ZMod.injective_stdAddChar (by rw [hv]; simp)
      map_add' := fun x y ↦ ZMod.injective_stdAddChar (by simp [hv, AddChar.map_add_eq_mul]) }
  exact ⟨g, DFunLike.ext _ _ hv⟩

@[simp] lemma charEquiv_apply (hP : ∀ z : P, N • z = 0) (v : Dual P N) (z : P) :
    charEquiv hP v z = ZMod.stdAddChar (v z) := rfl

/-- Evaluation at a point, followed by the standard character. -/
def eval : P →+ AddChar (Dual P N) ℂ where
  toFun z :=
    { toFun := fun v ↦ ZMod.stdAddChar (v z)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by simp [AddChar.map_add_eq_mul] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [AddChar.map_add_eq_mul]

@[simp] lemma eval_apply (z : P) (v : Dual P N) :
    eval z v = ZMod.stdAddChar (v z) := rfl

section Finite

variable [Finite P]

theorem card (hP : ∀ z : P, N • z = 0) : Nat.card (Dual P N) = Nat.card P := by
  let := Fintype.ofFinite P
  rw [Nat.card_congr (charEquiv hP).toEquiv, Nat.card_eq_fintype_card,
    AddChar.card_eq, Nat.card_eq_fintype_card]

/-- Evaluation gives the entire character group, with a unique point
corresponding to each character. -/
def evalEquiv (hP : ∀ z : P, N • z = 0) : P ≃+ AddChar (Dual P N) ℂ := by
  letI := Fintype.ofFinite P
  refine AddEquiv.ofBijective eval ?_
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨?_, by simpa only [Nat.card_eq_fintype_card] using (card hP).symm⟩
  intro x y h
  apply AddChar.doubleDualEmb_injective
  refine DFunLike.ext _ _ fun χ ↦ ?_
  obtain ⟨v, rfl⟩ := (charEquiv hP).surjective χ
  exact DFunLike.congr_fun h v

@[simp] lemma evalEquiv_apply (hP : ∀ z : P, N • z = 0) (z : P) (v : Dual P N) :
    evalEquiv hP z v = ZMod.stdAddChar (v z) := rfl

theorem exists_eval (hP : ∀ z : P, N • z = 0) (ψ : AddChar (Dual P N) ℂ) (hne : ψ ≠ 0) :
    ∃ z : P, z ≠ 0 ∧ ∀ v, ψ v = ZMod.stdAddChar (v z) := by
  obtain ⟨z, rfl⟩ := (evalEquiv hP).surjective ψ
  exact ⟨z, (evalEquiv hP).map_ne_zero_iff.mp hne, fun _ ↦ rfl⟩

end Finite

lemma fintype_card [Fintype P] [Fintype (Dual P N)] (hP : ∀ z : P, N • z = 0) :
    Fintype.card (Dual P N) = Fintype.card P := by
  simpa only [Nat.card_eq_fintype_card] using card hP

/-- Pulling a homomorphism back along a map of finite groups. -/
def pull (i : P →+ Q) : Dual Q N →+ Dual P N where
  toFun v := v.comp i
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero N] in
@[simp] lemma pull_apply (i : P →+ Q) (v : Dual Q N) (z : P) :
    pull i v z = v (i z) := rfl

omit [NeZero N] in
lemma killed_of_injective (i : P →+ Q) (hi : Injective i) (hQ : ∀ z : Q, N • z = 0) :
    ∀ z : P, N • z = 0 :=
  fun z ↦ hi (by rw [map_nsmul, hQ, map_zero])

/-- Every homomorphism on a subgroup extends. A nonzero coset modulo the
image of the pullback would give a nonzero evaluation annihilating that image. -/
theorem pull_surjective [Finite Q] (i : P →+ Q) (hi : Injective i)
    (hQ : ∀ z : Q, N • z = 0) : Surjective (pull (N := N) i) := by
  let : Finite P := Finite.of_injective i hi
  let f : Dual Q N →+ Dual P N := pull i
  let p := QuotientAddGroup.mk' f.range
  intro v
  by_contra hv
  have hp : p v ≠ 0 := fun h ↦ hv ((QuotientAddGroup.eq_zero_iff v).mp h)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hp
  obtain ⟨z, hz, he⟩ := exists_eval (killed_of_injective i hi hQ) (ψ.compAddMonoidHom p)
    (AddChar.ne_zero_iff.mpr ⟨v, hψ⟩)
  apply hz
  apply hi
  rw [map_zero]
  apply (evalEquiv hQ).injective
  rw [map_zero]
  refine AddChar.eq_zero_iff.mpr fun w ↦ ?_
  have hw : p (f w) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, rfl⟩
  exact (he (f w)).symm.trans (by rw [AddChar.compAddMonoidHom_apply, hw, AddChar.map_zero_eq_one])

section Subgroups

variable {H K : AddSubgroup P}

omit [NeZero N] in
/-- All pivot subgroups satisfy the exponent hypothesis. -/
lemma subgroup_killed {I : Type*} (H : AddSubgroup (I → ZMod N)) :
    ∀ z : H, N • z = 0 := by
  intro z
  apply Subtype.ext
  funext i
  change N • z.val i = (0 : ZMod N)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Restriction to the smaller pivot group. -/
def restrict (hHK : H ≤ K) : Dual K N →+ Dual H N :=
  pull (AddSubgroup.inclusion hHK)

omit [NeZero N] in
@[simp] lemma restrict_apply (hHK : H ≤ K) (v : Dual K N) (z : H) :
    restrict hHK v z = v (AddSubgroup.inclusion hHK z) := rfl

lemma inclusion_ne_zero (hHK : H ≤ K) {z : H} (hz : z ≠ 0) :
    AddSubgroup.inclusion hHK z ≠ 0 := by
  rw [← map_zero (AddSubgroup.inclusion hHK)]
  exact (AddSubgroup.inclusion_injective hHK).ne hz

lemma eval_restrict (hHK : H ≤ K) (z : H) (v : Dual K N) :
    eval z (restrict hHK v) = eval (AddSubgroup.inclusion hHK z) v := rfl

theorem restrict_surjective [Finite K] (hHK : H ≤ K) (hK : ∀ z : K, N • z = 0) :
    Surjective (restrict (N := N) hHK) :=
  pull_surjective _ (AddSubgroup.inclusion_injective hHK) hK

/-- A nontrivial character of the restricted graph is evaluation at
a nonzero point of the larger group that belongs to the smaller subgroup. -/
theorem exists_eval_restrict [Finite H] (hHK : H ≤ K) (hH : ∀ z : H, N • z = 0)
    (ψ : AddChar (Dual H N) ℂ) (hne : ψ ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ z.val ∈ H ∧ ∀ v : Dual K N, ψ (restrict hHK v) = ZMod.stdAddChar (v z) := by
  obtain ⟨z, hz, he⟩ := exists_eval hH ψ hne
  exact ⟨AddSubgroup.inclusion hHK z, inclusion_ne_zero hHK hz, z.property,
    fun v ↦ he (restrict hHK v)⟩

end Subgroups
end DyadicDual
