module

public import Review.SymmCountSamplingProof.Closure
public import Review.SymmNamingProof.Index
public import Review.SymmRectProof.Local
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Large multiples in a finite `p`-group have few generators -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount Finset Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- The `p`-torsion counts generators. -/
theorem exists_generators (H : Type) [AddCommGroup H] [Finite H] (k : ℕ) (hk : ∀ x : H, p^k • x = 0) :
    ∃ s : Finset H, AddSubgroup.closure (s : Set H) = ⊤ ∧
      Nat.card (nsmulAddMonoidHom p : H →+ H).ker = p^s.card := by
  obtain ⟨W, _, _, _, q, h1, h2, h3⟩ := exists_model (p := p) H
  let b := finBasis (ZMod p) W
  choose u hu using fun i => h1 (b i)
  have inj : Function.Injective u := fun i j h => b.injective (by rw [← hu, ← hu, h])
  refine ⟨univ.image u, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    refine eq_top_of_sup (p := p) k hk _ (fun x => ?_) x
    have : q x ∈ Submodule.span (ZMod p) (Set.range b) := by rw [b.span_eq]; trivial
    have sub : ∀ w ∈ Submodule.span (ZMod p) (Set.range b),
        ∃ y ∈ AddSubgroup.closure ((univ.image u : Finset H) : Set H), q y = w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact ⟨u i, AddSubgroup.subset_closure (by simp), hu i⟩
      | zero => exact ⟨0, AddSubgroup.zero_mem _, map_zero q⟩
      | add a b _ _ ha hb =>
        obtain ⟨y, hy, rfl⟩ := ha
        obtain ⟨z, hz, rfl⟩ := hb
        exact ⟨y + z, AddSubgroup.add_mem _ hy hz, map_add q y z⟩
      | smul c a _ ha =>
        obtain ⟨y, hy, rfl⟩ := ha
        refine ⟨c.val • y, AddSubgroup.nsmul_mem _ hy _, ?_⟩
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    obtain ⟨y, hy, hyq⟩ := sub _ this
    obtain ⟨z, hz⟩ := h2 (x - y) (by rw [map_sub, hyq, sub_self])
    exact ⟨y, hy, z, by rw [← hz]; abel⟩
  · rw [← h3, card_model (p := p) W, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem torsion_chain (V : Type) [AddCommGroup V] [Finite V] (l : ℕ) :
    ∀ i ≤ l+1, Nat.card (nsmulAddMonoidHom p : (nsmulAddMonoidHom (p^l) : V →+ V).range →+
      (nsmulAddMonoidHom (p^l) : V →+ V).range).ker ^ i *
        Nat.card (nsmulAddMonoidHom (p^i) : V →+ V).range ≤ Nat.card V := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [pow_zero, one_mul]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  | succ i ih =>
    intro hi
    refine le_trans ?_ (ih (by omega))
    rw [pow_succ, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    let A := (nsmulAddMonoidHom (p^i) : V →+ V).range
    let f : A →+ V := (nsmulAddMonoidHom p : V →+ V).comp A.subtype
    have h1 : Nat.card f.ker * Nat.card f.range = Nat.card A := by
      rw [← AddSubgroup.index_ker]; exact AddSubgroup.card_mul_index _
    change _ ≤ Nat.card A
    rw [← h1]
    refine Nat.mul_le_mul ?_ (le_of_eq ?_)
    · refine Nat.card_le_card_of_injective (fun x => (⟨⟨x.1.1, ?_⟩, ?_⟩ : f.ker)) ?_
      · obtain ⟨y, hy⟩ := x.1.2
        refine ⟨p^(l-i) • y, ?_⟩
        rw [← hy]
        change p^i • p^(l-i) • y = p^l • y
        rw [smul_smul, ← pow_add]; congr 2; omega
      · exact congrArg Subtype.val x.2
      · intro a b hab
        exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) hab))
    · have : (nsmulAddMonoidHom (p^(i+1)) : V →+ V).range = f.range := by
        ext z; constructor
        · rintro ⟨y, rfl⟩
          refine ⟨⟨p^i • y, y, rfl⟩, ?_⟩
          change p • p^i • y = p^(i+1) • y
          rw [smul_smul, pow_succ']
        · rintro ⟨⟨_, y, rfl⟩, rfl⟩
          refine ⟨y, ?_⟩
          change p^(i+1) • y = p • p^i • y
          rw [smul_smul, pow_succ']
      rw [this]

/-- `p^l V` has at most `v/(l+1)` generators if `|V|` divides `n p^v` with `n` prime to `p`. -/
theorem multiples_generators (V : Type) [AddCommGroup V] [Finite V] (v l : ℕ)
    (hv : Nat.card V ≤ p^v) (k : ℕ) (hk : ∀ x : V, p^k • x = 0) :
    ∃ s : Finset (nsmulAddMonoidHom (p^l) : V →+ V).range, AddSubgroup.closure (SetLike.coe s) = ⊤ ∧
      s.card * (l+1) ≤ v := by
  obtain ⟨s, h1, h2⟩ := exists_generators (p := p) (nsmulAddMonoidHom (p^l) : V →+ V).range k
    (fun x => Subtype.ext (hk x.1))
  refine ⟨s, h1, ?_⟩
  have := torsion_chain (p := p) V l (l+1) le_rfl
  rw [h2, ← pow_mul] at this
  refine (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 (le_trans ?_ (this.trans hv))
  exact Nat.le_mul_of_pos_right _ Nat.card_pos

variable {s : ℕ}

/-- The rational solution of `U z = y`. -/
def sol (U : Matrix (Fin s) (Fin s) ℤ) (y : Fin s → ℤ) : Fin s → ℚ :=
  (U.map (Int.cast : ℤ → ℚ))⁻¹.mulVec (fun i => (y i : ℚ))

theorem sol_add (U : Matrix (Fin s) (Fin s) ℤ) (y z : Fin s → ℤ) :
    sol U (y+z) = sol U y + sol U z := by
  unfold sol
  rw [← Matrix.mulVec_add]; congr 1; ext i; simp

def solHom (U : Matrix (Fin s) (Fin s) ℤ) : (Fin s → ℤ) →+ (Fin s → ℚ) :=
  AddMonoidHom.mk' (sol U) (sol_add U)

theorem det_map (U : Matrix (Fin s) (Fin s) ℤ) :
    (U.map (Int.cast : ℤ → ℚ)).det = U.det := ((Int.castRingHom ℚ).map_det U).symm

theorem sol_mulVec (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (z : Fin s → ℤ) :
    sol U (U.mulVec z) = fun i => (z i : ℚ) := by
  have h : (fun i => ((U.mulVec z) i : ℚ)) = (U.map (Int.cast : ℤ → ℚ)).mulVec (fun i => (z i : ℚ)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  unfold sol
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by
    rw [det_map]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hU)), Matrix.one_mulVec]

/-- The vectors with a solution integral at `p`. -/
def good (p : ℕ) [Fact p.Prime] (U : Matrix (Fin s) (Fin s) ℤ) : AddSubgroup (Fin s → ℤ) where
  carrier := {y | ∀ i, sol U y i ∈ loc p}
  add_mem' := fun {a b} ha hb i => by rw [sol_add]; exact (loc p).add_mem (ha i) (hb i)
  zero_mem' := fun i => by
    have : sol U 0 = 0 := map_zero (solHom U)
    rw [this]; exact (loc p).zero_mem
  neg_mem' := fun {a} ha i => by
    have : sol U (-a) = - sol U a := map_neg (solHom U) a
    rw [this]; exact (loc p).neg_mem (ha i)

theorem good_index (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) :
    (good p U).index ∣ U.det.natAbs := by
  rw [← SymmNaming.index_cols U hU]
  refine AddSubgroup.index_dvd_of_le ?_
  have : (Submodule.span ℤ (Set.range fun k i => U i k)) ≤ (good p U).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩ i
    have : (fun i => U i k) = U.mulVec (Pi.single k 1) := by ext i; simp
    have h2 := congrFun ((congrArg (sol U) this).trans (sol_mulVec U hU _)) i
    change Local p (sol U (fun i => U i k) i)
    rw [h2]; exact int_loc _
  exact this

/-- The quotient by these vectors is a `p`-group with at most `p^v` elements. -/
theorem good_quotient (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (v : ℕ) (n : ℤ)
    (hn : ¬ (p:ℤ) ∣ n) (hv : U.det = p^v * n) :
    Finite ((Fin s → ℤ) ⧸ good p U) ∧ (∀ x : (Fin s → ℤ) ⧸ good p U, p^v • x = 0) ∧
      Nat.card ((Fin s → ℤ) ⧸ good p U) ≤ p^v := by
  have hi := good_index (p := p) U hU
  have h0 : (good p U).index ≠ 0 := fun h => by
    rw [h, zero_dvd_iff, Int.natAbs_eq_zero] at hi; exact hU hi
  have : (good p U).FiniteIndex := ⟨h0⟩
  have hfin : Finite ((Fin s → ℤ) ⧸ good p U) := AddSubgroup.finite_quotient_of_finiteIndex
  have hk : ∀ x : (Fin s → ℤ) ⧸ good p U, p^v • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [← map_nsmul]
    refine (QuotientAddGroup.eq_zero_iff _).2 fun i => local_unit hn ?_
    have e : sol U (p^v • y) = (p^v : ℕ) • sol U y := map_nsmul (solHom U) _ _
    rw [e]
    have : (n:ℚ) * ((p^v : ℕ) • sol U y) i = ((U.adjugate.mulVec y) i : ℤ) := by
      have d0 : (U.det : ℚ) ≠ 0 := by exact_mod_cast hU
      have e2 : (U.det : ℚ) • sol U y = fun i => ((U.adjugate.mulVec y i : ℤ) : ℚ) := by
        have : (U.map (Int.cast : ℤ → ℚ)).adjugate = U.adjugate.map (Int.cast : ℤ → ℚ) :=
          ((Int.castRingHom ℚ).map_adjugate U).symm
        unfold sol
        rw [Matrix.inv_def, det_map, Ring.inverse_eq_inv', Matrix.smul_mulVec, smul_smul,
          mul_inv_cancel₀ d0, one_smul, this]
        ext i; simp [Matrix.mulVec, dotProduct]
      have := congrFun e2 i
      rw [← this, hv]
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
    rw [this]; exact int_loc _
  refine ⟨hfin, hk, ?_⟩
  have hpg : IsPGroup p (Multiplicative ((Fin s → ℤ) ⧸ good p U)) := fun x => ⟨v, hk x.toAdd⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hpg
  have hm' : Nat.card ((Fin s → ℤ) ⧸ good p U) = p^m := hm
  rw [hm']
  refine Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_
  have h1 : p^m ∣ U.det.natAbs := by rw [← hm']; exact hi
  rw [hv, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
  have hc : Nat.Coprime (p^m) n.natAbs := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 fun h => hn (Int.natCast_dvd.2 h))
  exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).1 (hc.dvd_of_dvd_mul_right h1)

end FiniteMath.SymmRect
