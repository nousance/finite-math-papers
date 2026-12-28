module

public import Review.LostTypesProof.Words
public import FiniteMath.LostCycle.Fourier

@[expose] public section

/-!
# Invariants of a rotated and reflected ring of vectors
-/

noncomputable section
open Finset
open scoped Classical
namespace LostTypes.Dihedral
open LostTypes.Words LostCycle
set_option linter.unusedSectionVars false

variable {k : ℕ} [NeZero k] {J : Type*}

/-- Turn the places by c, or reflect them. -/
def turned (c : ZMod k) : ZMod k × J → ZMod k × J := fun x => (x.1 + c, x.2)
def mirrored : ZMod k × J → ZMod k × J := fun x => (-x.1, x.2)

/-- The polynomial does not change when the places are turned or reflected. -/
def isInvariant {A : Type*} [CommSemiring A] (P : MvPolynomial (ZMod k × J) A) : Prop :=
  (∀ c, MvPolynomial.rename (turned c) P = P) ∧ MvPolynomial.rename mirrored P = P

/-- The Fourier coordinate a of the i-th entries. -/
def coord (v : ZMod k × J) : MvPolynomial (ZMod k × J) ℂ :=
  ∑ j : ZMod k, MvPolynomial.C (turn (j * v.1)) * MvPolynomial.X (j, v.2)

theorem coord_degree (v : ZMod k × J) : (coord v).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

theorem coord_turned (c : ZMod k) (v : ZMod k × J) :
    MvPolynomial.rename (turned c) (coord v) = MvPolynomial.C (turn (-(c * v.1))) * coord v := by
  simp only [coord, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight c)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 3
  ring

theorem coord_mirrored (v : ZMod k × J) :
    MvPolynomial.rename mirrored (coord v) = coord (mirrored v) := by
  simp only [coord, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mirrored]

/-- The product of Fourier coordinates. -/
def ev (M : Multiset (ZMod k × J)) : MvPolynomial (ZMod k × J) ℂ := (M.map coord).prod

theorem ev_turned (c : ZMod k) (M : Multiset (ZMod k × J)) :
    MvPolynomial.rename (turned c) (ev M) =
      MvPolynomial.C (turn (-(c * wt Prod.fst M))) * ev M := by
  induction M using Multiset.induction_on with
  | empty => simp [ev]
  | cons v M ih =>
    have e : ev (v ::ₘ M) = coord v * ev M := by simp [ev]
    rw [e, map_mul, ih, coord_turned, wt_cons, mul_add, neg_add, AddChar.map_add_eq_mul, map_mul]
    ring

theorem ev_mirrored (M : Multiset (ZMod k × J)) :
    MvPolynomial.rename mirrored (ev M) = ev (M.map mirrored) := by
  simp only [ev, map_multiset_prod, Multiset.map_map, Function.comp_def, coord_mirrored]

theorem ev_degree (M : Multiset (ZMod k × J)) : (ev M).totalDegree ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [ev]
  | cons v M ih =>
    have e : ev (v ::ₘ M) = coord v * ev M := by simp [ev]
    rw [e, Multiset.card_cons, add_comm]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (coord_degree v) ih)

/-- Every variable is a combination of Fourier coordinates. -/
theorem variable_eq (x : ZMod k × J) : (MvPolynomial.X x : MvPolynomial (ZMod k × J) ℂ) =
    ∑ a : ZMod k, MvPolynomial.C ((k:ℂ)⁻¹ * turn (a * (-x.1))) * coord (a, x.2) := by
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [coord, Finset.mul_sum]
  rw [Finset.sum_comm]
  have (j : ZMod k) : ∑ a : ZMod k, MvPolynomial.C ((k:ℂ)⁻¹ * turn (a * (-x.1))) *
      (MvPolynomial.C (turn (j * a)) * (MvPolynomial.X (j, x.2) : MvPolynomial (ZMod k × J) ℂ)) =
      if j = x.1 then MvPolynomial.X x else 0 := by
    have : ∀ a : ZMod k, MvPolynomial.C ((k:ℂ)⁻¹ * turn (a * (-x.1))) *
        (MvPolynomial.C (turn (j * a)) * (MvPolynomial.X (j, x.2) : MvPolynomial (ZMod k × J) ℂ)) =
        MvPolynomial.C ((k:ℂ)⁻¹ * turn (a * (j - x.1))) * MvPolynomial.X (j, x.2) := by
      intro a
      rw [← mul_assoc, ← map_mul, mul_assoc, ← AddChar.map_add_eq_mul]
      congr 4
      ring
    simp only [this]
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, sum_turn]
    by_cases h : j = x.1
    · subst h
      simp [hk]
    · simp [h, sub_eq_zero]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The products of Fourier coordinates span all polynomials. -/
theorem ev_span (P : MvPolynomial (ZMod k × J) ℂ) : P ∈ Submodule.span ℂ (Set.range (ev (J := J) (k := k))) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (MvPolynomial.C a : MvPolynomial (ZMod k × J) ℂ) = a • ev 0 := by
      simp [ev, MvPolynomial.smul_eq_C_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add P Q hP hQ => exact Submodule.add_mem _ hP hQ
  | mul_X P x hP =>
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨M, rfl⟩ := hP
      rw [variable_eq x, Finset.mul_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      have : ev M * (MvPolynomial.C ((k:ℂ)⁻¹ * turn (a * (-x.1))) * coord (a, x.2)) =
          ((k:ℂ)⁻¹ * turn (a * (-x.1))) • ev ((a, x.2) ::ₘ M) := by
        rw [MvPolynomial.smul_eq_C_mul]
        simp only [ev, Multiset.map_cons, Multiset.prod_cons]
        ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => simp
    | add P Q _ _ hP hQ => rw [add_mul]; exact Submodule.add_mem _ hP hQ
    | smul c P _ hP => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hP

/-- The complex invariants lie in every algebra that contains the symmetrised balanced products. -/
theorem complex_invariants (S : Subalgebra ℂ (MvPolynomial (ZMod k × J) ℂ))
    (small : ∀ M : Multiset (ZMod k × J), wt Prod.fst M = 0 → M.card ≤ k → sym coord mirrored M ∈ S)
    (P : MvPolynomial (ZMod k × J) ℂ) (hP : isInvariant P) : P ∈ S := by
  have all := all_sym (Prod.fst : ZMod k × J → ZMod k) coord mirrored
    (fun v => by simp [mirrored]) (fun v => rfl)
    (fun v h => by ext <;> simp [mirrored, h]) S small
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  let A : MvPolynomial (ZMod k × J) ℂ →ₗ[ℂ] MvPolynomial (ZMod k × J) ℂ :=
    ∑ c : ZMod k, (MvPolynomial.rename (turned c)).toLinearMap
  let L := A + (MvPolynomial.rename mirrored).toLinearMap ∘ₗ A
  have hA (Q) : A Q = ∑ c : ZMod k, MvPolynomial.rename (turned c) Q := by simp [A]
  have hL (Q) : L Q = A Q + MvPolynomial.rename mirrored (A Q) := rfl
  have onS : ∀ Q, L Q ∈ S := by
    intro Q
    have : Submodule.span ℂ (Set.range (ev (J := J) (k := k))) ≤ (Subalgebra.toSubmodule S).comap L := by
      rw [Submodule.span_le]
      rintro _ ⟨M, rfl⟩
      change L (ev M) ∈ S
      have e : A (ev M) = MvPolynomial.C (if wt Prod.fst M = 0 then (k:ℂ) else 0) * ev M := by
        rw [hA]
        simp only [ev_turned]
        rw [← Finset.sum_mul, ← map_sum]
        congr 2
        have := sum_turn (-(wt Prod.fst M))
        simp only [mul_neg, neg_eq_zero] at this
        exact this
      rw [hL, e]
      split_ifs with h
      · have := S.smul_mem (all _ M rfl h) (k:ℂ)
        convert this using 1
        rw [map_mul, MvPolynomial.rename_C, ev_mirrored, MvPolynomial.smul_eq_C_mul, sym]
        simp only [ev]
        ring
      · simp
    exact this (ev_span Q)
  have h1 : L P = (2*k:ℂ) • P := by
    rw [hL, hA]
    simp only [hP.1, Finset.sum_const, Finset.card_univ, ZMod.card, map_nsmul, hP.2]
    rw [← two_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  have := S.smul_mem (onS P) ((2*k:ℂ)⁻¹)
  rwa [h1, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hk), one_smul] at this

/-! ## Real and imaginary parts -/

variable {V : Type*}

def coef (g : ℂ → ℝ) (P : MvPolynomial V ℂ) : MvPolynomial V ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (g (P.coeff m))

theorem coeff_coef (g : ℂ → ℝ) (g0 : g 0 = 0) (P : MvPolynomial V ℂ) (m : V →₀ ℕ) :
    (coef g P).coeff m = g (P.coeff m) := by
  simp only [coef, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, g0]

theorem degree_coef (g : ℂ → ℝ) (P : MvPolynomial V ℂ) : (coef g P).totalDegree ≤ P.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)

/-- The complex polynomial U + iV. -/
def join (U W : MvPolynomial V ℝ) : MvPolynomial V ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) U + MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) W

theorem coeff_join (U W : MvPolynomial V ℝ) (m : V →₀ ℕ) :
    (join U W).coeff m = (U.coeff m : ℂ) + Complex.I * (W.coeff m : ℂ) := by
  simp [join, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]

theorem join_parts (P : MvPolynomial V ℂ) : join (coef Complex.re P) (coef Complex.im P) = P := by
  ext m
  rw [coeff_join, coeff_coef _ rfl, coeff_coef _ rfl, mul_comm]
  exact Complex.re_add_im _

theorem join_inj {U W U' W' : MvPolynomial V ℝ} (h : join U W = join U' W') : U = U' ∧ W = W' := by
  have (m : V →₀ ℕ) : U.coeff m = U'.coeff m ∧ W.coeff m = W'.coeff m := by
    have := congrArg (fun P => P.coeff m) h
    simp only [coeff_join] at this
    have h1 := congrArg Complex.re this
    have h2 := congrArg Complex.im this
    simp at h1 h2
    exact ⟨h1, h2⟩
  exact ⟨MvPolynomial.ext _ _ fun m => (this m).1, MvPolynomial.ext _ _ fun m => (this m).2⟩

theorem rename_join {V' : Type*} (f : V → V') (U W : MvPolynomial V ℝ) :
    MvPolynomial.rename f (join U W) = join (MvPolynomial.rename f U) (MvPolynomial.rename f W) := by
  simp [join, MvPolynomial.map_rename]

/-- The polynomials whose real and imaginary parts lie in A. -/
def complexified (A : Subalgebra ℝ (MvPolynomial V ℝ)) : Subalgebra ℂ (MvPolynomial V ℂ) where
  carrier := {P | ∃ U ∈ A, ∃ W ∈ A, P = join U W}
  mul_mem' := by
    rintro _ _ ⟨U, hU, W, hW, rfl⟩ ⟨U', hU', W', hW', rfl⟩
    refine ⟨U * U' - W * W', A.sub_mem (A.mul_mem hU hU') (A.mul_mem hW hW'),
      U * W' + W * U', A.add_mem (A.mul_mem hU hW') (A.mul_mem hW hU'), ?_⟩
    have : (MvPolynomial.C Complex.I * MvPolynomial.C Complex.I : MvPolynomial V ℂ) = -1 := by
      rw [← map_mul, Complex.I_mul_I]
      simp
    simp only [join, map_sub, map_add, map_mul]
    linear_combination (MvPolynomial.map (algebraMap ℝ ℂ) W * MvPolynomial.map (algebraMap ℝ ℂ) W') * this
  add_mem' := by
    rintro _ _ ⟨U, hU, W, hW, rfl⟩ ⟨U', hU', W', hW', rfl⟩
    exact ⟨U + U', A.add_mem hU hU', W + W', A.add_mem hW hW', by simp only [join, map_add]; ring⟩
  algebraMap_mem' := fun z => ⟨MvPolynomial.C z.re, A.algebraMap_mem _, MvPolynomial.C z.im,
    A.algebraMap_mem _, by
      simp only [join, MvPolynomial.map_C, MvPolynomial.algebraMap_eq, ← map_mul, ← map_add]
      congr 1
      rw [mul_comm]
      exact (Complex.re_add_im z).symm⟩

/-- The invariants are generated by those of degree at most k. -/
theorem generated (P : MvPolynomial (ZMod k × J) ℝ) (hP : isInvariant P) :
    P ∈ Algebra.adjoin ℝ {Q : MvPolynomial (ZMod k × J) ℝ | isInvariant Q ∧ Q.totalDegree ≤ k} := by
  set A := Algebra.adjoin ℝ {Q : MvPolynomial (ZMod k × J) ℝ | isInvariant Q ∧ Q.totalDegree ≤ k}
  have inv : isInvariant (join P 0) := by
    refine ⟨fun c => ?_, ?_⟩
    · rw [rename_join, hP.1, map_zero]
    · rw [rename_join, hP.2, map_zero]
  obtain ⟨U, hU, W, _, e⟩ := complex_invariants (complexified A) (fun M bal hM => by
    have deg : (sym coord mirrored M).totalDegree ≤ k := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((ev_degree M).trans hM) ?_)
      exact (ev_degree _).trans (by simpa using hM)
    have inv : isInvariant (sym coord mirrored M) := by
      have s : sym coord mirrored M = ev M + ev (M.map mirrored) := rfl
      have mm : (M.map mirrored).map mirrored = M := by
        simp [Multiset.map_map, Function.comp_def, mirrored]
      have mw : wt Prod.fst (M.map mirrored) = 0 := by
        have : wt Prod.fst (M.map mirrored) = - wt Prod.fst M := by
          simp only [wt, Multiset.map_map, Function.comp_def, mirrored]
          exact Multiset.sum_map_neg
        rw [this, bal, neg_zero]
      refine ⟨fun c => ?_, ?_⟩
      · rw [s, map_add, ev_turned, ev_turned, mw, bal]
        simp
      · rw [s, map_add, ev_mirrored, ev_mirrored, mm, add_comm]
    have parts (f : ZMod k × J → ZMod k × J)
        (h : MvPolynomial.rename f (sym coord mirrored M) = sym coord mirrored M) :=
      join_inj (by rw [← rename_join, join_parts, h] :
        join (MvPolynomial.rename f (coef Complex.re (sym coord mirrored M)))
          (MvPolynomial.rename f (coef Complex.im (sym coord mirrored M))) =
        join (coef Complex.re (sym coord mirrored M)) (coef Complex.im (sym coord mirrored M)))
    exact ⟨_, Algebra.subset_adjoin ⟨⟨fun c => (parts _ (inv.1 c)).1, (parts _ inv.2).1⟩,
        (degree_coef _ _).trans deg⟩,
      _, Algebra.subset_adjoin ⟨⟨fun c => (parts _ (inv.1 c)).2, (parts _ inv.2).2⟩,
        (degree_coef _ _).trans deg⟩, (join_parts _).symm⟩) (join P 0) inv
  rw [(join_inj e).1]
  exact hU

end LostTypes.Dihedral
