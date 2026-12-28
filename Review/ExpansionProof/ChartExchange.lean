module

public import Review.ExpansionProof.CoreHalf

@[expose] public section

/-!
# Exchanging a pivot and a free coordinate

A pivot with a nonzero coefficient can replace the corresponding free
coordinate. The formula for the other coefficients detects two opposite
diagonal directions. They would give a coefficient of magnitude two
after one exchange, and one half after a second exchange.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {s k : ℕ} {V : Space s} (P : Chart V k)
variable {p q : Fin s} {j l : Fin k}

/-- The coordinate `p` replaces `P.idx j`. The old coordinate acquires a
reciprocal coefficient, and all other columns follow by elimination. -/
theorem exchange (hp : p ∈ P.pivots) (hj : coeff (P.form p) j ≠ 0) :
    ∃ Q : Chart V k, Q.idx j = p ∧ (∀ i, i ≠ j → Q.idx i = P.idx i) ∧
      coeff (Q.form (P.idx j)) j = (coeff (P.form p) j)⁻¹ ∧
      ∀ (q : Fin s) (l : Fin k), l ≠ j → coeff (Q.form q) l =
        coeff (P.form q) l - coeff (P.form p) l / coeff (P.form p) j * coeff (P.form q) j := by
  let f := P.idx.trans (Equiv.swap (P.idx j) p).toEmbedding
  have fj : f j = p := Equiv.swap_apply_left _ _
  have fi (i : Fin k) (hi : i ≠ j) : f i = P.idx i :=
    Equiv.swap_apply_of_ne_of_ne (P.idx.injective.ne hi) (P.mem_pivots.mp hp i)
  let r : V →ₗ[ℝ] (Fin k → ℝ) := (LinearMap.funLeft ℝ ℝ f).domRestrict V
  have hinj : Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h (i) : x.val (f i) = 0 := congrFun hx i
    have hread : P.read x = P.read x j • Pi.single j (1 : ℝ) := by
      funext i
      by_cases hi : i = j
      · simp [hi]
      · rw [P.read_apply, ← fi i hi, h, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]
    have hz : P.form p (P.read x) = 0 := by
      rw [P.form_apply, LinearEquiv.symm_apply_apply, ← fj]
      exact h j
    rw [hread, map_smul, smul_eq_mul] at hz
    have hj' := (mul_eq_zero.mp hz).resolve_right hj
    apply P.read.injective
    rw [map_zero,hread,hj',zero_smul]
  have hbij : Bijective r := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank P.read.finrank_eq).mp hinj⟩
  let Q : Chart V k := ⟨f,LinearEquiv.ofBijective r hbij,fun _ _ => rfl⟩
  have hQ (x y : Fin k → ℝ) (hj' : P.form p x = y j) (hi : ∀ i, i ≠ j → x i = y i) :
      Q.read.symm y = P.read.symm x := by
    rw [LinearEquiv.symm_apply_eq]
    funext i
    rw [Q.read_apply]
    change y i = P.form (f i) x
    by_cases he : i = j
    · rw [he,fj,hj']
    · rw [fi i he,P.form_idx,hi i he]
  refine ⟨Q,fj,fi,?_,?_⟩
  · have he := hQ ((coeff (P.form p) j)⁻¹ • Pi.single j 1) (Pi.single j 1)
      (by rw [map_smul, smul_eq_mul, Pi.single_eq_same]; exact inv_mul_cancel₀ hj)
      (by intro i hi; simp [hi])
    rw [coeff, Q.form_apply, he, ← P.form_apply, P.form_idx]
    simp
  · intro q l hl
    let c := coeff (P.form p) l / coeff (P.form p) j
    have he := hQ (Pi.single l 1 - c • Pi.single j 1) (Pi.single l 1)
      (by
        rw [map_sub,map_smul,smul_eq_mul,Pi.single_eq_of_ne hl.symm,sub_eq_zero]
        exact (div_mul_cancel₀ _ hj).symm)
      (by intro i hi; simp [hi])
    rw [coeff, Q.form_apply, he, ← P.form_apply, map_sub, map_smul, smul_eq_mul]
    rfl

/-- Two shared inputs with opposite relative orientations force a forbidden
half-integer coefficient when both outputs become free coordinates. -/
theorem opposed_diagonal (hp : p ∈ P.pivots) (hj : coeff (P.form p) j ≠ 0)
    (hl : coeff (P.form p) l = 1 ∨ coeff (P.form p) l = -1) (hlj : l ≠ j)
    (e : Bool) (he : coeff (P.form q) j = sign e * coeff (P.form p) j)
    (hne : coeff (P.form q) l = -(sign e * coeff (P.form p) l)) :
    ∃ R : Chart V k, coeff (R.form (P.idx l)) l = 1/2 ∨
      coeff (R.form (P.idx l)) l = -1/2 := by
  obtain ⟨Q,-,hidx,-,hQ⟩ := P.exchange hp hj
  have hval : coeff (Q.form q) l = -2 * (sign e * coeff (P.form p) l) := by
    rw [hQ q l hlj,hne,he,mul_left_comm (_ / _) (sign e),div_mul_cancel₀ _ hj]
    ring
  have ht : coeff (Q.form q) l = 2 ∨ coeff (Q.form q) l = -2 := by
    rw [hval]
    rcases sign_cases e with h|h <;> rcases hl with g|g <;> norm_num [h,g]
  have hp' : q ∈ Q.pivots := Q.pivot_of_bad (j := l) (by
    rcases ht with h|h <;> norm_num [ternary,h])
  obtain ⟨R,-,-,hR,-⟩ := Q.exchange hp' (j := l) (by rcases ht with h|h <;> norm_num [h])
  refine ⟨R,?_⟩
  rw [← hidx l hlj,hR]
  rcases ht with h|h <;> norm_num [h]

/-- All shared inputs have one common relative orientation, even if
the two rows have different supports. -/
theorem aligned (hp : p ∈ P.pivots) (q : Fin s)
    (ht : ∀ (Q : Chart V k) i j, ternary (coeff (Q.form i) j)) :
    ∃ e : Bool, ∀ j, coeff (P.form p) j ≠ 0 → coeff (P.form q) j ≠ 0 →
      coeff (P.form q) j = sign e * coeff (P.form p) j := by
  by_cases hover : ∃ j, coeff (P.form p) j ≠ 0 ∧ coeff (P.form q) j ≠ 0
  · obtain ⟨j,hj,hj'⟩ := hover
    obtain ⟨e,he⟩ : ∃ e, coeff (P.form q) j = sign e * coeff (P.form p) j := by
      rcases (ht P p j).resolve_left hj with h|h <;>
        rcases (ht P q j).resolve_left hj' with g|g <;>
        norm_num [h,g,Bool.exists_bool,sign,FiniteMath.Review.ExpansionGeometry.sign]
    refine ⟨e,?_⟩
    intro l hl hl'
    by_cases hlj : l = j
    · exact hlj.symm ▸ he
    by_contra hne
    have ha := (ht P p l).resolve_left hl
    have hb := (ht P q l).resolve_left hl'
    have ho : coeff (P.form q) l = -(sign e * coeff (P.form p) l) := by
      rcases sign_cases e with h|h <;> rcases ha with g|g <;> rcases hb with u|u <;>
        norm_num [h,g,u] at hne <;> norm_num [h,g,u]
    obtain ⟨R,hR⟩ := P.opposed_diagonal hp hj ha hlj e he ho
    have ht' := ht R (P.idx l) l
    rcases hR with h|h <;> norm_num [ternary,h] at ht'
  · exact ⟨true,fun j hj hj' => (hover ⟨j,hj,hj'⟩).elim⟩

end FiniteMath.Boundary.Core.Chart
end
