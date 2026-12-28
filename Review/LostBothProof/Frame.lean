module

public import Review.LostBothProof.Average
public import Review.LostBothProof.Double

@[expose] public section

/-!
# The points above a finite set under the folding map
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostBoth
open LostRandom LostFold LostOrbits

variable {r k : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}
  {L : Fin r → List (MvPolynomial (Fin r) ℝ)}

theorem complete (H : Good L k) {y : Fin r → ℝ} {x : (Fin r → Fin k) → Fin r → ℝ}
    (inj : Function.Injective x) (hx : ∀ σ i, MvPolynomial.eval (x σ) (full L i) = y i)
    {u : Fin r → ℝ} (hu : ∀ i, MvPolynomial.eval u (full L i) = y i) : ∃ σ, u = x σ := by
  by_contra! no
  have := fibre_card H (ι := Option (Fin r → Fin k)) (x := fun o => o.elim u x) (y := y) (by
      rintro (_ | σ) (_ | τ) h
      · rfl
      · exact absurd h (no τ)
      · exact absurd h.symm (no σ)
      · exact congrArg some (inj h)) (by
      rintro (_ | σ) l
      · exact hu l
      · exact hx σ l)
  simp at this

/-- One point of each orbit above the points y j. -/
theorem reps [Finite G] (hr : 1 ≤ r) (hk : Nat.card G = k) (H : Good L k)
    (inv : ∀ i, isInvariant G (full L i)) {J : Type} [Fintype J] {y : J → Fin r → ℝ}
    (iy : Function.Injective y) {x : J → (Fin r → Fin k) → Fin r → ℝ}
    (inj : ∀ j, Function.Injective (x j))
    (hx : ∀ j σ i, MvPolynomial.eval (x j σ) (full L i) = y j i)
    (free : ∀ j σ, ∀ g ∈ G, g (x j σ) = x j σ → g = 1) :
    ∃ z : Fin (k^(r-1) * Fintype.card J) → Fin r → ℝ, (∀ i, ∃ j σ, z i = x j σ) ∧
      (∀ j σ, ∃ i, ∃ g ∈ G, x j σ = g (z i)) ∧
      ∀ i i', ∀ g ∈ G, ∀ g' ∈ G, g (z i) = g' (z i') → i = i' ∧ g = g' := by
  let T := J × (Fin r → Fin k)
  let X (t : T) : Fin r → ℝ := x t.1 t.2
  have iX : Function.Injective X := by
    rintro ⟨j, σ⟩ ⟨j', σ'⟩ h
    have e : j = j' := iy (funext fun i => by rw [← hx j σ, ← hx j' σ']; exact congrArg (fun u => MvPolynomial.eval u (full L i)) h)
    subst e
    exact congrArg _ (inj j h)
  have act (t : T) (g) (hg : g ∈ G) : ∃ t', g (X t) = X t' := by
    obtain ⟨σ, hσ⟩ := complete H (inj t.1) (hx t.1) (u := g (X t)) fun i => by
      rw [inv i g hg]; exact hx t.1 t.2 i
    exact ⟨(t.1, σ), hσ⟩
  let s : Setoid T :=
    { r := fun a b => ∃ g ∈ G, g (X a) = X b
      iseqv :=
        { refl := fun _ => ⟨1, G.one_mem, rfl⟩
          symm := fun ⟨g, hg, h⟩ => ⟨g⁻¹, G.inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩
          trans := fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ =>
            ⟨g' * g, G.mul_mem hg' hg, by rw [← h', ← h]; rfl⟩ } }
  let I := Quotient s
  let Z (i : I) : Fin r → ℝ := X i.out
  have dis (i i' : I) (g) (hg : g ∈ G) (g') (hg' : g' ∈ G) (h : g (Z i) = g' (Z i')) : i = i' ∧ g = g' := by
    have h2 : (g'⁻¹ * g) (Z i) = Z i' := by
      change g'⁻¹ (g (Z i)) = _
      rw [h]; exact g'.symm_apply_apply _
    have e : i = i' := by
      rw [← Quotient.out_eq i, ← Quotient.out_eq i']
      exact Quotient.sound ⟨g'⁻¹ * g, G.mul_mem (G.inv_mem hg') hg, h2⟩
    subst e
    refine ⟨rfl, ?_⟩
    have := free _ _ _ (G.mul_mem (G.inv_mem hg') hg) h2
    exact (inv_mul_eq_one.mp this).symm
  have cover (t : T) : ∃ i, ∃ g ∈ G, X t = g (Z i) := by
    obtain ⟨g, hg, h⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s t))
    exact ⟨Quotient.mk s t, g, hg, h.symm⟩
  choose m hm using fun p : I × G => act p.1.out p.2.1 p.2.2
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨i, g⟩ ⟨i', g'⟩ h
      have h1 := (hm (i, g)).trans ((congrArg X h).trans (hm (i', g')).symm)
      obtain ⟨rfl, e⟩ := dis i i' g.1 g.2 g'.1 g'.2 h1
      exact congrArg _ (Subtype.ext e)
    · intro t
      obtain ⟨i, g, hg, h⟩ := cover t
      exact ⟨(i, ⟨g, hg⟩), iX ((hm (i, ⟨g, hg⟩)).symm.trans h.symm)⟩
  have := Fintype.ofFinite G
  have k0 := H.pos
  have cI : Fintype.card I = k^(r-1) * Fintype.card J := by
    have := Fintype.card_of_bijective bij
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := G), hk, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at this
    refine Nat.eq_of_mul_eq_mul_right k0 ?_
    rw [this]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [Nat.add_sub_cancel, pow_succ]; ring
  let e : Fin (k^(r-1) * Fintype.card J) ≃ I := (Fintype.equivFinOfCardEq cI).symm
  refine ⟨fun i => Z (e i), fun i => ⟨_, _, rfl⟩, fun j σ => ?_, fun i i' g hg g' hg' h => ?_⟩
  · obtain ⟨i, g, hg, h⟩ := cover (j, σ)
    exact ⟨e.symm i, g, hg, by
      change x j σ = g (Z (e (e.symm i)))
      rw [e.apply_symm_apply]; exact h⟩
  · obtain ⟨h1, h2⟩ := dis _ _ g hg g' hg' h
    exact ⟨e.injective h1, h2⟩

/-- The folding map with one point of each orbit above finitely many points. -/
theorem frame [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ L : Fin r → List (MvPolynomial (Fin r) ℝ), Good L (Nat.card G) ∧ (∀ i, isInvariant G (full L i)) ∧
      (∃ c : Fin r → Fin (Nat.card G) → Fin r → ℝ, (∀ σ : Fin r → Fin (Nat.card G),
        (Matrix.det fun i => c i (σ i)) ≠ 0) ∧ L = lists c) ∧
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U.Nonempty ∧
      (∀ y ∈ U, ∃ x : (Fin r → Fin (Nat.card G)) → Fin r → ℝ, Function.Injective x ∧
        (∀ σ i, MvPolynomial.eval (x σ) (full L i) = y i) ∧ ∀ σ, x σ ∈ interior Ω) ∧
      ∀ (J : Type) [Fintype J] (y : J → Fin r → ℝ), Function.Injective y → (∀ j, y j ∈ U) →
        ∃ x : J → (Fin r → Fin (Nat.card G)) → Fin r → ℝ, (∀ j, Function.Injective (x j)) ∧
          (∀ j σ i, MvPolynomial.eval (x j σ) (full L i) = y j i) ∧
          (∀ j σ, (jacobian (full L) (x j σ)).det ≠ 0) ∧
          ∃ z : Fin ((Nat.card G)^(r-1) * Fintype.card J) → Fin r → ℝ, (∀ i, z i ∈ interior Ω) ∧
            (∀ i, ∃ j σ, z i = x j σ) ∧ (∀ j σ, ∃ i, ∃ g ∈ G, x j σ = g (z i)) ∧
            (∀ i, (jacobian (full L) (z i)).det ≠ 0) ∧
            ∀ i i', ∀ g ∈ G, ∀ g' ∈ G, g (z i) = g' (z i') → i = i' ∧ g = g' := by
  obtain ⟨c, dc, inv, U, oU, nU, hU⟩ := fold (G := G) h0
  have good := good_lists Nat.card_pos c dc
  refine ⟨lists c, good, inv, ⟨c, dc, rfl⟩, U, oU, nU, fun y hy => ?_, fun J _ y iy hy => ?_⟩
  · obtain ⟨x, h1, h2, h3, _⟩ := hU y hy
    exact ⟨x, h1, h2, h3⟩
  choose x inj hx inner free jac using fun j => hU (y j) (hy j)
  obtain ⟨z, h1, h2, h3⟩ := reps hr rfl good inv iy inj hx free
  refine ⟨x, inj, hx, jac, z, fun i => ?_, h1, h2, fun i => ?_, h3⟩
  · obtain ⟨j, σ, e⟩ := h1 i; rw [e]; exact inner j σ
  · obtain ⟨j, σ, e⟩ := h1 i; rw [e]; exact jac j σ

/-- An invariant polynomial that vanishes with its derivatives at u does so on the orbit. -/
theorem move_jet {f : Poly r} (hf : isInvariant G f) {u : Fin r → ℝ}
    (h0 : MvPolynomial.eval u f = 0) (h1 : ∀ i, MvPolynomial.eval u (MvPolynomial.pderiv i f) = 0)
    {g} (hg : g ∈ G) : MvPolynomial.eval (g u) f = 0 ∧
      ∀ i, MvPolynomial.eval (g u) (MvPolynomial.pderiv i f) = 0 := by
  refine ⟨by rw [hf g hg, h0], fun b => ?_⟩
  have e : after f g⁻¹ = f := MvPolynomial.funext fun x => by rw [after_eval, hf _ (G.inv_mem hg)]
  have := after_deriv f g⁻¹ (g u) b
  rw [e, show g⁻¹ (g u) = u from g.symm_apply_apply u] at this
  rw [this]
  exact Finset.sum_eq_zero fun i _ => by rw [h1, mul_zero]

/-- Zero values and derivatives above y give zero values and derivatives of the coefficients at y. -/
theorem descend (H : Good L k) {y : Fin r → ℝ} {x : (Fin r → Fin k) → Fin r → ℝ}
    (inj : Function.Injective x) (hx : ∀ σ i, MvPolynomial.eval (x σ) (full L i) = y i)
    (jac : ∀ σ, (jacobian (full L) (x σ)).det ≠ 0) (c : (Fin r → Fin k) → Poly r)
    (h0 : ∀ σ, MvPolynomial.eval (x σ) (∑ a, piece L a * MvPolynomial.aeval (full L) (c a)) = 0)
    (h1 : ∀ σ i, MvPolynomial.eval (x σ) (MvPolynomial.pderiv i
      (∑ a, piece L a * MvPolynomial.aeval (full L) (c a))) = 0) (a : Fin r → Fin k) :
    MvPolynomial.eval y (c a) = 0 ∧ ∀ i, MvPolynomial.eval y (MvPolynomial.pderiv i (c a)) = 0 := by
  have uB := table_unit H inj hx
  have kill (v : (Fin r → Fin k) → ℝ) (hv : table (k := k) L x *ᵥ v = 0) : v = 0 := by
    by_contra n
    exact uB.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, n, hv⟩)
  have z0 := kill (fun a => MvPolynomial.eval y (c a)) (funext fun σ => by
    have := h0 σ
    rw [expand_eval c (x σ) y (hx σ)] at this
    exact this)
  have e0 (a) : MvPolynomial.eval y (c a) = 0 := congrFun z0 a
  have yx (σ) : (fun i => MvPolynomial.eval (x σ) (full L i)) = y := funext (hx σ)
  let D (σ : Fin r → Fin k) (i : Fin r) : ℝ :=
    ∑ a, MvPolynomial.eval (x σ) (piece L a) * MvPolynomial.eval y (MvPolynomial.pderiv i (c a))
  have hD (σ) : D σ = 0 := by
    by_contra n
    refine jac σ (Matrix.exists_vecMul_eq_zero_iff.mp ⟨D σ, n, funext fun b => ?_⟩)
    have := h1 σ b
    simp only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, chain, comp_eval, yx, e0, mul_zero,
      zero_add] at this
    rw [Pi.zero_apply, ← this]
    simp only [Matrix.vecMul, dotProduct, D, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  refine ⟨e0 a, fun i => ?_⟩
  exact congrFun (kill (fun a => MvPolynomial.eval y (MvPolynomial.pderiv i (c a)))
    (funext fun σ => congrFun (hD σ) i)) a

/-- Orbits at which no invariant polynomial of degree at most k n except zero vanishes with its
first derivatives. -/
theorem low_points [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) {n c : ℕ}
    (dim : (n+c+r).choose r < (c+r).choose r + (r+1) * Fintype.card (Stair r (n+c))) :
    ∃ z : Fin ((Nat.card G)^(r-1) * Fintype.card (Stair r (n+c))) → Fin r → ℝ,
      ∀ f ∈ fixed G (Nat.card G * n), tip z f = 0 → f = 0 := by
  obtain ⟨L, good, inv, _, U, oU, nU, _, hU⟩ := frame (G := G) hr h0
  obtain ⟨y, iy, hy, only⟩ := only_zero dim oU nU
  obtain ⟨x, inj, hx, jac, z, _, _, cover, _, _⟩ := hU _ y iy hy
  refine ⟨z, fun f hf tz => ?_⟩
  obtain ⟨c, e, dc⟩ := expand good hf.1
  have at0 (j σ) : MvPolynomial.eval (x j σ) f = 0 ∧
      ∀ i, MvPolynomial.eval (x j σ) (MvPolynomial.pderiv i f) = 0 := by
    obtain ⟨i, g, hg, e⟩ := cover j σ
    rw [e]
    exact move_jet hf.2 (congrFun tz (i, none)) (fun l => congrFun tz (i, some l)) hg
  have c0 (a) : c a = 0 := by
    refine only (c a) ?_ (funext fun ⟨j, o⟩ => ?_)
    · rcases dc a with h | h
      · rw [h]; simp
      · exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h) good.pos
    · have := descend good (inj j) (hx j) (jac j) c (fun σ => by rw [← e]; exact (at0 j σ).1)
        (fun σ i => by rw [← e]; exact (at0 j σ).2 i) a
      cases o with
      | none => exact this.1
      | some i => exact this.2 i
  rw [e]
  exact Finset.sum_eq_zero fun a _ => by rw [c0, map_zero, mul_zero]

end FiniteMath.LostBoth
