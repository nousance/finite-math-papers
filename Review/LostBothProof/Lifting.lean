module

public import Review.LostFoldProof.Count
public import Review.LostBothProof.Values
public import Review.LostBothProof.Average
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-!
# Composition and summation over the fibres of the folding map
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostFold
open LostOrbits

variable {r : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

/-- The properties of the folding map over the complex numbers, for given factors. -/
theorem over_complex [Finite G] (hr : 1 ≤ r) (c : Fin r → Fin (Nat.card G) → Fin r → ℝ)
    (dc : ∀ σ : Fin r → Fin (Nat.card G), (Matrix.det fun i => c i (σ i)) ≠ 0) {U : Set (Fin r → ℝ)}
    (H : ∀ y ∈ U, ∃ x : (Fin r → Fin (Nat.card G)) → Fin r → ℝ, Function.Injective x ∧
          (∀ σ i, MvPolynomial.eval (x σ) (lists c i).prod = y i) ∧
          (∀ σ, x σ ∈ interior Ω) ∧ (∀ σ, ∀ g ∈ G, g (x σ) = x σ → g = 1) ∧
          ∀ σ, (jacobian (fun i => (lists c i).prod) (x σ)).det ≠ 0) :
      (∀ i, (lists c i).prod.totalDegree = Nat.card G) ∧
      (∀ x : Fin r → ℂ, (∀ i, MvPolynomial.aeval x
        (MvPolynomial.homogeneousComponent (Nat.card G) (lists c i).prod) = 0) → x = 0) ∧
      ∀ y ∈ U,
        {x : Fin r → ℂ | ∀ i, MvPolynomial.aeval x (lists c i).prod = (y i : ℂ)}.ncard = Nat.card G ^ r ∧
        ∀ x : Fin r → ℂ, (∀ i, MvPolynomial.aeval x (lists c i).prod = (y i : ℂ)) →
          ∃ z : Fin r → ℝ, (∀ i, x i = z i) ∧ z ∈ interior Ω ∧ ∀ g ∈ G, g z = z → g = 1 := by
  let k := Nat.card G
  have k0 : 0 < k := Nat.card_pos
  let C (i : Fin r) (j : Fin k) (b : Fin r) : ℂ := (c i j b : ℂ)
  have dC (σ : Fin r → Fin k) : (Matrix.det fun i => C i (σ i)) ≠ 0 := by
    have : (Matrix.det fun i => C i (σ i)) = ((Matrix.det fun i => c i (σ i) : ℝ) : ℂ) := by
      have := RingHom.map_det Complex.ofRealHom (fun i => c i (σ i) : Mat r)
      exact this.symm
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (dc σ)
  have good := good_lists k0 C dC
  have eC (i) (x : Fin r → ℂ) : MvPolynomial.aeval x (lists c i).prod =
      MvPolynomial.eval x (lists C i).prod := by
    rw [lists_prod, lists, List.prod_ofFn, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [aff, C, dotProduct]
  have lead (x : Fin r → ℂ) (i) : MvPolynomial.aeval x
      (MvPolynomial.homogeneousComponent k (lists c i).prod) = ∏ j, C i j ⬝ᵥ x := by
    rw [leading, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [C, dotProduct]
  refine ⟨fun i => le_antisymm ?_ ?_, fun x hx => ?_, fun y hy => ?_⟩
  · change (lists c i).prod.totalDegree ≤ k
    rw [lists, List.prod_ofFn]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    exact (Finset.sum_le_sum fun j _ => aff_degree _).trans (by simp [k])
  · by_contra lt
    have z := MvPolynomial.homogeneousComponent_eq_zero k (lists c i).prod (not_le.mp lt)
    rw [leading, Finset.prod_eq_zero_iff] at z
    obtain ⟨j, _, hj⟩ := z
    refine dc (fun _ => j) (Matrix.det_eq_zero_of_row_eq_zero i fun b => ?_)
    have := congrArg (MvPolynomial.eval (Pi.single b (1:ℝ))) hj
    simpa [Pi.single_apply] using this
  · choose σ _ hσ using fun i => Finset.prod_eq_zero_iff.mp ((lead x i).symm.trans (hx i))
    by_contra x0
    exact dC σ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, x0, funext hσ⟩)
  · obtain ⟨z, iz, ez, inz, free, _⟩ := H y hy
    let Z (σ : Fin r → Fin k) : Fin r → ℂ := fun b => (z σ b : ℂ)
    have iZ : Function.Injective Z := fun σ τ h => iz (funext fun b =>
      Complex.ofReal_injective (congrFun h b))
    have eZ (σ i) : MvPolynomial.aeval (Z σ) (lists c i).prod = (y i : ℂ) := by
      rw [eC, lists_prod, ← ez σ i, lists_prod, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [C, Z, dotProduct]
    have all (x : Fin r → ℂ) (hx : ∀ i, MvPolynomial.aeval x (lists c i).prod = (y i : ℂ)) :
        ∃ σ, x = Z σ := by
      by_contra! no
      have := fibre_card good (ι := Option (Fin r → Fin k)) (x := fun o => o.elim x Z)
        (y := fun i => (y i : ℂ)) (by
          rintro (_ | σ) (_ | τ) h
          · rfl
          · exact absurd h (no τ)
          · exact absurd h.symm (no σ)
          · exact congrArg some (iZ h)) (by
          rintro (_ | σ) i
          · exact (eC i x).symm.trans (hx i)
          · exact (eC i (Z σ)).symm.trans (eZ σ i))
      simp at this
    refine ⟨?_, fun x hx => ?_⟩
    · have : {x : Fin r → ℂ | ∀ i, MvPolynomial.aeval x (lists c i).prod = (y i : ℂ)} =
          Set.range Z := by
        ext x
        exact ⟨fun h => (all x h).imp fun _ h => h.symm, by rintro ⟨σ, rfl⟩ i; exact eZ σ i⟩
      rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ iZ, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      simp [k]
    · obtain ⟨σ, rfl⟩ := all x hx
      exact ⟨z σ, fun _ => rfl, inz σ, free σ⟩


theorem lifting [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ F : Fin r → MvPolynomial (Fin r) ℝ, (∀ i, isInvariant G (F i)) ∧
      (∀ i, (F i).totalDegree = Nat.card G) ∧
      (∀ x : Fin r → ℂ, (∀ i, MvPolynomial.aeval x
        (MvPolynomial.homogeneousComponent (Nat.card G) (F i)) = 0) → x = 0) ∧
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ y ∈ U,
        {x : Fin r → ℂ | ∀ i, MvPolynomial.aeval x (F i) = (y i : ℂ)}.ncard = Nat.card G ^ r ∧
        ∀ x : Fin r → ℂ, (∀ i, MvPolynomial.aeval x (F i) = (y i : ℂ)) →
          ∃ z : Fin r → ℝ, (∀ i, x i = z i) ∧ z ∈ interior Ω ∧ ∀ g ∈ G, g z = z → g = 1) ∧
      (∃ b : Fin (Nat.card G ^ r) → MvPolynomial (Fin r) ℝ,
        (∀ j, (b j).totalDegree ≤ r * (Nat.card G - 1)) ∧
        ∀ f, ∃! a : Fin (Nat.card G ^ r) → MvPolynomial (Fin r) ℝ,
          f = ∑ j, b j * MvPolynomial.aeval F (a j)) ∧
      (∀ (n : ℕ) (f : MvPolynomial (Fin r) ℝ), f.totalDegree ≤ n →
        ∃ T : MvPolynomial (Fin r) ℝ, Nat.card G * T.totalDegree ≤ n ∧ ∀ y ∈ U,
          MvPolynomial.eval y T =
            ∑ᶠ x ∈ {x : Fin r → ℝ | ∀ i, MvPolynomial.eval x (F i) = y i}, MvPolynomial.eval x f) ∧
      ∀ (Y Z : Finset (Fin r → ℝ)) (n : ℕ), (Y : Set (Fin r → ℝ)) ⊆ U →
        (∀ z ∈ Z, (fun i => MvPolynomial.eval z (F i)) ∈ Y) →
        (∀ z ∈ Z, ∀ z' ∈ Z, ∀ g ∈ G, g z = z' → z = z') →
        ((∀ (a : (Fin r → ℝ) → ℝ) (d : (Fin r → ℝ) → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ n ∧ ∀ y ∈ Y, MvPolynomial.eval y Q = a y ∧
              ∀ i, MvPolynomial.eval y (MvPolynomial.pderiv i Q) = d y i) →
          ∀ (a : (Fin r → ℝ) → ℝ) (d : (Fin r → ℝ) → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ Nat.card G * n + r * (Nat.card G - 1) ∧ isInvariant G Q ∧
              ∀ z ∈ Z, MvPolynomial.eval z Q = a z ∧
                ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i Q) = d z i) ∧
        ((∀ a : (Fin r → ℝ) → ℝ, ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ n ∧ ∀ y ∈ Y, MvPolynomial.eval y Q = a y) →
          ∀ a : (Fin r → ℝ) → ℝ, ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ Nat.card G * n + r * (Nat.card G - 1) ∧ isInvariant G Q ∧
              ∀ z ∈ Z, MvPolynomial.eval z Q = a z) := by
  obtain ⟨c, dc, inv, U, oU, nU, hU⟩ := fold (G := G) h0
  obtain ⟨deg, lead, cpx⟩ := over_complex hr c dc hU
  have good := good_lists Nat.card_pos c dc
  refine ⟨fun i => (lists c i).prod, inv, deg, lead, U, oU, nU, cpx, ?_, fun n f df => ?_,
    fun Y Z n YU above apart => ?_⟩
  · let e : Fin (Nat.card G ^ r) ≃ (Fin r → Fin (Nat.card G)) := finFunctionFinEquiv.symm
    refine ⟨fun j => piece (lists c) (e j), fun j => ?_, fun f => ?_⟩
    · refine (piece_degree good _).trans ?_
      refine (Finset.sum_le_card_nsmul univ (fun i => (e j i : ℕ)) (Nat.card G - 1) fun i _ => ?_).trans (by simp)
      have := (e j i).2
      omega
    · obtain ⟨a, ea, _⟩ := expand good (le_refl f.totalDegree)
      refine ⟨fun j => a (e j), ?_, fun a' ha' => ?_⟩
      · refine ea.trans (Equiv.sum_comp e fun a' => piece (lists c) a' *
          MvPolynomial.aeval (fun i => (lists c i).prod) (a a')).symm
      · have ha' : f = ∑ j, piece (lists c) (e j) * MvPolynomial.aeval (fun i => (lists c i).prod) (a' j) := ha'
        have z := unique good oU nU (fun y hy => by
          obtain ⟨x, h1, h2, _⟩ := hU y hy; exact ⟨x, h1, h2⟩) (fun s => a' (e.symm s) - a s) (by
          simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
          rw [sub_eq_zero]
          refine Eq.trans ?_ ea
          rw [ha', ← Equiv.sum_comp e]
          simp)
        funext j
        have := congrFun z (e j)
        simpa [sub_eq_zero] using this
  · obtain ⟨T, dT, hT⟩ := trace good df
    refine ⟨T, dT, fun y hy => ?_⟩
    obtain ⟨x, h1, h2, _⟩ := hU y hy
    have : {x : Fin r → ℝ | ∀ i, MvPolynomial.eval x (lists c i).prod = y i} = Set.range x := by
      ext u
      constructor
      · intro h
        obtain ⟨σ, e⟩ := LostBoth.complete good h1 h2 h
        exact ⟨σ, e.symm⟩
      · rintro ⟨σ, rfl⟩; exact h2 σ
    rw [hT x y h1 h2, this, finsum_mem_range h1, finsum_eq_sum_of_fintype]
  · choose x inj hx _ free jac using fun y : Y => hU y.1 (YU y.2)
    have hz (z : Z) : ∃ j : Y, ∃ σ, z.1 = x j σ := by
      obtain ⟨σ, e⟩ := LostBoth.complete good (inj ⟨_, above z.1 z.2⟩) (hx ⟨_, above z.1 z.2⟩) (u := z.1)
        fun i => rfl
      exact ⟨_, σ, e⟩
    have dis (z z' : Z) (g) (hg : g ∈ G) (g') (hg' : g' ∈ G) (h : g z.1 = g' z'.1) : z = z' ∧ g = g' := by
      have h2 : (g'⁻¹ * g) z.1 = z'.1 := by
        change g'⁻¹ (g z.1) = _
        rw [h]; exact g'.symm_apply_apply _
      have e := apart z.1 z.2 z'.1 z'.2 _ (G.mul_mem (G.inv_mem hg') hg) h2
      refine ⟨Subtype.ext e, ?_⟩
      obtain ⟨j, σ, k⟩ := hz z
      rw [← e, k] at h2
      exact (inv_mul_eq_one.mp (free j σ _ (G.mul_mem (G.inv_mem hg') hg) h2)).symm
    constructor
    · intro jets a d
      obtain ⟨Q, dQ, iQ, hQ⟩ := lift_orbits good inv (y := fun y : Y => y.1) (n := n) (fun a d => by
        obtain ⟨Q, dQ, h⟩ := jets (fun u => if h : u ∈ Y then a ⟨u, h⟩ else 0)
          fun u => if h : u ∈ Y then d ⟨u, h⟩ else 0
        refine ⟨Q, dQ, fun j => ?_⟩
        have := h j.1 j.2
        simp only [dite_eq_left j.2] at this
        exact this) inj hx jac (z := fun z : Z => z.1) (fun z => ⟨⟨_, above z.1 z.2⟩, fun l => rfl⟩) dis
          (fun z => a z.1) fun z => d z.1
      exact ⟨Q, dQ, iQ, fun z hz => hQ ⟨z, hz⟩⟩
    · intro vals a
      obtain ⟨Q, hQ, e⟩ := LostBoth.lift_values good (y := fun y : Y => y.1) (n := n) (fun a => by
        obtain ⟨Q, dQ, h⟩ := vals fun u => if h : u ∈ Y then a ⟨u, h⟩ else 0
        refine ⟨Q, dQ, fun j => ?_⟩
        have := h j.1 j.2
        simp only [dite_eq_left j.2] at this
        exact this) inj hx inv (z := fun z : Z => z.1) hz dis fun z => a z.1
      exact ⟨Q, hQ.1, hQ.2, fun z hz => e ⟨z, hz⟩⟩

end FiniteMath.LostFold
