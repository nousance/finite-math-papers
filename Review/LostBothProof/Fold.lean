module

public import Review.LostBothProof.Frame
public import Review.LostNearProof.Zeros
public import Review.LostGaussProof.Points

@[expose] public section

/-!
# Orbits with small and with large thresholds
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostBoth
open LostRandom hiding full
open LostFold LostOrbits

variable {r k : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}
  {L : Fin r → List (MvPolynomial (Fin r) ℝ)}

theorem chain_poly (Q : Poly r) (b : Fin r) :
    MvPolynomial.pderiv b (MvPolynomial.aeval (full L) Q) =
      ∑ i, MvPolynomial.aeval (full L) (MvPolynomial.pderiv i Q) * MvPolynomial.pderiv b (full L i) :=
  MvPolynomial.funext fun x => by
    rw [chain, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, comp_eval]; rfl

/-- The second derivative of a composition at a point where the first derivatives vanish. -/
theorem bend_comp {f : Poly r} {x : Fin r → ℝ}
    (h1 : ∀ i, MvPolynomial.eval (fun i => MvPolynomial.eval x (full L i)) (MvPolynomial.pderiv i f) = 0)
    (v : Fin r → ℝ) : bend (MvPolynomial.aeval (full L) f) x v =
      bend f (fun i => MvPolynomial.eval x (full L i)) (jacobian (full L) x *ᵥ v) := by
  have e (a b : Fin r) : MvPolynomial.eval x (MvPolynomial.pderiv b (MvPolynomial.pderiv a
      (MvPolynomial.aeval (full L) f))) = ∑ i, ∑ l, jacobian (full L) x i a * jacobian (full L) x l b *
        MvPolynomial.eval (fun i => MvPolynomial.eval x (full L i))
          (MvPolynomial.pderiv l (MvPolynomial.pderiv i f)) := by
    rw [chain_poly, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, chain, comp_eval, h1, zero_mul, add_zero,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by simp only [LostFold.jacobian]; ring
  simp only [bend, e, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  -- both sides are sums over a, b, i, l
  have s1 : ∀ F : Fin r → Fin r → Fin r → Fin r → ℝ,
      ∑ a, ∑ b, ∑ i, ∑ l, F a b i l = ∑ i, ∑ l, ∑ a, ∑ b, F a b i l := fun F => by
    calc _ = ∑ a, ∑ i, ∑ b, ∑ l, F a b i l := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ l, F a b i l := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ l, ∑ b, F a b i l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [s1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem comp_fixed (H : Good L k) (inv : ∀ i, isInvariant G (full L i)) {n D : ℕ} (hD : k * n ≤ D)
    {f : Poly r} (hf : f.totalDegree ≤ n) : MvPolynomial.aeval (full L) f ∈ fixed G D :=
  ⟨(comp_degree H f).trans ((Nat.mul_le_mul_left k hf).trans hD), fun g hg x => by
    rw [comp_eval, comp_eval]
    congr 2
    exact funext fun i => inv i g hg x⟩

/-- Orbits near which every target has a certificate of small degree. -/
theorem near_points [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) (compact : IsCompact Ω)
    {n : ℕ} (hn : 2 ≤ n) (even : Even n) :
    ∃ z : Fin ((Nat.card G)^(r-1) * Fintype.card (Stair r n)) → Fin r → ℝ, (∀ i, z i ∈ interior Ω) ∧
      ∀ᶠ y in 𝓝 z, (∃ F ∈ fixed G (Nat.card G * n + r * (Nat.card G - 1)),
        (∀ u ∈ Ω, 0 ≤ MvPolynomial.eval u F) ∧
        ∀ u ∈ Ω, MvPolynomial.eval u F = 0 ↔ ∃ j, ∃ g ∈ G, u = g (y j)) ∧
        ∀ a, ∃ Q ∈ fixed G (Nat.card G * n + r * (Nat.card G - 1)), tip y Q = a := by
  obtain ⟨L, good, inv, _, U, oU, nU, _, hU⟩ := frame (G := G) hr h0
  obtain ⟨f, df, Z, cZ, ZU, z0, zpos, zbend, free⟩ := many_zeros hn even oU nU
  have c1 : Fintype.card Z = Fintype.card (Stair r n) := by
    rw [Fintype.card_coe, cZ]; exact Nat.card_eq_fintype_card (α := Stair r n)
  obtain ⟨x, inj, hx, jac, z, inz, above, cover, jz, dis⟩ :=
    hU Z (fun j => j.1) Subtype.val_injective fun j => ZU j.2
  rw [← c1]
  refine ⟨z, inz, ?_⟩
  have nonneg (u) : 0 ≤ MvPolynomial.eval u f := by
    by_cases h : u ∈ Z
    · exact (z0 u h).ge
    · exact (zpos u h).le
  have zer (u) : MvPolynomial.eval u f = 0 ↔ u ∈ Z :=
    ⟨fun h => by by_contra n; exact (zpos u n).ne' h, z0 u⟩
  have hz (i) : ∃ j : Z, (fun l => MvPolynomial.eval (z i) (full L l)) = j.1 := by
    obtain ⟨j, σ, e⟩ := above i
    exact ⟨j, funext fun l => by rw [e]; exact hx j σ l⟩
  refine certificate compact (comp_fixed good inv (Nat.le_add_right _ _) df) (fun u _ => ?_)
    (fun u hu => ?_) inz (fun i v v0 => ?_) fun a => ?_
  · rw [comp_eval]; exact nonneg _
  · rw [comp_eval, zer]
    constructor
    · intro h
      obtain ⟨σ, e⟩ := complete good (inj ⟨_, h⟩) (hx ⟨_, h⟩) (u := u) fun i => rfl
      rw [e]; exact cover _ σ
    · rintro ⟨i, g, hg, rfl⟩
      obtain ⟨j, e⟩ := hz i
      have : (fun l => MvPolynomial.eval (g (z i)) (full L l)) = j.1 := by
        rw [← e]; exact funext fun l => inv l g hg (z i)
      rw [this]; exact j.2
  · obtain ⟨j, e⟩ := hz i
    rw [bend_comp, e]
    · refine zbend _ j.2 _ fun h => v0 ?_
      by_contra n
      exact jz i (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, n, h⟩)
    · rw [e]
      exact inner_deriv (Ω := Set.univ) (fun u _ => nonneg u) (by simp) (z0 _ j.2)
  · obtain ⟨Q, dQ, iQ, hQ⟩ := lift_orbits good inv (y := fun j : Z => j.1) (n := n) (fun a d => by
      obtain ⟨Q, dQ, h⟩ := free (fun u => if h : u ∈ Z then a ⟨u, h⟩ else 0)
        fun u => if h : u ∈ Z then d ⟨u, h⟩ else 0
      refine ⟨Q, dQ, fun j => ?_⟩
      have := h j.1 j.2
      simp only [dite_eq_left j.2] at this
      exact this) inj hx jac (z := z) (fun i => by
        obtain ⟨j, e⟩ := hz i
        exact ⟨j, fun l => congrFun e l⟩) dis (fun i => a (i, none)) fun i l => a (i, some l)
    refine ⟨Q, ⟨dQ, iQ⟩, funext fun ⟨i, o⟩ => ?_⟩
    cases o with
    | none => exact (hQ i).1
    | some l => exact (hQ i).2 l

instance fixed_finite (n : ℕ) : FiniteDimensional ℝ (fixed G n) :=
  have := (upto_rank r n).1
  Submodule.finiteDimensional_of_le (S₂ := upto r n) fun _ h =>
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr h.1

/-- Detection by nonnegative polynomials is an open condition on the points. -/
theorem detect_open {h n : ℕ} {z : Fin h → Fin r → ℝ}
    (H : ∀ f ∈ fixed G n, (∀ u ∈ Ω, 0 ≤ MvPolynomial.eval u f) → (∀ i, MvPolynomial.eval (z i) f = 0) → f = 0) :
    ∀ᶠ y in 𝓝 z, ∀ f ∈ fixed G n, (∀ u ∈ Ω, 0 ≤ MvPolynomial.eval u f) →
      (∀ i, MvPolynomial.eval (y i) f = 0) → f = 0 := by
  obtain ⟨N, ⟨b⟩⟩ : ∃ N, Nonempty (Module.Basis (Fin N) ℝ (fixed G n)) := ⟨_, ⟨Module.finBasis ℝ (fixed G n)⟩⟩
  let B (i) : Poly r := (b i).1
  have indep (c) (hc : comb B c = 0) : c = 0 := by
    have : ∑ i, c i • b i = 0 := Subtype.ext (by
      rw [Submodule.coe_sum]; exact hc)
    exact funext fun i => (Fintype.linearIndependent_iff.mp b.linearIndependent) c this i
  have mem (c) : comb B c ∈ fixed G n := comb_mem _ (fun i => (b i).2) c
  have := (isCompact_sphere (0 : Fin N → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := z) (P := fun y c => (∃ u ∈ Ω, MvPolynomial.eval u (comb B c) < 0) ∨
      ∃ i, MvPolynomial.eval (y i) (comb B c) ≠ 0) fun c hc => by
      by_cases neg : ∃ u ∈ Ω, MvPolynomial.eval u (comb B c) < 0
      · obtain ⟨u, hu, lt⟩ := neg
        have ct : Continuous fun p : (Fin h → Fin r → ℝ) × (Fin N → ℝ) =>
            MvPolynomial.eval u (comb B p.2) := by
          simp only [comb_eval]; fun_prop
        have ev : {p : (Fin h → Fin r → ℝ) × (Fin N → ℝ) | MvPolynomial.eval u (comb B p.2) < 0} ∈ 𝓝 (z, c) :=
          (isOpen_lt ct continuous_const).mem_nhds lt
        filter_upwards [ev] with p hp
        exact .inl ⟨u, hu, hp⟩
      · have : ∃ i, MvPolynomial.eval (z i) (comb B c) ≠ 0 := by
          by_contra! k
          have := indep c (H _ (mem c) (by push Not at neg; exact neg) k)
          rw [this] at hc
          simp at hc
        obtain ⟨i, hi⟩ := this
        have ct : Continuous fun p : (Fin h → Fin r → ℝ) × (Fin N → ℝ) =>
            MvPolynomial.eval (p.1 i) (comb B p.2) := by
          simp only [comb_eval]
          refine continuous_finsetSum _ fun l _ => Continuous.mul (by fun_prop) ?_
          exact (cont (B l)).comp ((continuous_apply i).comp continuous_fst)
        have ev : {p : (Fin h → Fin r → ℝ) × (Fin N → ℝ) | MvPolynomial.eval (p.1 i) (comb B p.2) ≠ 0} ∈
            𝓝 (z, c) := (isOpen_ne_fun ct continuous_const).mem_nhds hi
        filter_upwards [ev] with p hp
        exact .inr ⟨i, hp⟩
  filter_upwards [this] with y hy f hf pos zero
  let c := b.repr ⟨f, hf⟩
  have ef : comb B c = f := by
    have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rwa [Submodule.coe_sum] at this
  by_contra f0
  have c0 : (c : Fin N → ℝ) ≠ 0 := fun h => f0 (by
    rw [← ef]; simp [comb, h])
  have n0 : 0 < ‖(c : Fin N → ℝ)‖ := norm_pos_iff.mpr c0
  let d : Fin N → ℝ := ‖(c : Fin N → ℝ)‖⁻¹ • (c : Fin N → ℝ)
  have ed (u) : MvPolynomial.eval u (comb B d) =
      ‖(c : Fin N → ℝ)‖⁻¹ * MvPolynomial.eval u f := by
    rw [← ef, comb_eval, comb_eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [d, Pi.smul_apply, smul_eq_mul]; ring
  rcases hy d (by simp [d, norm_smul, n0.ne']) with ⟨u, hu, lt⟩ | ⟨i, ne⟩
  · rw [ed] at lt
    exact absurd lt (not_lt.mpr (mul_nonneg (inv_nonneg.mpr n0.le) (pos u hu)))
  · rw [ed, zero, mul_zero] at ne
    exact ne rfl

/-- Orbits near which no nonnegative invariant polynomial of degree below 2k(M+1) vanishes. -/
theorem high_points [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) (M : ℕ) :
    ∃ z : Fin ((Nat.card G)^(r-1) * (M+r).choose r) → Fin r → ℝ, (∀ i, z i ∈ interior Ω) ∧
      ∀ᶠ y in 𝓝 z, ∀ f ∈ fixed G (2 * Nat.card G * (M+1) - 1), (∀ u ∈ Ω, 0 ≤ MvPolynomial.eval u f) →
        (∀ i, MvPolynomial.eval (y i) f = 0) → f = 0 := by
  obtain ⟨L, good, inv, _, U, oU, nU, hall, hU⟩ := frame (G := G) hr h0
  obtain ⟨O, OU, oO, Y, cY, YO, only⟩ := LostGauss.gauss M oU nU
  obtain ⟨x, inj, hx, jac, z, inz, above, cover, jz, dis⟩ :=
    hU Y (fun j => j.1) Subtype.val_injective fun j => OU (YO j.2)
  rw [← cY, ← Fintype.card_coe]
  refine ⟨z, inz, detect_open fun f hf pos zero => ?_⟩
  obtain ⟨T, dT, hT⟩ := trace good hf.1
  have nn (y) (hy : y ∈ O) : ∃ x : (Fin r → Fin (Nat.card G)) → Fin r → ℝ, Function.Injective x ∧
      (∀ σ i, MvPolynomial.eval (x σ) (full L i) = y i) ∧ (∀ σ, x σ ∈ Ω) := by
    obtain ⟨x, h1, h2, h3⟩ := hall y (OU hy)
    exact ⟨x, h1, h2, fun σ => interior_subset (h3 σ)⟩
  have T0 : T = 0 := by
    refine only T ?_ (fun y hy => ?_) fun y hy => ?_
    · have k0 := good.pos
      by_contra lt
      have : 2*M+2 ≤ T.totalDegree := by omega
      have h1 := Nat.mul_le_mul_left (Nat.card G) this
      have h2 : Nat.card G * (2*M+2) = 2 * Nat.card G * (M+1) := by ring
      have h3 : 0 < 2 * Nat.card G * (M+1) := by positivity
      omega
    · obtain ⟨x, h1, h2, h3⟩ := nn y hy
      rw [hT x y h1 h2]
      exact Finset.sum_nonneg fun σ _ => pos _ (h3 σ)
    · rw [hT (x ⟨y, hy⟩) y (inj _) (hx _)]
      refine Finset.sum_eq_zero fun σ _ => ?_
      obtain ⟨i, g, hg, e⟩ := cover ⟨y, hy⟩ σ
      rw [e, hf.2 g hg, zero]
  obtain ⟨c, e, _⟩ := expand good (le_refl f.totalDegree)
  have hc (a) : c a = 0 := by
    -- the values of the coefficients vanish on O
    have on (y) (hy : y ∈ O) : MvPolynomial.eval y (c a) = 0 := by
      obtain ⟨x, h1, h2, h3⟩ := nn y hy
      have s := hT x y h1 h2
      rw [T0, map_zero] at s
      have v := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => pos _ (h3 σ)).mp s.symm
      by_contra n
      refine (table_unit good h1 h2).ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨fun a => MvPolynomial.eval y (c a), fun k => n (congrFun k a), funext fun σ => ?_⟩)
      have := v σ (Finset.mem_univ σ)
      rw [e, expand_eval c (x σ) y (h2 σ)] at this
      exact this
    obtain ⟨u, hu⟩ : O.Nonempty := by
      have : 0 < Y.card := by rw [cY]; exact Nat.choose_pos (by omega)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp this
      exact ⟨u, YO hu⟩
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp oO u hu
    refine MvPolynomial.funext_set (fun i => Metric.ball (u i) ε)
      (fun i => by rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)) fun y hy => ?_
    rw [on y (hε (by rw [ball_pi u ε0]; exact hy)), map_zero]
  rw [e]
  exact Finset.sum_eq_zero fun a _ => by rw [hc, map_zero, mul_zero]

end FiniteMath.LostBoth
