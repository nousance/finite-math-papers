module

public import Review.LostBothProof.Valued
public import Review.LostBothProof.Values
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

/-!
# Orbits with independent coordinates are the only common zeros
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostBoth
open LostFold LostOrbits
open LostRandom (Poly fixed)

/-- Independent coordinates can be moved to any point of the field by a valuation. -/
theorem valued {σ : Type*} {K : Subfield ℝ} (x : σ → ℝ) (z : σ → K)
    (alg : ∀ P : MvPolynomial σ K, MvPolynomial.eval₂ K.subtype x P = 0 → P = 0) :
    ∃ V : ValuationSubring ℝ, ∃ hK : ∀ a ∈ K, a ∈ V, ∀ i, ∃ h : x i ∈ V,
      IsLocalRing.residue V ⟨x i, h⟩ = bar V hK (z i) := by
  let e : MvPolynomial σ K →+* ℝ := MvPolynomial.eval₂Hom K.subtype x
  let ρ := e.rangeRestrict
  have sρ : Function.Surjective ρ := e.rangeRestrict_surjective
  let I : Ideal e.range := (RingHom.ker (MvPolynomial.eval z)).map ρ
  have top : I ≠ ⊤ := fun h => by
    have one : (1 : e.range) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨P, hP, h1⟩ := (Ideal.mem_map_iff_of_surjective ρ sρ).mp one
    have h2 : e P = 1 := congrArg Subtype.val h1
    have h3 : P - 1 = 0 := alg (P-1) (by
      change e (P - 1) = 0
      rw [map_sub, h2, map_one, sub_self])
    rw [sub_eq_zero.mp h3, RingHom.mem_ker, map_one] at hP
    exact one_ne_zero hP
  obtain ⟨V, hA, hI⟩ := Ideal.image_subset_nonunits_valuationSubring I top
  have inV (P) : e P ∈ V := hA ⟨P, rfl⟩
  have hK : ∀ a ∈ K, a ∈ V := fun a ha => by
    have := inV (MvPolynomial.C ⟨a, ha⟩)
    simpa [e] using this
  have xV (i) : x i ∈ V := by simpa [e] using inV (MvPolynomial.X i)
  refine ⟨V, hK, fun i => ⟨xV i, ?_⟩⟩
  have small : x i - z i ∈ V.nonunits := hI ⟨ρ (MvPolynomial.X i - MvPolynomial.C (z i)),
    Ideal.mem_map_of_mem ρ (by rw [RingHom.mem_ker]; simp), by
      change e _ = _
      simp [e]⟩
  refine sub_eq_zero.mp ?_
  rw [bar, RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.coe_mem_nonunits_iff.mp small

theorem countable_closure {T : Set ℝ} (h : T.Countable) : Countable (Subfield.closure T) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max T).trans (max_le (Cardinal.mk_le_aleph0_iff.mpr h.to_subtype) le_rfl)

variable {r : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

theorem real_point {K : Subfield ℝ} (P : MvPolynomial (Fin r) K) (z : Fin r → K) :
    ((MvPolynomial.eval z P : K) : ℝ) = MvPolynomial.eval₂ K.subtype (fun i => (z i : ℝ)) P := by
  have := MvPolynomial.hom_eval₂ P (RingHom.id K) K.subtype z
  rw [RingHom.comp_id] at this
  exact this

/-- A polynomial with coefficients in the subfield. -/
theorem lower_poly {K : Subfield ℝ} (Q : Poly r) (h : ∀ m, Q.coeff m ∈ K) :
    ∃ P : MvPolynomial (Fin r) K, MvPolynomial.map K.subtype P = Q ∧ P.totalDegree ≤ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, h m⟩, ?_, ?_⟩
  · conv_rhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.map_monomial]; rfl
  · refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)

set_option maxHeartbeats 400000 in
-- one long proof
theorem only_targets [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : Subfield ℝ, Countable K ∧ ∀ S : Fin ((Nat.card G)^(r-1) * (d-1+r).choose r) → Fin r → ℝ,
      (∀ P : MvPolynomial (Fin ((Nat.card G)^(r-1) * (d-1+r).choose r) × Fin r) K,
        MvPolynomial.eval₂ K.subtype (fun x => S x.1 x.2) P = 0 → P = 0) →
      (∀ v : Fin ((Nat.card G)^(r-1) * (d-1+r).choose r) → ℝ, ∃ Q ∈ fixed G (Nat.card G * (d+r)), ∀ i, MvPolynomial.eval (S i) Q = v i) ∧
      ∀ x : Fin r → ℝ, (∀ f ∈ fixed G (Nat.card G * (d+r)), (∀ i, MvPolynomial.eval (S i) f = 0) →
        MvPolynomial.eval x f = 0) → ∃ i, ∃ g ∈ G, x = g (S i) := by
  obtain ⟨L, good, inv, ⟨c, dc, rfl⟩, U, oU, ⟨u, hu⟩, _, hU⟩ := frame (G := G) hr h0
  have k0 := good.pos
  rw [← small_card r (d-1)]
  -- the staircase in U
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp oU u hu
  let t : ℝ := ε / (d+1)
  have t0 : 0 < t := by positivity
  let α (i : Fin r) (j : ℕ) : ℝ := u i + t * j
  have iα (i) : Function.Injective (α i) := fun a b h => by
    have := mul_left_cancel₀ t0.ne' (add_left_cancel h)
    exact_mod_cast this
  let y (q : Small r (d-1)) (i : Fin r) : ℝ := α i (q.1 i)
  have iy : Function.Injective y := fun q q' h => Subtype.ext (funext fun i => iα i (congrFun h i))
  have yU (q) : y q ∈ U := hε (by
    rw [Metric.mem_ball, dist_pi_lt_iff ε0]
    intro i
    have h2 : (q.1 i : ℝ) < d + 1 := by
      have := coord_le q i; exact_mod_cast (by omega : q.1 i < d+1)
    have h3 := mul_lt_mul_of_pos_left h2 t0
    rw [show t * ((d:ℝ)+1) = ε by simp only [t]; field_simp] at h3
    rw [Real.dist_eq]
    simp only [y, α, add_sub_cancel_left]
    rwa [abs_of_nonneg (by positivity)])
  obtain ⟨x, inj, hx, jac, z, _, above, cover, _, dis⟩ := hU _ y iy yU
  let N := (Nat.card G)^(r-1) * Fintype.card (Small r (d-1))
  let D := Nat.card G * (d+r)
  have dD : Nat.card G * (d-1) + r * (Nat.card G - 1) ≤ D := by
    have h1 : r * (Nat.card G - 1) ≤ Nat.card G * r := by
      rw [mul_comm]; exact Nat.mul_le_mul_right r (Nat.sub_le _ _)
    have h2 : Nat.card G * (d-1) ≤ Nat.card G * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    simp only [D, mul_add]; omega
  have basis (j : Fin N) : ∃ Q ∈ fixed G D, ∀ i, MvPolynomial.eval (z i) Q = if i = j then 1 else 0 := by
    obtain ⟨Q, hQ, e⟩ := lift_values good (y := y) (n := d-1) (fun a => by
      obtain ⟨f, df, hf⟩ := interpolate_stairs iα hd
        (fun q => if h : ∑ i, q i ≤ d-1 then a ⟨q, h⟩ else 0) d le_rfl
      refine ⟨f, df, fun q => (hf q.1 (by have := q.2; omega)).trans ?_⟩
      rw [dite_eq_left q.2]) inj hx inv above dis fun i => if i = j then 1 else 0
    exact ⟨Q, ⟨hQ.1.trans dD, hQ.2⟩, e⟩
  choose M hM eM using basis
  -- the field of coefficients
  let T : Set ℝ := Set.range (fun x : Fin r × Fin (Nat.card G) × Fin r => c x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : Fin r × ℕ => α x.1 x.2) ∪
    Set.range (fun x : Fin N × (Fin r →₀ ℕ) => (M x.1).coeff x.2) ∪
    Set.range (fun w : Small r (d-1) × (Fin r → Fin (Nat.card G)) × Fin r => x w.1 w.2.1 w.2.2) ∪
    Set.range (fun w : G × Fin r × Fin r => w.1.1 (Pi.single w.2.1 1) w.2.2)
  have cT : T.Countable := (((((Set.countable_range _).union (Set.countable_range _)).union
    (Set.countable_range _)).union (Set.countable_range _)).union (Set.countable_range _))
  let K := Subfield.closure T
  have sub {a : ℝ} (h : a ∈ T) : a ∈ K := Subfield.subset_closure h
  let cK (i) (j) (b) : K := ⟨c i j b, sub (.inl (.inl (.inl (.inl ⟨(i, j, b), rfl⟩))))⟩
  let αK (i) (j) : K := ⟨α i j, sub (.inl (.inl (.inl (.inr ⟨(i, j), rfl⟩))))⟩
  have cM (i m) : (M i).coeff m ∈ K := sub (.inl (.inl (.inr ⟨(i, m), rfl⟩)))
  let xK (q) (σ) (l) : K := ⟨x q σ l, sub (.inl (.inr ⟨(q, σ, l), rfl⟩))⟩
  have gK (g) (hg : g ∈ G) (b l) : g (Pi.single b 1) l ∈ K := sub (.inr ⟨(⟨g, hg⟩, b, l), rfl⟩)
  choose MK eMK dMK using fun i => lower_poly (M i) (cM i)
  have iK : Function.Injective K.subtype := K.subtype.injective
  have FK (i) : MvPolynomial.map K.subtype (F cK i) = full (lists c) i := MvPolynomial.funext fun u => by
    rw [MvPolynomial.eval_map, F_eval]; rfl
  have FKe (u : Fin r → ℝ) (i) : MvPolynomial.eval₂ K.subtype u (F cK i) =
      MvPolynomial.eval u (full (lists c) i) := by rw [← FK, MvPolynomial.eval_map]
  have hxK (q σ i) : MvPolynomial.eval (xK q σ) (F cK i) = αK i (q.1 i) := iK (by
    refine (real_point _ _).trans ?_
    rw [FKe]; exact hx q σ i)
  have jacK (q σ) : (Matrix.det fun i l => MvPolynomial.eval (xK q σ) (MvPolynomial.pderiv l (F cK i))) ≠ 0 := by
    intro h
    refine jac q σ ?_
    have := congrArg K.subtype h
    rw [map_zero] at this
    rw [← this]
    refine Eq.trans ?_ (RingHom.map_det K.subtype (Matrix.of fun i l =>
      MvPolynomial.eval (xK q σ) (MvPolynomial.pderiv l (F cK i)))).symm
    congr 1
    ext i l
    change MvPolynomial.eval (x q σ) (MvPolynomial.pderiv l (full (lists c) i)) = _
    rw [← FK, MvPolynomial.pderiv_map, MvPolynomial.eval_map]
    exact (real_point (MvPolynomial.pderiv l (F cK i)) (xK q σ)).symm
  have dcK (σ : Fin r → Fin (Nat.card G)) : (Matrix.det fun i => cK i (σ i)) ≠ 0 := fun h => by
    refine dc σ ?_
    have := congrArg K.subtype h
    rw [map_zero] at this
    rw [← this]
    exact (RingHom.map_det K.subtype (Matrix.of fun i => cK i (σ i))).symm
  have iαK (i) : Function.Injective (αK i) := fun a b h => iα i (congrArg Subtype.val h)
  let I := {a : Fin r → ℕ // d ≤ ∑ i, a i ∧ ∑ i, a i ≤ d + r}
  let P (a : I) := steps cK αK a.1
  have dP (a : I) : (P a).totalDegree ≤ D := (steps_degree cK αK k0 a.1).trans (Nat.mul_le_mul_left _ a.2.2)
  have fixP (a : I) : MvPolynomial.map K.subtype (P a) ∈ fixed G D := by
    refine ⟨(Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (dP a), fun g hg v => ?_⟩
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, steps_eval, steps_eval]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [FKe, FKe, inv x.1 g hg]
  choose jz σz hz using above
  let zK (i) := xK (jz i) (σz i)
  have zero (i : Fin N) (a : I) : MvPolynomial.eval (zK i) (P a) = 0 := by
    have := steps_eval cK αK (RingHom.id K) (zK i) a.1
    rw [MvPolynomial.eval₂_id] at this
    rw [this]
    obtain ⟨l, hl⟩ : ∃ l, (jz i).1 l < a.1 l := by
      by_contra! h
      have := Finset.sum_le_sum fun l (_ : l ∈ univ) => h l
      have h1 := (jz i).2
      have h2 := a.2.1
      omega
    refine Finset.prod_eq_zero (i := ⟨l, (jz i).1 l⟩) (by simpa using hl) ?_
    rw [MvPolynomial.eval₂_id, hxK]; simp
  have vM (i j : Fin N) : MvPolynomial.eval (zK i) (MK j) = if i = j then 1 else 0 := iK (by
    refine (real_point _ _).trans ?_
    rw [← MvPolynomial.eval_map, eMK]
    change MvPolynomial.eval (x (jz i) (σz i)) (M j) = _
    rw [← hz, eM]
    split_ifs <;> simp)
  have vM' (i j : Fin N) : MvPolynomial.eval (zK i) (MK j) =
      @ite K (i = j) (Classical.propDecidable (i = j)) 1 0 := (vM i j).trans (by congr)
  refine ⟨K, countable_closure cT, fun S alg => ?_⟩
  obtain ⟨V, hK, hV⟩ := valued (fun w : Fin N × Fin r => S w.1 w.2) (fun w => zK w.1 w.2) alg
  choose inS hS using hV
  let s (i : Fin N) (l : Fin r) : V := ⟨S i l, inS (i, l)⟩
  have hs (i l) : IsLocalRing.residue V (s i l) = bar V hK (zK i l) := hS (i, l)
  constructor
  · intro v
    obtain ⟨w, hw⟩ := values_free V hK vM' hs v
    refine ⟨∑ j, w j • M j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hM j), fun i => ?_⟩
    rw [← hw i, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.smul_eval, ← eMK, MvPolynomial.eval_map]
  · intro v hv
    obtain ⟨e, he, ce⟩ := corrections V hK vM' zero hs
    let f (a : I) : Poly r := MvPolynomial.map K.subtype (P a) - ∑ j, (e a j : ℝ) • M j
    have ff (a) : f a ∈ fixed G D := Submodule.sub_mem _ (fixP a)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hM j))
    have ef (a) (v : Fin r → ℝ) : MvPolynomial.eval v (f a) = 0 ↔ MvPolynomial.eval₂ K.subtype v (P a) =
        ∑ j, (e a j : ℝ) * MvPolynomial.eval₂ K.subtype v (MK j) := by
      simp only [f, map_sub, map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_map, ← eMK]
      exact sub_eq_zero
    have fS (a i) : MvPolynomial.eval (S i) (f a) = 0 := by
      rw [ef]
      have := congrArg V.subtype (ce a i)
      rw [map_sum] at this
      simp only [map_mul] at this
      refine (real_eval V hK (P a) (s i)).symm.trans (this.trans (Finset.sum_congr rfl fun j _ => ?_))
      exact congrArg _ (real_eval V hK (MK j) (s i))
    have kills (a) := (ef a v).mp (hv _ (ff a) (fS a))
    have dMK' (j) : (MK j).totalDegree ≤ D := (dMK j).trans (hM j).1
    have inV := integral V hK he dMK' dP (fun u hu => no_infinity cK αK (bar V hK) k0 dcK (e := d+r)
      (by omega) fun a ha => hu ⟨a, by omega, ha.le⟩) kills
    let w (l : Fin r) : V := ⟨v l, inV l⟩
    obtain ⟨q, sq, hq⟩ := only_stairs cK αK (bar V hK) hd (u := fun l => IsLocalRing.residue V (w l))
      fun a ha => reduces V hK he (u := w) kills ⟨a, by omega, by omega⟩
    let q' : Small r (d-1) := ⟨q, by omega⟩
    have gd := good_over cK (bar V hK) k0 dcK
    obtain ⟨σ, hσ⟩ : ∃ σ, (fun l => IsLocalRing.residue V (w l)) = fun l => bar V hK (xK q' σ l) := by
      by_contra! no
      have := fibre_card gd (ι := Option (Fin r → Fin (Nat.card G)))
        (x := fun o => o.elim (fun l => IsLocalRing.residue V (w l)) fun σ l => bar V hK (xK q' σ l))
        (y := fun i => bar V hK (αK i (q i))) (by
          rintro (_ | σ) (_ | τ) h
          · rfl
          · exact absurd h (no τ)
          · exact absurd h.symm (no σ)
          · refine congrArg some (inj q' (funext fun l => ?_))
            exact congrArg Subtype.val ((bar V hK).injective (congrFun h l))) (by
          rintro (_ | σ) i
          · rw [← F_eval]; exact hq i
          · rw [← F_eval]
            exact (bar_point V hK _ _).trans (congrArg _ (hxK q' σ i)))
      simp at this
    obtain ⟨i, g, hg, hgz⟩ := cover q' σ
    refine ⟨i, g, hg, ?_⟩
    -- the point g (S i) in the valuation ring
    let γ (b l : Fin r) : K := ⟨g (Pi.single b 1) l, gK g hg b l⟩
    have lin (p : Fin r → ℝ) (l) : g p l = ∑ b, p b * g (Pi.single b 1) l := by
      conv_lhs => rw [← Finset.univ_sum_single p, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : (Pi.single b (p b) : Fin r → ℝ) = p b • Pi.single b 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul]; rfl
    let w' (l : Fin r) : V := ∑ b, s i b * incl V hK (γ b l)
    have ew' (l) : (w' l : ℝ) = g (S i) l := by
      rw [lin]
      change V.subtype _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; rfl
    have rw' (l) : IsLocalRing.residue V (w' l) = bar V hK (xK q' σ l) := by
      have : xK q' σ l = ∑ b, zK i b * γ b l := iK (by
        rw [map_sum]
        change x q' σ l = _
        rw [hgz, lin, hz]
        exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; rfl)
      rw [this, map_sum, map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_mul, hs]; rfl
    let m := d - ∑ i, q i
    let a (i : Fin r) : I := ⟨Function.update q i (q i + m), by
      have h1 := Finset.add_sum_erase univ q (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase univ (Function.update q i (q i + m)) (Finset.mem_univ i)
      rw [Function.update_self, Finset.sum_congr rfl fun k hk =>
        Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _] at h2
      omega⟩
    have grad := steps_grad cK αK iαK (hxK q' σ) (m := m) (by omega) (jacK q' σ)
    have kills' (b : I) : MvPolynomial.eval₂ K.subtype (fun l => (w' l : ℝ)) (P b) =
        ∑ j, (e b j : ℝ) * MvPolynomial.eval₂ K.subtype (fun l => (w' l : ℝ)) (MK j) := by
      rw [funext ew']
      exact (ef b _).mp (by rw [(ff b).2 g hg]; exact fS b i)
    have same : w = w' := only_one V hK he (y := xK q' σ) (fun l => congrFun hσ l) rw' a (by
        intro h
        apply grad
        exact h) kills kills'
    funext l
    rw [← ew', ← same]

end FiniteMath.LostBoth
