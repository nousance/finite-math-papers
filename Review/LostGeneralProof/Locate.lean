module

public import Review.LostGeneralProof.Variety

@[expose] public section

/-!
# Part 1 of Theorem 6.1, from the generalized trisecant lemma
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes LostTypes.Dihedral

variable {r d h : ℕ}

/-- A polynomial that vanishes at all lists of h multiples of points of the image vanishes on
the h-fold product of the cone. -/
theorem spread (R : MvPolynomial (Fin h × Fin (total r d)) ℂ)
    (H : ∀ (t : Fin h → ℂ) (y : Fin h → Fin r → ℂ), (∀ j, t j ≠ 0) →
      MvPolynomial.eval (fun x => point d (t x.1) (y x.1) x.2) R = 0)
    (s : Finset (Fin h)) : ∀ v : Fin h → Fin (total r d) → ℂ, (∀ j ∈ s, v j ∈ cone (ideal r d)) →
      (∀ j, j ∉ s → ∃ t : ℂ, t ≠ 0 ∧ ∃ y, v j = point d t y) →
      MvPolynomial.eval (fun x => v x.1 x.2) R = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hv
    choose t t0 y hy using fun j => hv j (Finset.notMem_empty j)
    rw [← H t y t0]
    congr 2
    funext x
    rw [← hy]
  | insert a s ha ih =>
    intro v h1 h2
    let p : MvPolynomial (Fin (total r d)) ℂ := MvPolynomial.aeval (fun x : Fin h × Fin (total r d) =>
      if x.1 = a then MvPolynomial.X x.2 else MvPolynomial.C (v x.1 x.2)) R
    have ev (u : Fin (total r d) → ℂ) : MvPolynomial.eval u p =
        MvPolynomial.eval (fun x => Function.update v a u x.1 x.2) R := by
      simp only [p]
      rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
      simp only [RingHom.coe_coe]
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext ⟨j, k⟩
      by_cases c : j = a
      · subst c; simp
      · simp [c]
    have mem : p ∈ ideal r d := ideal_mem fun t t0 y => by
      rw [ev]
      refine ih _ (fun j hj => ?_) fun j hj => ?_
      · rw [Function.update_of_ne (by rintro rfl; exact ha hj)]
        exact h1 j (Finset.mem_insert_of_mem hj)
      · by_cases c : j = a
        · subst c; exact ⟨t, t0, y, by simp⟩
        · rw [Function.update_of_ne c]
          exact h2 j (by simp [c, hj])
    have := h1 a (Finset.mem_insert_self a s) p mem
    rwa [ev, Function.update_eq_self] at this

/-- The polynomials of weight at most d that vanish at the points y j have no other common real
zero. -/
def locates (d : ℕ) (y : Fin h → Fin r → ℝ) : Prop :=
  ∀ q : Fin r → ℝ, (∀ g ∈ low r d, (∀ j, g (y j) = 0) → g q = 0) → ∃ j, q = y j

/-- The list of all monomials at a real point. -/
def real_point (d : ℕ) (y : Fin r → ℝ) : Fin (total r d) → ℝ :=
  fun k => MvPolynomial.eval y (MvPolynomial.monomial (word k).1 (1:ℝ))

theorem point_real (t : ℂ) (y : Fin r → ℝ) (k : Fin (total r d)) :
    point d t (fun i => (y i : ℂ)) k = t * (real_point d y k : ℝ) := by
  simp [point, real_point, MvPolynomial.eval_monomial, Finsupp.prod]

theorem real_span (y : Fin h → Fin r → ℝ) (q : Fin r → ℝ)
    (H : ∀ g ∈ low r d, (∀ j, g (y j) = 0) → g q = 0) :
    ∃ a : Fin h → ℝ, ∑ j, a j • real_point d (y j) = real_point d q := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  by_contra k
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem k
  refine f1 (H (fun e => f (real_point d e)) ?_ fun j => ?_)
  · have e (x : Fin r → ℝ) : f (real_point d x) = ∑ k, f (Pi.single k 1) * real_point d x k := by
      conv_lhs => rw [← Finset.univ_sum_single (real_point d x), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : Pi.single k (real_point d x k) = real_point d x k • (Pi.single k (1:ℝ) : Fin (total r d) → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    simp only [e]
    refine low_sum _ fun k _ => (low r d).smul_mem (f (Pi.single k 1)) ?_
    refine ⟨MvPolynomial.monomial (word k).1 1, fun m hm => ?_, fun e => rfl⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
    exact (word k).2
  · exact f2 (Submodule.subset_span ⟨j, rfl⟩)

theorem generic_locates (T : TrisecantLemma) (hd : r + 1 ≤ d) (hh : 0 < h) (big : h + r < total r d) :
    ∃ S : MvPolynomial (Fin h × Fin r) ℂ, S ≠ 0 ∧ ∀ y : Fin h → Fin r → ℝ,
      MvPolynomial.eval (fun x => ((y x.1 x.2 : ℝ) : ℂ)) S ≠ 0 → locates d y := by
  obtain ⟨R, ⟨v, hv, nv⟩, HR⟩ := T (total r d) r h (ideal r d) (RingHom.ker_isPrime _)
    (fun p hp k => ideal_homogeneous hp k) ideal_nondegenerate (ideal_dimension hd) hh big
  obtain ⟨t, z, t0, hz⟩ : ∃ (t : Fin h → ℂ) (y : Fin h → Fin r → ℂ), (∀ j, t j ≠ 0) ∧
      MvPolynomial.eval (fun x => point d (t x.1) (y x.1) x.2) R ≠ 0 := by
    by_contra! k
    exact nv (spread R k univ v (fun j _ => hv j) fun j hj => absurd (Finset.mem_univ j) hj)
  let S : MvPolynomial (Fin h × Fin r) ℂ := MvPolynomial.aeval (fun x : Fin h × Fin (total r d) =>
    MvPolynomial.C (t x.1) * MvPolynomial.rename (fun i => (x.1, i))
      (MvPolynomial.monomial (word x.2).1 (1:ℂ))) R
  have ev (y : Fin h → Fin r → ℂ) : MvPolynomial.eval (fun x => y x.1 x.2) S =
      MvPolynomial.eval (fun x => point d (t x.1) (y x.1) x.2) R := by
    simp only [S]
    rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext x
    rw [map_mul, MvPolynomial.aeval_rename, point]
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  refine ⟨S, fun k => hz (by rw [← ev, k, map_zero]), fun y hy q hq => ?_⟩
  rw [ev fun j i => ((y j i : ℝ) : ℂ)] at hy
  obtain ⟨a, ha⟩ := real_span y q hq
  let Y (j : Fin h) : Fin r → ℂ := fun i => ((y j i : ℝ) : ℂ)
  let Q : Fin r → ℂ := fun i => ((q i : ℝ) : ℂ)
  have mem : point d 1 Q ∈ Submodule.span ℂ (Set.range fun j => point d (t j) (Y j)) := by
    refine Submodule.mem_span_range_iff_exists_fun ℂ |>.mpr ⟨fun j => (a j : ℂ) * (t j)⁻¹, ?_⟩
    funext k
    have := congrArg (fun x : ℝ => (x : ℂ)) (congrFun ha k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      at this
    rw [point_real, one_mul, ← this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, point_real, smul_eq_mul]
    field_simp [t0 j]
  obtain ⟨j, c, hc⟩ := HR (fun j => point d (t j) (Y j)) (fun j => point_cone _ _) hy _
    (point_cone 1 Q) mem
  have e1 := congrFun hc (basic hd none)
  rw [Pi.smul_apply, point_none, point_none, smul_eq_mul] at e1
  refine ⟨j, funext fun i => ?_⟩
  have e2 := congrFun hc (basic hd (some i))
  rw [Pi.smul_apply, point_some, point_some, smul_eq_mul, ← mul_assoc, ← e1, one_mul, one_mul] at e2
  exact Complex.ofReal_injective e2

variable {P : Measure (Simplex (Fin (r+1)))}

theorem generic_complex [IsProbabilityMeasure P] (hP : hasDensity P)
    {R : MvPolynomial (Fin h × Fin r) ℂ} (hR : R ≠ 0) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P),
      MvPolynomial.eval (fun x : Fin h × Fin r => ((place (p x.1).1 x.2 : ℝ) : ℂ)) R ≠ 0 := by
  let U := coef Complex.re R
  let V := coef Complex.im R
  have e : join U V = R := join_parts R
  have ev (y : Fin h × Fin r → ℝ) : MvPolynomial.eval (fun x => (y x : ℂ)) R =
      (MvPolynomial.eval y U : ℝ) + Complex.I * (MvPolynomial.eval y V : ℝ) := by
    rw [← e, join, map_add, map_mul, real y, real y, MvPolynomial.eval_C]
  by_cases U0 : U = 0
  · have V0 : V ≠ 0 := by
      rintro V0
      apply hR
      rw [← e, U0, V0]
      simp [join]
    refine (generic_place hP V0).mono fun p hp k => hp ?_
    rw [ev] at k
    simpa using congrArg Complex.im k
  · refine (generic_place hP U0).mono fun p hp k => hp ?_
    rw [ev] at k
    simpa using congrArg Complex.re k

/-- A sum of squares that vanishes at the located points only. -/
theorem locate_square {y : Fin h → Fin r → ℝ} (H : locates d y) :
    ∃ F ∈ low r (2*d), (∀ e, 0 ≤ F e) ∧ ∀ e, F e = 0 ↔ ∃ j, e = y j := by
  have := (low_finrank r d).1
  let L : Submodule ℝ ((Fin r → ℝ) → ℝ) :=
    low r d ⊓ LinearMap.ker (LinearMap.pi fun j : Fin h => (LinearMap.proj (y j) : ((Fin r → ℝ) → ℝ) →ₗ[ℝ] ℝ))
  have mL (f : (Fin r → ℝ) → ℝ) : f ∈ L ↔ f ∈ low r d ∧ ∀ j, f (y j) = 0 := by
    refine and_congr Iff.rfl ?_
    change _ ∈ LinearMap.ker _ ↔ _
    rw [LinearMap.mem_ker, funext_iff]
    rfl
  have : FiniteDimensional ℝ L := Submodule.finiteDimensional_of_le inf_le_left
  let B := Module.finBasis ℝ L
  have hB (i) := (mL _).mp (B i).2
  refine ⟨fun e => ∑ i, (B i).1 e ^ 2, low_sum _ fun i _ => low_pow (hB i).1 2,
    fun e => Finset.sum_nonneg fun _ _ => sq_nonneg _, fun e => ⟨fun k => H e fun g hg g0 => ?_, ?_⟩⟩
  · have z (i) : (B i).1 e = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp k i (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have s := B.sum_repr ⟨g, (mL g).mpr ⟨hg, g0⟩⟩
    have := congrArg (fun f : L => f.1 e) s
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, z, smul_zero,
      Finset.sum_const_zero] at this
    exact this.symm
  · rintro ⟨j, rfl⟩
    exact Finset.sum_eq_zero fun i _ => by rw [(hB i).2 j]; simp

theorem part_one (T : TrisecantLemma) [prob : IsProbabilityMeasure P] (hP : hasDensity P)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (hd : r + 1 ≤ d) (big : h + (r+1) ≤ monomials r d) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) ≤ ((2*d : ℕ) : ℕ∞) := by
  rw [← words_card] at big
  change h + (r+1) ≤ total r d at big
  obtain ⟨m, rfl⟩ : ∃ m, h = m+1 := ⟨h-1, by omega⟩
  obtain ⟨S, S0, HS⟩ := generic_locates (h := m+1) T hd (by omega) (by omega)
  have sub : ∀ᵐ p ∂Measure.pi (fun _ : Fin (m+1) => P), ∀ i : Fin (m+1),
      ∃ g ∈ low r (2*d), g (place (p i).1) ≠ 0 ∧ ∀ j, j ≠ i → g (place (p j).1) = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · refine Filter.Eventually.of_forall fun p => ⟨fun _ => 1, low_const _ _, one_ne_zero,
        fun j hj => absurd (Fin.ext (by omega)) hj⟩
    · have r0 := hr
      obtain ⟨S', S0', HS'⟩ := generic_locates (h := m) T hd m0 (by omega)
      let ρ : Fin m × Fin r → Fin (m+1) × Fin r := fun x => (i.succAbove x.1, x.2)
      have inj : Function.Injective ρ := fun x x' e => by
        have e1 := Fin.succAbove_right_injective (congrArg Prod.fst e)
        have e2 : x.2 = x'.2 := congrArg (fun z : Fin (m+1) × Fin r => z.2) e
        exact Prod.ext e1 e2
      have n0 : MvPolynomial.rename ρ S' ≠ 0 := fun k =>
        S0' (MvPolynomial.rename_injective ρ inj (by rw [k, map_zero]))
      filter_upwards [generic_complex (h := m+1) hP n0, generic_first (h := m+1) hP ⟨0, r0⟩] with p hp first
      rw [MvPolynomial.eval_rename] at hp
      obtain ⟨F, hF, _, z⟩ := locate_square (HS' (fun j => place (p (i.succAbove j)).1) hp)
      refine ⟨F, hF, fun k => ?_, fun j hj => ?_⟩
      · obtain ⟨j, e⟩ := (z _).mp k
        exact Fin.succAbove_ne i j (first (congrFun e _)).symm
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        exact (z _).mpr ⟨j', rfl⟩
  filter_upwards [generic_complex (h := m+1) hP S0, sub] with p hp sub w hw tw
  obtain ⟨F, hF, pos, z⟩ := locate_square (HS (fun j => place (p j).1) hp)
  refine size_le (upper p hw tw hF (fun q => pos _) (fun q => z _) fun i => ?_)
  obtain ⟨g, hg, g1, g0⟩ := sub i
  refine ⟨fun e => (g (place (p i).1))⁻¹ * g e, (low r _).smul_mem _ hg, inv_mul_cancel₀ g1,
    fun j hj => ?_⟩
  change _ * g _ = 0
  rw [g0 j fun e => hj (by rw [e]), mul_zero]

end FiniteMath.LostTypical
