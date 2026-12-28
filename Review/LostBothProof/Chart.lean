module

public import Review.LostNearProof.Near
public import Review.LostTypicalProof.Positive
public import Review.LostBothProof.Double

@[expose] public section

/-!
# The simplex in linear coordinates with the center at 0
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostBoth
open LostTypes LostRandom

variable {r : ℕ}

/-- The vector with sum zero that extends u. -/
def ext (u : Fin r → ℝ) : Fin (r+1) → ℝ := Fin.snoc u (-∑ i, u i)

theorem ext_sum (u : Fin r → ℝ) : ∑ i, ext u i = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [ext]

theorem ext_cut {x : Fin (r+1) → ℝ} (hx : ∑ i, x i = 0) : ext (fun i => x i.castSucc) = x := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.sum_univ_castSucc] at hx
    simp only [ext, Fin.snoc_last]; linarith
  · simp [ext]

theorem ext_cont : Continuous (ext (r := r)) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [ext, Fin.snoc_last]; fun_prop
  · simp only [ext, Fin.snoc_castSucc]; fun_prop

def chart (u : Fin r → ℝ) : Fin (r+1) → ℝ := fun i => 1/((r:ℝ)+1) + ext u i

def flat (p : Fin (r+1) → ℝ) : Fin r → ℝ := fun i => p i.castSucc - 1/((r:ℝ)+1)

theorem center_sum : ∑ _i : Fin (r+1), (1/((r:ℝ)+1)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

theorem chart_sum (u : Fin r → ℝ) : ∑ i, chart u i = 1 := by
  simp only [chart, Finset.sum_add_distrib, ext_sum, center_sum, add_zero]

theorem flat_chart (u : Fin r → ℝ) : flat (chart u) = u := by
  funext i; simp [flat, chart, ext]

theorem chart_flat {p : Fin (r+1) → ℝ} (hp : ∑ i, p i = 1) : chart (flat p) = p := by
  have := ext_cut (x := fun i => p i - 1/((r:ℝ)+1)) (by
    rw [Finset.sum_sub_distrib, center_sum, hp, sub_self])
  funext i
  have h := congrFun this i
  simp only [chart]
  rw [show ext (flat p) i = p i - 1/((r:ℝ)+1) from h]; ring

theorem chart_cont : Continuous (chart (r := r)) :=
  continuous_pi fun i => continuous_const.add ((continuous_apply i).comp ext_cont)
theorem flat_cont : Continuous (flat (r := r)) := by unfold flat; fun_prop

/-- Renaming the slots in linear coordinates. -/
def turnL (σ : Equiv.Perm (Fin (r+1))) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun u i := ext u (σ i.castSucc)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    refine Fin.lastCases ?_ (fun j => ?_) (σ i.castSucc)
    · simp [ext, Finset.sum_add_distrib]; ring
    · simp [ext]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    refine Fin.lastCases ?_ (fun j => ?_) (σ i.castSucc)
    · simp [ext, Finset.mul_sum]
    · simp [ext]

theorem ext_turn (σ : Equiv.Perm (Fin (r+1))) (u : Fin r → ℝ) :
    ext (turnL σ u) = fun i => ext u (σ i) :=
  ext_cut (x := fun i => ext u (σ i)) (by rw [Equiv.sum_comp σ (ext u), ext_sum])

theorem ext_inj : Function.Injective (ext (r := r)) := fun u v h => funext fun i => by
  have := congrFun h i.castSucc
  simpa [ext] using this

theorem turn_turn (σ τ : Equiv.Perm (Fin (r+1))) (u : Fin r → ℝ) :
    turnL τ (turnL σ u) = turnL (σ * τ) u := ext_inj (by
  rw [ext_turn, ext_turn, ext_turn]; rfl)

theorem turn_one (u : Fin r → ℝ) : turnL 1 u = u := ext_inj (by rw [ext_turn]; rfl)

def turn (σ : Equiv.Perm (Fin (r+1))) : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
  LinearEquiv.ofLinear (turnL σ) (turnL σ⁻¹)
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, turn_turn, inv_mul_cancel, turn_one]; rfl)
    (LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, turn_turn, mul_inv_cancel, turn_one]; rfl)

theorem chart_turn (σ : Equiv.Perm (Fin (r+1))) (u : Fin r → ℝ) :
    chart (turn σ u) = fun i => chart u (σ i) := by
  funext i
  exact congrArg (fun x => 1/((r:ℝ)+1) + x) (congrFun (ext_turn σ u) i)

/-- The linear group. -/
def linear (G : Subgroup (Equiv.Perm (Fin (r+1)))) : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) where
  carrier := {g | ∃ σ ∈ G, g = turn σ}
  mul_mem' := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    exact ⟨τ * σ, G.mul_mem hτ hσ, LinearEquiv.ext fun u => turn_turn τ σ u⟩
  one_mem' := ⟨1, G.one_mem, LinearEquiv.ext fun u => (turn_one u).symm⟩
  inv_mem' := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ⁻¹, G.inv_mem hσ, rfl⟩

theorem turn_inj : Function.Injective (turn (r := r)) := fun σ τ h => Equiv.ext fun i => by
  let p : Fin (r+1) → ℝ := Pi.single (σ i) 1
  have hp : ∑ i, p i = 1 := by simp [p]
  have h1 := congrArg (fun g : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) => chart (g (flat p)) i) h
  simp only [chart_turn, chart_flat hp] at h1
  by_contra ne
  simp [p, Pi.single_apply, Ne.symm ne] at h1

variable (G : Subgroup (Equiv.Perm (Fin (r+1))))

def linearEquiv : G ≃ linear G :=
  Equiv.ofBijective (fun σ => ⟨turn σ.1, σ.1, σ.2, rfl⟩)
    ⟨fun σ τ h => Subtype.ext (turn_inj (congrArg Subtype.val h)),
      fun ⟨_, σ, hσ, e⟩ => ⟨⟨σ, hσ⟩, Subtype.ext e.symm⟩⟩

theorem linear_card : Nat.card (linear G) = Nat.card G := (Nat.card_congr (linearEquiv G)).symm

instance : Finite (linear G) := Finite.of_equiv _ (linearEquiv G)

/-- The simplex in linear coordinates. -/
def body (r : ℕ) : Set (Fin r → ℝ) := {u | ∀ i, 0 ≤ chart u i}

theorem flat_body (p : Simplex (Fin (r+1))) : flat p.1 ∈ body r := fun i => by
  rw [chart_flat p.2.2]; exact p.2.1 i

def ofBody {u : Fin r → ℝ} (hu : u ∈ body r) : Simplex (Fin (r+1)) := ⟨chart u, hu, chart_sum u⟩

theorem body_compact : IsCompact (body r) := by
  have := (simplex_compact (ι := Fin (r+1))).image flat_cont
  convert! this using 1
  ext u
  exact ⟨fun h => ⟨chart u, ⟨h, chart_sum u⟩, flat_chart u⟩, by
    rintro ⟨p, hp, rfl⟩; exact flat_body ⟨p, hp⟩⟩

theorem body_center : (0 : Fin r → ℝ) ∈ interior (body r) := by
  refine mem_interior.mpr ⟨{u | ∀ i, 0 < chart u i}, fun u hu i => (hu i).le, ?_, fun i => ?_⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp chart_cont)
  · have : ext (0 : Fin r → ℝ) i = 0 := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ext]
    simp only [chart, this, add_zero]; positivity

theorem body_pos {u : Fin r → ℝ} (hu : u ∈ interior (body r)) (i : Fin (r+1)) : 0 < chart u i := by
  refine lt_of_le_of_ne (interior_subset hu i) fun e => ?_
  have c : Continuous fun t : ℝ => (1+t) • u := by fun_prop
  have near := c.tendsto 0
  simp only [add_zero, one_smul] at near
  obtain ⟨t, ht, t0⟩ := (((near.eventually (isOpen_interior.mem_nhds hu)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  have h1 := interior_subset (s := body r) ht i
  have h2 : ext ((1+t) • u) i = (1+t) * ext u i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ext, Finset.mul_sum]
    · simp [ext]
  simp only [chart, h2] at h1 e
  have h3 : (0:ℝ) < 1/((r:ℝ)+1) := by positivity
  have h4 : ext u i = -(1/((r:ℝ)+1)) := by linarith
  rw [h4] at h1
  have : (0:ℝ) < t * (1/((r:ℝ)+1)) := mul_pos t0 h3
  nlinarith

variable {G}

theorem same_type {p q : Simplex (Fin (r+1))} :
    typeOf G p = typeOf G q ↔ ∃ g ∈ linear G, flat q.1 = g (flat p.1) := by
  constructor
  · intro h
    obtain ⟨σ, hσ, e⟩ : ∃ σ ∈ G, ∀ i, p.1 (σ i) = q.1 i := Quotient.exact h
    refine ⟨turn σ, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [← flat_chart (turn σ (flat p.1)), chart_turn, chart_flat p.2.2]
    congr 1
    exact funext fun i => (e i).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, e⟩
    refine Quotient.sound ⟨σ, hσ, fun i => ?_⟩
    have := congrArg chart e
    rw [chart_turn, chart_flat p.2.2, chart_flat q.2.2] at this
    exact (congrFun this i).symm

/-! ## Polynomials -/

theorem subst_degree {σ τ : Type*} {P : σ → MvPolynomial τ ℝ} (hP : ∀ i, (P i).totalDegree ≤ 1)
    (Q : MvPolynomial σ ℝ) : (MvPolynomial.aeval P Q).totalDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (algebraMap ℝ (MvPolynomial τ ℝ) (Q.coeff m)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left (m i) (hP i))).trans ?_
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hm

theorem subst_eval {σ τ : Type*} (P : σ → MvPolynomial τ ℝ) (Q : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval P Q) = MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) Q := by
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

/-- Coordinates minus the mean. -/
def cutP (i : Fin r) : MvPolynomial (Fin (r+1)) ℝ :=
  MvPolynomial.X i.castSucc - MvPolynomial.C (1/((r:ℝ)+1)) * ∑ j, MvPolynomial.X j

theorem cutP_eval (i : Fin r) (p : Fin (r+1) → ℝ) :
    MvPolynomial.eval p (cutP i) = p i.castSucc - 1/((r:ℝ)+1) * ∑ j, p j := by simp [cutP]

theorem cutP_degree (i : Fin r) : (cutP i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact MvPolynomial.totalDegree_finsetSum_le fun j _ => by simp

theorem to_shown {n : ℕ} {P : Poly r} (hP : P ∈ fixed (linear G) n) :
    ∃ f ∈ shown G n, ∀ p : Simplex (Fin (r+1)), f (typeOf G p) = MvPolynomial.eval (flat p.1) P := by
  let Q := MvPolynomial.aeval cutP P
  obtain ⟨f, hf, ef⟩ := poly_shown G Q fun σ hσ => MvPolynomial.funext fun p => by
    rw [MvPolynomial.eval_rename, subst_eval, subst_eval]
    simp only [cutP_eval]
    let u : Fin r → ℝ := fun i => p i.castSucc - 1/((r:ℝ)+1) * ∑ j, p j
    have eu : ext u = fun i => p i - 1/((r:ℝ)+1) * ∑ j, p j :=
      ext_cut (x := fun i => p i - 1/((r:ℝ)+1) * ∑ j, p j) (by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, center_sum, one_mul, sub_self])
    rw [← hP.2 (turn σ) ⟨σ, hσ, rfl⟩ u]
    congr 2
    funext i
    change _ = ext u (σ i.castSucc)
    rw [eu]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ p]
  refine ⟨f, (shown_report G).mono ((subst_degree cutP_degree P).trans hP.1) hf, fun p => ?_⟩
  rw [ef, subst_eval]
  congr 2
  funext i
  rw [cutP_eval, p.2.2, mul_one]; rfl

/-- The chart as polynomials. -/
def chartP (i : Fin (r+1)) : Poly r := MvPolynomial.C (1/((r:ℝ)+1)) +
  Fin.snoc (α := fun _ => Poly r) (fun i => MvPolynomial.X i) (-∑ i, MvPolynomial.X i) i

theorem chartP_eval (i : Fin (r+1)) (u : Fin r → ℝ) : MvPolynomial.eval u (chartP i) = chart u i := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [chartP, chart, ext]

theorem chartP_degree (i : Fin (r+1)) : (chartP (r := r) i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, MvPolynomial.totalDegree_neg]
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ => by simp
  · simp

theorem of_shown {n : ℕ} {f : C(Types G, ℝ)} (hf : f ∈ shown G n) :
    ∃ P ∈ fixed (linear G) n, ∀ p : Simplex (Fin (r+1)), f (typeOf G p) = MvPolynomial.eval (flat p.1) P := by
  obtain ⟨Q, dQ, iQ, eQ⟩ := hf
  refine ⟨MvPolynomial.aeval chartP Q, ⟨(subst_degree chartP_degree Q).trans dQ, ?_⟩, fun p => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩ u
    rw [subst_eval, subst_eval]
    simp only [chartP_eval, chart_turn]
    conv_rhs => rw [← iQ σ hσ, MvPolynomial.eval_rename]
    rfl
  · rw [eQ, subst_eval]
    simp only [chartP_eval, chart_flat p.2.2]

end FiniteMath.LostBoth
