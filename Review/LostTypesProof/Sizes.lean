module

public import Review.LostTypesProof.Reports
public import FiniteMath.LostLabels.Curve

@[expose] public section

/-!
# Groups that contain the symmetries of a polygon on all slots
-/

noncomputable section
open MeasureTheory Finset Polynomial
open scoped Classical
namespace LostTypes

variable {ι : Type*} [Fintype ι]

theorem tells_bounded_iff (G : Subgroup (Equiv.Perm ι)) (h n : ℕ) :
    (∀ μ ν : Measure (Types G), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      LostPrinciple.atMost h μ → LostPrinciple.atMost h ν →
      (∀ x : Fin n → ι, ∫ t, chance G x t ∂μ = ∫ t, chance G x t ∂ν) → μ = ν) ↔
    LostPrinciple.tellsBounded (shown G) h n := by
  constructor
  · exact fun H μ ν pμ pν aμ aν e => H μ ν pμ pν aμ aν ((reports_iff G n μ ν).mpr e)
  · exact fun H μ ν pμ pν aμ aν e => H μ ν pμ pν aμ aν ((reports_iff G n μ ν).mp e)

theorem tells_any_iff (G : Subgroup (Equiv.Perm ι)) (h n : ℕ) :
    (∀ μ ν : Measure (Types G), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      LostPrinciple.atMost h μ →
      (∀ x : Fin n → ι, ∫ t, chance G x t ∂μ = ∫ t, chance G x t ∂ν) → μ = ν) ↔
    LostPrinciple.tellsAny (shown G) h n := by
  constructor
  · exact fun H μ ν pμ pν aμ e => H μ ν pμ pν aμ ((reports_iff G n μ ν).mpr e)
  · exact fun H μ ν pμ pν aμ e => H μ ν pμ pν aμ ((reports_iff G n μ ν).mp e)

/-- Types that polynomials separate are closed points. -/
theorem singletons {G : Subgroup (Equiv.Perm ι)} {β : ℕ}
    (sep : LostPrinciple.separates (shown G) β) : MeasurableSingletonClass (Types G) := by
  have : T1Space (Types G) := by
    refine ⟨fun x => ?_⟩
    have : ({x} : Set (Types G)) = ⋂ f ∈ shown G β, {y | f y = f x} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl f _
        rfl
      · intro H
        by_contra ne
        obtain ⟨f, hf, k⟩ := sep y x ne
        exact k (H f hf)
    rw [this]
    exact isClosed_biInter fun f _ => isClosed_eq f.continuous continuous_const
  infer_instance

theorem poly_waves (φ : ι → ℝ) (P : MvPolynomial ι ℝ) :
    (fun θ => MvPolynomial.eval (LostLabels.point univ φ θ) P) ∈ LostLabels.waves P.totalDegree := by
  have : (fun θ => MvPolynomial.eval (LostLabels.point univ φ θ) P) =
      ∑ m ∈ P.support, P.coeff m • fun θ => ∏ i, LostLabels.point univ φ θ i ^ m i := by
    funext θ
    simp [MvPolynomial.eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  obtain ⟨y, hy⟩ := monomial_trials (m : ι → ℕ)
  simp only [← hy]
  refine LostLabels.waves_mono ?_ (LostLabels.product_waves univ φ y)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

/-- If G contains the rotations and the reflections of a regular polygon formed by all N slots,
and the invariants of degree N separate types, the sizes are N(2h−1) and 2Nh. -/
theorem polygon_sizes (G : Subgroup (Equiv.Perm ι)) {N : ℕ} [NeZero N] (hN : 2 ≤ N) (e : ι ≃ ZMod N)
    (turn : (e.trans (Equiv.addRight 1)).trans e.symm ∈ G)
    (flip : (e.trans (Equiv.neg _)).trans e.symm ∈ G)
    (sep : LostPrinciple.separates (shown G) N) (h : ℕ) (hh : 0 < h) (n : ℕ) :
    IsLeast {d | LostPrinciple.separates (shown G) d} N ∧
    (LostPrinciple.tellsBounded (shown G) h n ↔ N * (2*h-1) ≤ n) ∧
    (LostPrinciple.tellsAny (shown G) h n ↔ 2*N*h ≤ n) := by
  have pos : 0 < N := by omega
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have card : (univ : Finset ι).card = N := by
    rw [Finset.card_univ, Fintype.card_congr e, ZMod.card]
  let φ : ι → ℝ := fun i => 2*Real.pi/N*((e i).val : ℝ)
  have val (i : ι) (θ : ℝ) :
      LostLabels.point univ φ θ i = (1 + Real.cos (θ + 2*Real.pi/N*((e i).val : ℝ)))/N := by
    simp only [LostLabels.point, Finset.mem_univ, ite_true, card, φ]
  have tturn (θ : ℝ) : (fun i => LostLabels.point univ φ θ (((e.trans (Equiv.addRight 1)).trans e.symm) i))
      = LostLabels.point univ φ (θ + 2*Real.pi/N) := by
    funext i
    rw [val, val]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_addRight]
    have v : (e i + 1).val = ((e i).val + 1) % N := by
      have h1 := ZMod.val_add (e i) 1
      rw [h1, Nat.add_mod, ZMod.val_one_eq_one_mod]
      simp
    rw [v, LostLabels.cos_mod N _ pos]
    congr 3
    push_cast
    ring
  have tflip (θ : ℝ) : (fun i => LostLabels.point univ φ θ (((e.trans (Equiv.neg _)).trans e.symm) i))
      = LostLabels.point univ φ (-θ) := by
    funext i
    rw [val, val]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.neg_apply]
    have v : (-(e i)).val = (N - (e i).val) % N := ZMod.neg_val' _
    rw [v, LostLabels.cos_mod N _ pos, Nat.cast_sub (ZMod.val_lt _).le]
    have e' : θ + 2*Real.pi/N*((N:ℝ) - ((e i).val : ℝ)) =
        -(-θ + 2*Real.pi/N*((e i).val : ℝ)) + 2*Real.pi := by
      field_simp
      ring
    rw [e', Real.cos_add_two_pi, Real.cos_neg]
  have mem (θ : ℝ) : (∀ i, 0 ≤ LostLabels.point univ φ θ i) ∧ ∑ i, LostLabels.point univ φ θ i = 1 := by
    constructor
    · intro i
      rw [val]
      have := Real.neg_one_le_cos (θ + 2*Real.pi/N*((e i).val : ℝ))
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · simp only [val]
      rw [Equiv.sum_comp e fun s : ZMod N => (1 + Real.cos (θ + 2*Real.pi/N*(s.val : ℝ)))/N]
      have e3 : ∑ s : ZMod N, (1 + Real.cos (θ + 2*Real.pi/N*(s.val : ℝ)))/N =
          ∑ s ∈ range N, (1 + Real.cos (θ + 2*Real.pi/N*(s : ℝ)))/N := by
        refine Finset.sum_nbij' (fun s => s.val) (fun s => (s : ZMod N)) ?_ ?_ ?_ ?_ ?_
        · intro s _
          exact Finset.mem_range.mpr (ZMod.val_lt s)
        · intro s _
          exact Finset.mem_univ _
        · intro s _
          exact ZMod.natCast_zmod_val s
        · intro s hs
          exact ZMod.val_cast_of_lt (Finset.mem_range.mp hs)
        · intro s _
          rfl
      rw [e3, ← Finset.sum_div, Finset.sum_add_distrib]
      have z := LostLabels.cos_sum_zero (k := 1) pos (by
        intro h
        have := Nat.le_of_dvd one_pos h
        omega) θ
      have z' : ∑ s ∈ range N, Real.cos (θ + 2*Real.pi/N*(s:ℝ)) = 0 := by
        rw [← z]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        push_cast
        ring
      rw [z']
      simp [hN']
  let q (θ : ℝ) : Simplex ι := ⟨LostLabels.point univ φ θ, mem θ⟩
  -- every member of `A n` is a polynomial in cos Nθ
  have poly {n : ℕ} {f : C(Types G, ℝ)} (hf : f ∈ shown G n) :
      ∃ g : ℝ[X], g.natDegree ≤ n/N ∧ ∀ θ, f (typeOf G (q θ)) = g.eval (Real.cos (N*θ)) := by
    obtain ⟨P, dP, iP, eP⟩ := hf
    have w := poly_waves φ P
    have re (σ : Equiv.Perm ι) (hσ : σ ∈ G) (p : ι → ℝ) :
        MvPolynomial.eval (fun i => p (σ i)) P = MvPolynomial.eval p P := by
      conv_rhs => rw [← iP σ hσ, MvPolynomial.eval_rename]
      rfl
    obtain ⟨g, dg, eg⟩ := LostLabels.symmetric_poly pos w
      (fun θ => by rw [← tturn, re _ turn]) (fun θ => by rw [← tflip, re _ flip])
    exact ⟨g, dg.trans (Nat.div_le_div_right dP), fun θ => by rw [eP, ← eg]⟩
  let a (k : ℕ) : Types G := typeOf G (q (Real.pi*LostLabels.step k/N))
  let x (k : ℕ) : ℝ := Real.cos (Real.pi*LostLabels.step k)
  have ax {n : ℕ} {f : C(Types G, ℝ)} (hf : f ∈ shown G n) :
      ∃ g : ℝ[X], g.natDegree ≤ n/N ∧ ∀ k, f (a k) = g.eval (x k) := by
    obtain ⟨g, dg, eg⟩ := poly hf
    refine ⟨g, dg, fun k => ?_⟩
    rw [eg]
    congr 2
    field_simp
  have injx : Function.Injective x := by
    intro j k h
    have pi := Real.pi_pos
    have hj := LostLabels.step_mem j
    have hk := LostLabels.step_mem k
    have := Real.injOn_cos (x₁ := Real.pi*LostLabels.step j) (x₂ := Real.pi*LostLabels.step k)
      ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩ ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩ h
    exact LostLabels.step_mono.injective (mul_left_cancel₀ pi.ne' this)
  have inja : Function.Injective a := by
    intro j k h
    -- the smallest cosine multiple: all entries of one vector are entries of the other
    obtain ⟨σ, hσ, hp⟩ := Quotient.exact h
    have h1 := hp (e.symm 0)
    change LostLabels.point univ φ _ _ = LostLabels.point univ φ _ _ at h1
    rw [val, val, div_left_inj₀ hN', add_right_inj] at h1
    simp only [Equiv.apply_symm_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h1
    obtain ⟨g, _, eg⟩ := LostLabels.cos_poly N
    refine injx ?_
    change Real.cos _ = Real.cos _
    have bj : Real.pi*LostLabels.step j = N*(Real.pi*LostLabels.step j/N) := by field_simp
    have bk : Real.pi*LostLabels.step k = N*(Real.pi*LostLabels.step k/N) := by field_simp
    rw [bk, eg, ← h1, ← eg]
    have : N*(Real.pi*LostLabels.step j/N + 2*Real.pi/N*((e (σ (e.symm 0))).val : ℝ)) =
        Real.pi*LostLabels.step j + ((e (σ (e.symm 0))).val : ℝ)*(2*Real.pi) := by
      field_simp
    rw [this, Real.cos_add_nat_mul_two_pi]
  -- some member of `A N` is affine and not constant in x
  obtain ⟨f, hf, ne⟩ := sep (a 0) (a 1) (fun h => zero_ne_one (inja h))
  obtain ⟨l, dl, el⟩ := ax hf
  rw [Nat.div_self pos] at dl
  have l1 : l.coeff 1 ≠ 0 := by
    intro h0
    apply ne
    have : l = C (l.coeff 0) := by
      refine eq_C_of_natDegree_eq_zero ?_
      by_contra k
      have : l.natDegree = 1 := by omega
      rw [← this] at h0
      exact k (by rw [leadingCoeff_eq_zero.mp h0, natDegree_zero])
    rw [el, el, this, eval_C, eval_C]
  have xf (k : ℕ) : x k = (C (l.coeff 1)⁻¹ * (X - C (l.coeff 0))).eval (f (a k)) := by
    rw [el, eq_X_add_C_of_natDegree_le_one dl]
    simp [l1]
  have line (M : ℕ) : ∃ Z : Finset (Types G), Z.card = M ∧ LostPrinciple.inLine (shown G) N Z := by
    refine ⟨(range M).image a, by rw [Finset.card_image_of_injective _ inja, card_range], f, hf,
      fun n g hg => ?_⟩
    obtain ⟨r, dr, er⟩ := ax hg
    refine ⟨r.comp (C (l.coeff 1)⁻¹ * (X - C (l.coeff 0))), ?_, ?_⟩
    · rw [natDegree_comp]
      refine le_trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 1)) (by simpa using dr)
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
    · intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [eval_comp, ← xf, er]
  have := singletons sep
  have bd (h : ℕ) (hh : 0 < h) := (LostPrinciple.bounded_sharp (shown_report G) pos sep hh).mpr (line _)
  refine ⟨⟨sep, fun d hd => ?_⟩, bd h hh n, LostPrinciple.any_sharp (shown_report G) pos sep hh (line _) n⟩
  have := (bd 1 one_pos d).mp (LostPrinciple.bounded_enough (shown_report G) hd (by omega))
  omega

end LostTypes
