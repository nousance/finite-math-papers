module

public import Review.LostBothProof.Multiple
public import Review.LostBothProof.Lifting

@[expose] public section

/-!
# The sum over the solutions with multiplicity, for all right-hand sides
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostFold
open LostOrbits

variable {r k : ℕ}

abbrev toC : MvPolynomial (Fin r) ℝ →+* CP r := MvPolynomial.map Complex.ofRealHom

variable (c : Fin r → Fin k → Fin r → ℝ)

abbrev cc (i : Fin r) (j : Fin k) (b : Fin r) : ℂ := (c i j b : ℂ)

theorem toC_list (i : Fin r) : (lists c i).map toC = lists (cc c) i := by
  rw [lists, lists, List.map_ofFn]
  congr 1
  funext j
  simp [aff, cc]

theorem toC_full (i : Fin r) : toC (lists c i).prod = (lists (cc c) i).prod := by
  rw [← toC_list, map_list_prod]

theorem toC_piece (a : Fin r → Fin k) : toC (piece (lists c) a) = piece (lists (cc c)) a := by
  simp only [piece, stair, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_list_prod, List.map_take, toC_list]

theorem toC_comp (q : MvPolynomial (Fin r) ℝ) :
    toC (MvPolynomial.aeval (fun i => (lists c i).prod) q) =
      MvPolynomial.aeval (fun i => (lists (cc c) i).prod) (toC q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, toC_full]

theorem cc_det (dc : ∀ σ : Fin r → Fin k, (Matrix.det fun i => c i (σ i)) ≠ 0) (σ : Fin r → Fin k) :
    (Matrix.det fun i => cc c i (σ i)) ≠ 0 := by
  have : (Matrix.det fun i => cc c i (σ i)) = ((Matrix.det fun i => c i (σ i) : ℝ) : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (fun i => c i (σ i) : Mat r)).symm
  rw [this]
  exact Complex.ofReal_ne_zero.mpr (dc σ)

variable {c}

theorem unique_complex (H : Good (lists (cc c)) k) {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty)
    (sol : ∀ y ∈ U, ∃ x : (Fin r → Fin k) → Fin r → ℝ, Function.Injective x ∧
      ∀ σ i, MvPolynomial.eval (x σ) (lists c i).prod = y i)
    (q : (Fin r → Fin k) → CP r)
    (h : ∑ a, piece (lists (cc c)) a * MvPolynomial.aeval (fun i => (lists (cc c) i).prod) (q a) = 0) : q = 0 := by
  funext a
  obtain ⟨u, hu⟩ := ne
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp hU u hu
  refine MvPolynomial.funext_set (fun i => Complex.ofReal '' Metric.ball (u i) ε)
    (fun i => by
      rw [Real.ball_eq_Ioo]
      exact (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn) fun y hy => ?_
  choose v hv ev using fun i => hy i (Set.mem_univ i)
  obtain rfl : (fun i => (v i : ℂ)) = y := funext ev
  have yU : v ∈ U := hε (by rw [ball_pi u ε0]; exact fun i _ => hv i)
  obtain ⟨x, inj, hx⟩ := sol v yU
  let X (σ : Fin r → Fin k) (i : Fin r) : ℂ := (x σ i : ℂ)
  have iX : Function.Injective X := fun σ τ h => inj (funext fun i => Complex.ofReal_injective (congrFun h i))
  have hX (σ i) : MvPolynomial.eval (X σ) (lists (cc c) i).prod = (v i : ℂ) := by
    rw [← hx σ i, lists_prod, lists_prod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [X, cc, dotProduct]
  have : table (k := k) (lists (cc c)) X *ᵥ (fun a => MvPolynomial.eval (fun i => (v i : ℂ)) (q a)) = 0 := funext fun l => by
    have := congrArg (MvPolynomial.eval (X l)) h
    rw [expand_eval q (X l) (fun i => (v i : ℂ)) (hX l), map_zero] at this
    exact this
  have z : (fun a => MvPolynomial.eval (fun i => (v i : ℂ)) (q a)) = 0 := by
    by_contra n
    exact (table_unit H iX hX).ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, n, this⟩)
  simpa using congrFun z a

/-- The ideal of the system F(x) = y. -/
def system (F : Fin r → MvPolynomial (Fin r) ℝ) (y : Fin r → ℂ) : Ideal (CP r) :=
  Ideal.span (Set.range fun i => MvPolynomial.map Complex.ofRealHom (F i) - MvPolynomial.C (y i))

/-- Lemma A.6, Part 2, with multiplicities. -/
theorem trace_everywhere (k0 : 0 < k) (dc : ∀ σ : Fin r → Fin k, (Matrix.det fun i => c i (σ i)) ≠ 0)
    {U : Set (Fin r → ℝ)} (hU : IsOpen U) (ne : U.Nonempty)
    (sol : ∀ y ∈ U, ∃ x : (Fin r → Fin k) → Fin r → ℝ, Function.Injective x ∧
      ∀ σ i, MvPolynomial.eval (x σ) (lists c i).prod = y i)
    {n : ℕ} {f : MvPolynomial (Fin r) ℝ} (hf : f.totalDegree ≤ n) :
    ∃ T : MvPolynomial (Fin r) ℝ, k * T.totalDegree ≤ n ∧ ∀ y : Fin r → ℂ,
      MvPolynomial.eval₂ Complex.ofRealHom y T =
        ∑ᶠ x ∈ {x : Fin r → ℂ | ∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (lists c i).prod = y i},
          (Module.finrank ℂ (localPart (system (fun i => (lists c i).prod) y) x) : ℂ) *
            MvPolynomial.eval₂ Complex.ofRealHom x f := by
  have H := good_lists k0 c dc
  have HC := good_lists k0 (cc c) (cc_det c dc)
  have (b : Fin r → Fin k) := expand H (n := n + ∑ i, (b i : ℕ)) (p := f * piece (lists c) b)
    ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hf (piece_degree H b)))
  choose q e dq using this
  refine ⟨∑ b, q b b, ?_, fun y => ?_⟩
  · have : (∑ b, q b b).totalDegree ≤ n / k := MvPolynomial.totalDegree_finsetSum_le fun b _ => by
      rw [Nat.le_div_iff_mul_le k0, mul_comm]
      rcases dq b b with h | h
      · rw [h]; simp
      · omega
    calc _ ≤ k * (n/k) := Nat.mul_le_mul_left k this
      _ ≤ n := Nat.mul_div_le n k
  let F (i : Fin r) : CP r := (lists (cc c) i).prod
  let I := system (fun i => (lists c i).prod) y
  have eF (i) : MvPolynomial.map Complex.ofRealHom (lists c i).prod = F i := toC_full c i
  have mF (i) : Ideal.Quotient.mk I (F i) = Ideal.Quotient.mk I (MvPolynomial.C (y i)) := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.subset_span ⟨i, by rw [← eF]⟩
  have red (p : CP r) : Ideal.Quotient.mk I (MvPolynomial.aeval F p) =
      Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.eval y p)) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, mF, MvPolynomial.eval_X]
  let E (a : Fin r → Fin k) : CP r ⧸ I := Ideal.Quotient.mk I (piece (lists (cc c)) a)
  have comb (d : (Fin r → Fin k) → CP r) :
      Ideal.Quotient.mk I (∑ a, piece (lists (cc c)) a * MvPolynomial.aeval F (d a)) =
        ∑ a, MvPolynomial.eval y (d a) • E a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, red, scalar, mul_comm]
  have span : ⊤ ≤ Submodule.span ℂ (Set.range E) := fun v _ => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨d, ed, _⟩ := expand HC (le_refl p.totalDegree)
    rw [ed, comb d]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have ind : LinearIndependent ℂ E := by
    rw [Fintype.linearIndependent_iff]
    intro t ht a
    have h1 : Ideal.Quotient.mk I (∑ a, piece (lists (cc c)) a * MvPolynomial.aeval F (MvPolynomial.C (t a))) = 0 := by
      rw [comb, ← ht]; simp
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h1
    choose d ed _ using fun i => expand HC (le_refl (g i).totalDegree)
    have h2 := unique_complex HC hU ne sol
      (fun a => MvPolynomial.C (t a) - ∑ i, d i a * (MvPolynomial.X i - MvPolynomial.C (y i))) (by
        have e1 : ∀ i, g i * (MvPolynomial.map Complex.ofRealHom (lists c i).prod - MvPolynomial.C (y i)) =
            ∑ a, piece (lists (cc c)) a * MvPolynomial.aeval F (d i a * (MvPolynomial.X i - MvPolynomial.C (y i))) := fun i => by
          conv_lhs => rw [ed i]
          rw [Finset.sum_mul, eF]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc]; rfl
        have e2 (a) : piece (lists (cc c)) a * MvPolynomial.aeval F (MvPolynomial.C (t a) -
            ∑ i, d i a * (MvPolynomial.X i - MvPolynomial.C (y i))) =
            piece (lists (cc c)) a * MvPolynomial.aeval F (MvPolynomial.C (t a)) -
              ∑ i, piece (lists (cc c)) a * MvPolynomial.aeval F (d i a * (MvPolynomial.X i - MvPolynomial.C (y i))) := by
          rw [map_sub, map_sum, mul_sub, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun a _ => e2 a).trans ?_
        rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_comm]
        exact hg.symm.trans (Finset.sum_congr rfl fun i _ => e1 i))
    have := congrArg (MvPolynomial.eval y) (congrFun h2 a)
    simpa using this
  let B := Module.Basis.mk ind span
  have fd : FiniteDimensional ℂ (CP r ⧸ I) := Module.Finite.of_basis B
  have eB (a) : B a = E a := Module.Basis.mk_apply _ _ _
  have tr : LinearMap.trace ℂ _ (times I (toC f)) = MvPolynomial.eval₂ Complex.ofRealHom y (∑ b, q b b) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, ← MvPolynomial.eval_map, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, eB]
    have : times I (toC f) (E b) = ∑ a, MvPolynomial.eval y (toC (q b a)) • B a := by
      simp only [eB]
      rw [← comb]
      change Ideal.Quotient.mk I (toC f) * Ideal.Quotient.mk I (piece (lists (cc c)) b) = _
      rw [← map_mul, ← toC_piece, ← map_mul, e b, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul, toC_piece, toC_comp]
    rw [this, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ ne; simp [ne]
    · simp
  rw [← tr, trace_solutions (toC f) {x | ∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (lists c i).prod = y i}
    fun x hx i => ?_]
  · refine finsum_congr fun x => finsum_congr fun _ => ?_
    rw [MvPolynomial.eval_map]
  · have := hx _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [map_sub, MvPolynomial.eval_map, MvPolynomial.eval_C, sub_eq_zero] at this
    exact this

/-- Lemma A.6 for the map constructed in Lemma A.5. -/
theorem lifting_all {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)} [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ F : Fin r → MvPolynomial (Fin r) ℝ, (∀ i, LostOrbits.isInvariant G (F i)) ∧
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
        ∃ T : MvPolynomial (Fin r) ℝ, Nat.card G * T.totalDegree ≤ n ∧ ∀ y : Fin r → ℂ,
          MvPolynomial.eval₂ Complex.ofRealHom y T =
            ∑ᶠ x ∈ {x : Fin r → ℂ | ∀ i, MvPolynomial.eval₂ Complex.ofRealHom x (F i) = y i},
              (Module.finrank ℂ (localPart (system F y) x) : ℂ) * MvPolynomial.eval₂ Complex.ofRealHom x f) ∧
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
            Q.totalDegree ≤ Nat.card G * n + r * (Nat.card G - 1) ∧ LostOrbits.isInvariant G Q ∧
              ∀ z ∈ Z, MvPolynomial.eval z Q = a z ∧
                ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i Q) = d z i) ∧
        ((∀ a : (Fin r → ℝ) → ℝ, ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ n ∧ ∀ y ∈ Y, MvPolynomial.eval y Q = a y) →
          ∀ a : (Fin r → ℝ) → ℝ, ∃ Q : MvPolynomial (Fin r) ℝ,
            Q.totalDegree ≤ Nat.card G * n + r * (Nat.card G - 1) ∧ LostOrbits.isInvariant G Q ∧
              ∀ z ∈ Z, MvPolynomial.eval z Q = a z) := by
  obtain ⟨c, dc, inv, U, oU, nU, hU⟩ := fold (G := G) h0
  obtain ⟨deg, lead, cpx⟩ := over_complex hr c dc hU
  have good := good_lists Nat.card_pos c dc
  refine ⟨fun i => (lists c i).prod, inv, deg, lead, U, oU, nU, cpx, ?_, fun n f df => trace_everywhere Nat.card_pos dc oU nU (fun y hy => by
      obtain ⟨x, h1, h2, _⟩ := hU y hy; exact ⟨x, h1, h2⟩) df, fun n f df => ?_,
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
