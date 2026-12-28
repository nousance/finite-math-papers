module

public import Review.LostBothProof.Criteria
public import Review.LostBothProof.Fold

@[expose] public section

/-!
# From orbits to random types
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostBoth
open LostTypes LostTypical
open LostRandom (Poly fixed tip tip_comb tip_cont comb comb_mem comb_eval)

variable {r h : ℕ} {G : Subgroup (Equiv.Perm (Fin (r+1)))} {P : Measure (Simplex (Fin (r+1)))}

theorem type_ne {n : ℕ} {p : Fin h → Simplex (Fin (r+1))}
    (sep : ∀ v : Fin h → ℝ, ∃ Q ∈ fixed (linear G) n, ∀ j, MvPolynomial.eval (flat (p j).1) Q = v j) :
    Function.Injective fun j => typeOf G (p j) := fun i j e => by
  obtain ⟨g, hg, k⟩ := same_type.mp e
  obtain ⟨Q, hQ, eQ⟩ := sep fun l => if l = i then 1 else 0
  by_contra ne
  have h1 := eQ i
  have h2 := eQ j
  rw [k, hQ.2 g hg, h1] at h2
  simp [Ne.symm ne] at h2

/-- Rank conditions that hold at one choice of points hold almost everywhere. -/
theorem jets_open {n : ℕ} {z : Fin h → Fin r → ℝ}
    (hz : ∀ f ∈ fixed (linear G) n, tip z f = 0 → f = 0) :
    ∃ R : MvPolynomial (Fin h × Fin r) ℝ, R ≠ 0 ∧ ∀ y : Fin h → Fin r → ℝ,
      MvPolynomial.eval (fun x => y x.1 x.2) R ≠ 0 → ∀ f ∈ fixed (linear G) n, tip y f = 0 → f = 0 := by
  obtain ⟨N, ⟨b⟩⟩ : ∃ N, Nonempty (Module.Basis (Fin N) ℝ (fixed (linear G) n)) :=
    ⟨_, ⟨Module.finBasis ℝ (fixed (linear G) n)⟩⟩
  let B (i) : Poly r := (b i).1
  have indep (c) (hc : comb B c = 0) : c = 0 := by
    have : ∑ i, c i • b i = 0 := Subtype.ext (by rw [Submodule.coe_sum]; exact hc)
    exact funext fun i => (Fintype.linearIndependent_iff.mp b.linearIndependent) c this i
  have mem (c) : comb B c ∈ fixed (linear G) n := comb_mem _ (fun i => (b i).2) c
  let T (y : Fin h → Fin r → ℝ) : Matrix (Fin h × Option (Fin r)) (Fin N) ℝ := fun x i => tip y (B i) x
  have eT (y) (c) : T y *ᵥ c = tip y (comb B c) := by
    rw [tip_comb]
    funext x
    simp only [Matrix.mulVec, dotProduct, T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_leftInverse_of_injective (T z).mulVecLin
    (LinearMap.ker_eq_bot'.mpr fun c hc => indep c (hz _ (mem c) (by rw [← eT]; exact hc)))
  let E := LinearMap.toMatrix' Λ
  have hE : E * T z = 1 := by
    have := congrArg LinearMap.toMatrix' hΛ
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] at this
  let A : Matrix (Fin h × Option (Fin r)) (Fin N) (MvPolynomial (Fin h × Fin r) ℝ) :=
    fun x m => MvPolynomial.rename (fun i => (x.1, i)) (x.2.elim (B m) fun i => MvPolynomial.pderiv i (B m))
  let R := (E.map MvPolynomial.C * A).det
  have ev (y : Fin h → Fin r → ℝ) : MvPolynomial.eval (fun x => y x.1 x.2) R = (E * T y).det := by
    rw [RingHom.map_det]
    congr 1
    ext a c
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Matrix.map_apply, MvPolynomial.eval_C]
    congr 1
    exact MvPolynomial.eval_rename _ _ _
  refine ⟨R, fun k => ?_, fun y hy f hf hf0 => ?_⟩
  · have := ev z
    rw [k, map_zero, hE, Matrix.det_one] at this
    exact zero_ne_one this
  · have ef : comb B (b.repr ⟨f, hf⟩) = f := by
      have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
      rwa [Submodule.coe_sum] at this
    have c0 : (b.repr ⟨f, hf⟩ : Fin N → ℝ) = 0 := by
      rw [ev] at hy
      refine Matrix.eq_zero_of_mulVec_eq_zero hy ?_
      rw [← Matrix.mulVec_mulVec, eT, ef, hf0, Matrix.mulVec_zero]
    rw [← ef, c0]
    simp [comb]

/-- Almost surely the flat points are interior. -/
theorem flat_interior [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ j, flat (p j).1 ∈ interior (body r) := by
  refine (generic_interior hP).mono fun p hp j => ?_
  refine mem_interior.mpr ⟨{u | ∀ i, 0 < chart u i}, fun u hu i => (hu i).le, ?_, fun i => ?_⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp chart_cont)
  · rw [chart_flat (p j).2.2]; exact (hp j).2 i

/-- Lower bound, almost surely. -/
theorem sure_low (hr : 1 ≤ r) [IsProbabilityMeasure P] (hP : hasDensity P) {n c : ℕ}
    (dim : (n+c+r).choose r < (c+r).choose r + (r+1) * Fintype.card (Stair r (n+c)))
    (many : (Nat.card G)^(r-1) * Fintype.card (Stair r (n+c)) ≤ h) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ((Nat.card G * n : ℕ) : ℕ∞) < size G (blend G p w) := by
  have Z := low_points (G := linear G) (Ω := body r) hr body_center dim
  rw [linear_card] at Z
  obtain ⟨z, hz⟩ := Z
  obtain ⟨R, hR, H⟩ := jets_open hz
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le many
  filter_upwards [(first_map _ j).quasiMeasurePreserving.ae (generic_flat hP hR), flat_interior hP] with p hp inn w hw tw
  have : IsProbabilityMeasure (blend G p w) := mix_law _ hw tw
  refine lt_size (lower hr p hw tw fun f hf pos zero => ?_)
  refine H (fun i => flat (p (Fin.castAdd j i)).1) hp f hf (funext fun ⟨i, o⟩ => ?_)
  cases o with
  | none => exact zero _
  | some l => exact LostRandom.inner_deriv pos (inn _) (zero _) l

/-- A large value has positive probability. -/
theorem likely_high (hr : 1 ≤ r) [IsProbabilityMeasure P] (hP : positiveDensity P) {M : ℕ}
    (many : (Nat.card G)^(r-1) * (M+r).choose r ≤ h) :
    Measure.pi (fun _ : Fin h => P) {p | ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ((2 * Nat.card G * (M+1) : ℕ) : ℕ∞) ≤ size G (blend G p w)} ≠ 0 := by
  have Z := high_points (G := linear G) (Ω := body r) hr body_center M
  rw [linear_card] at Z
  obtain ⟨z, inz, hz⟩ := Z
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le many
  have k0 : 0 < Nat.card G := Nat.card_pos
  have cont : Continuous fun (y : Fin ((Nat.card G)^(r-1) * (M+r).choose r + j) → Fin r → ℝ) i =>
      y (Fin.castAdd j i) := by fun_prop
  have near := cont.tendsto (Fin.append z fun _ => 0)
  rw [show (fun i => Fin.append z (fun _ => (0 : Fin r → ℝ)) (Fin.castAdd j i)) = z from
    funext fun i => by simp] at near
  refine fun h0 => positive_flat hP (x := Fin.append z fun _ => 0) (fun i => ?_) (near.eventually hz)
    (measure_mono_null (fun p hp => ?_) h0)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using inz i
    · simpa using body_center
  · intro w hw tw
    have : IsProbabilityMeasure (blend G p w) := mix_law _ hw tw
    have lt := lt_size (lower (G := G) hr p hw tw (n := 2 * Nat.card G * (M+1) - 1) fun f hf pos zero => by
      refine hp f hf pos fun i => zero _)
    have e : ((2 * Nat.card G * (M+1) : ℕ) : ℕ∞) = ((2 * Nat.card G * (M+1) - 1 : ℕ) : ℕ∞) + 1 := by
      have : 0 < 2 * Nat.card G * (M+1) := by positivity
      exact_mod_cast (Nat.sub_add_cancel this).symm
    rw [e]
    exact Order.add_one_le_of_lt lt

theorem even_weights {h : ℕ} (hh : 0 < h) : ∃ w : Fin h → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 :=
  ⟨fun _ => 1/h, fun _ => by positivity, by simp [hh.ne']⟩

/-- A small value has positive probability. -/
theorem likely_low (hr : 1 ≤ r) [IsProbabilityMeasure P] (hP : positiveDensity P) {n : ℕ} (hn : 2 ≤ n)
    (even : Even n) (few : h ≤ (Nat.card G)^(r-1) * Fintype.card (Stair r n)) :
    Measure.pi (fun _ : Fin h => P) {p | ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size G (blend G p w) ≤ ((Nat.card G * n + r * (Nat.card G - 1) : ℕ) : ℕ∞)} ≠ 0 := by
  have Z := near_points (G := linear G) (Ω := body r) hr body_center body_compact hn even
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le few
  rw [linear_card, e] at Z
  obtain ⟨z, inz, hz⟩ := Z
  intro h0
  refine positive_flat hP inz hz (measure_mono_null (fun p hp => ?_)
    ((first_map h j).quasiMeasurePreserving.preimage_null h0))
  intro w hw tw
  obtain ⟨⟨F, hF, pos, zero⟩, free⟩ := hp
  have hh : 0 < h := by
    by_contra k
    obtain rfl : h = 0 := by omega
    simp at tw
  obtain ⟨w', hw', tw'⟩ := even_weights (h := h + j) (by omega)
  have sep : ∀ v : Fin (h+j) → ℝ, ∃ Q ∈ fixed (linear G) (Nat.card G * n + r * (Nat.card G - 1)),
      ∀ j, MvPolynomial.eval (flat (p j).1) Q = v j := fun v => by
    obtain ⟨Q, hQ, e⟩ := free fun x => v x.1
    exact ⟨Q, hQ, fun j => congrFun e (j, none)⟩
  exact (size_sub p hw tw hw' tw').trans (size_le (upper p hw' tw' hF pos zero (type_ne sep) sep))

/-- One more random type. -/
theorem drop_last [IsProbabilityMeasure P] {Φ : (Fin (h+1) → Simplex (Fin (r+1))) → Prop}
    (H : ∀ᵐ p ∂Measure.pi (fun _ : Fin (h+1) => P), Φ p) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∃ q, (∀ i, q (Fin.castAdd 1 i) = p i) ∧ Φ q := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (h+1) => P) (Fin.last h)).symm
  have h1 := e.quasiMeasurePreserving.ae H
  have h2 := (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin h => P) (ν := P)).quasiMeasurePreserving.ae h1
  refine (Measure.ae_ae_of_ae_prod h2).mono fun p hp => ?_
  obtain ⟨a, ha⟩ := hp.exists
  refine ⟨_, fun i => ?_, ha⟩
  change Fin.insertNth (α := fun _ => Simplex (Fin (r+1))) (Fin.last h) a p i.castSucc = _
  rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]

theorem sure_fewer [IsProbabilityMeasure P] {N : ℕ∞} (j : ℕ) : ∀ h, 0 < h →
    (∀ᵐ p ∂Measure.pi (fun _ : Fin (h+j) => P), ∀ w : Fin (h+j) → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size G (blend G p w) ≤ N) →
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ w : Fin h → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size G (blend G p w) ≤ N := by
  induction j with
  | zero => exact fun h _ H => H
  | succ j ih =>
    intro h hh H
    refine ih h hh ((drop_last H).mono ?_)
    rintro p ⟨q, hq, H⟩ w hw tw
    obtain ⟨w', hw', tw'⟩ := even_weights (h := h + j + 1) (by omega)
    have := size_sub (G := G) q hw tw hw' tw'
    rw [show (fun i => q (Fin.castAdd 1 i)) = p from funext hq] at this
    exact this.trans (H w' hw' tw')

end FiniteMath.LostBoth
