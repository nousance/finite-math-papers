module

public import Review.DiagonalFormalProof.Rule
public import Review.DiagonalExpansionProof.Curve
public import Review.DiagonalExpansionProof.Main
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

/-! # Values of the series at real points -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset DiagonalExpansion DiagonalFormal
open scoped Nat Classical

/-- The value at z. -/
def evz (z : ℝ) (f : PowerSeries ℝ) : ℝ := ∑' k, PowerSeries.coeff k f * z ^ k

/-- f(z t). -/
def resc (z : ℝ) (f : PowerSeries ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => PowerSeries.coeff k f * z ^ k

theorem ev_resc (z : ℝ) (f : PowerSeries ℝ) : ev (resc z f) = evz z f := by
  rw [ev, evz]; exact tsum_congr fun k => by rw [resc, PowerSeries.coeff_mk]

theorem resc_mul (z : ℝ) (f g : PowerSeries ℝ) : resc z (f * g) = resc z f * resc z g := by
  ext k
  simp only [resc, PowerSeries.coeff_mk, PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, pow_add]; ring

theorem resc_add (z : ℝ) (f g : PowerSeries ℝ) : resc z (f + g) = resc z f + resc z g := by
  ext k; simp only [resc, PowerSeries.coeff_mk, map_add]; ring

theorem Bd_resc {l z : ℝ} (z0 : 0 ≤ z) (hz : z ≤ l) {f : PowerSeries ℝ} {c : ℝ} (hf : Bd l f c) : Bd 1 (resc z f) c := by
  intro K
  refine le_trans (sum_le_sum fun k _ => ?_) (hf K)
  rw [resc, PowerSeries.coeff_mk, one_pow, mul_one, abs_mul, abs_of_nonneg (pow_nonneg z0 k)]
  gcongr

theorem evz_one (z : ℝ) : evz z 1 = 1 := by
  rw [evz, tsum_eq_single 0 (fun k hk => by rw [PowerSeries.coeff_one, if_neg hk, zero_mul])]; simp

/-- The bounded series. -/
def Sl (l : ℝ) (l0 : 0 ≤ l) : Subalgebra ℝ (PowerSeries ℝ) where
  carrier := {f | ∃ c, Bd l f c}
  mul_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨_, hc.mul l0 hd⟩
  add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨_, hc.add l0 hd⟩
  algebraMap_mem' := fun a => ⟨|a| * 1, by rw [Algebra.algebraMap_eq_smul_one]; exact Bd.smul a Bd.one⟩

/-- Evaluation is a ring map. -/
def phi {l z : ℝ} (l0 : 0 ≤ l) (z0 : 0 ≤ z) (hz : z ≤ l) : Sl l l0 →+* ℝ where
  toFun f := evz z f.1
  map_one' := evz_one z
  map_zero' := by simp [evz]
  map_mul' f g := by
    obtain ⟨c, hc⟩ := f.2; obtain ⟨d, hd⟩ := g.2
    change evz z (f.1 * g.1) = _
    rw [← ev_resc, resc_mul, ev_mul le_rfl (Bd_resc z0 hz hc) (Bd_resc z0 hz hd), ev_resc, ev_resc]
  map_add' f g := by
    obtain ⟨c, hc⟩ := f.2; obtain ⟨d, hd⟩ := g.2
    change evz z (f.1 + g.1) = _
    rw [← ev_resc, resc_add, ev_add le_rfl (Bd_resc z0 hz hc) (Bd_resc z0 hz hd), ev_resc, ev_resc]

theorem phi_smul {l z : ℝ} (l0 : 0 ≤ l) (z0 : 0 ≤ z) (hz : z ≤ l) (c : ℝ) (f : Sl l l0) : phi l0 z0 hz (c • f) = c • phi l0 z0 hz f := by
  change evz z (c • f.1) = c * evz z f.1
  rw [evz, evz, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [map_smul, smul_eq_mul]; ring

theorem map_Rj {ι A A' : Type*} [Fintype ι] [CommRing A] [Algebra ℝ A] [CommRing A'] [Algebra ℝ A'] (b : ι → ι → A) (ψ : A →+* A')
    (hψ : ∀ (c : ℝ) a, ψ (c • a) = c • ψ a) (j : ℕ) : ψ (Rj b j) = Rj (fun u v => ψ (b u v)) j := by
  rw [Rj, Rj]
  split_ifs
  · exact map_one ψ
  · rw [map_sum]; exact sum_congr rfl fun h _ => map_part b ψ hψ _ _

variable {n : ℕ}

/-- B(z) for a number z. -/
def Bz (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (z • blk T) * (1 + z • blk T)⁻¹

theorem X_mem {l : ℝ} (l0 : 0 ≤ l) : (PowerSeries.X : PowerSeries ℝ) ∈ Sl l l0 := by
  refine ⟨l, fun K => ?_⟩
  rw [nrm]
  by_cases h : 1 ∈ range (K + 1)
  · rw [sum_eq_single_of_mem 1 h (fun k _ hk => by rw [PowerSeries.coeff_X, if_neg hk]; simp)]; simp [PowerSeries.coeff_X]
  · rw [sum_eq_zero (fun k hk => by rw [PowerSeries.coeff_X, if_neg (show ¬ k = 1 by rintro rfl; exact h hk)]; simp)]; exact l0

theorem phi_X {l z : ℝ} (l0 : 0 ≤ l) (z0 : 0 ≤ z) (hz : z ≤ l) : phi l0 z0 hz ⟨PowerSeries.X, X_mem l0⟩ = z := by
  change evz z PowerSeries.X = z
  rw [evz, tsum_eq_single 1 (fun k hk => by rw [PowerSeries.coeff_X, if_neg hk, zero_mul])]; simp [PowerSeries.coeff_X]

/-- The value of B. -/
theorem evz_B {T : Matrix (Fin n) (Fin n) ℝ} {l z : ℝ} (l0 : 0 ≤ l) (z0 : 0 ≤ z) (hz : z ≤ l) (hB : ∀ a b, B (blk T) a b ∈ Sl l l0) (a b : Fin n ⊕ Fin n) :
    evz z (B (blk T) a b) = Bz T z a b := by
  have hR : ∀ a b, R (blk T) a b ∈ Sl l l0 := by
    intro a b
    have : R (blk T) a b = (if a = b then 1 else 0) - B (blk T) a b := by rw [B_eq]; ring
    rw [this]
    refine sub_mem ?_ (hB a b)
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  set ψ' := phi l0 z0 hz with hψ
  set r : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a b => evz z (R (blk T) a b) with hr
  have h1 : r * (1 + z • blk T) = 1 := by
    ext a b
    have h : (⟨R (blk T) a b, hR a b⟩ : Sl l l0) + ⟨PowerSeries.X, X_mem l0⟩ * ∑ k, blk T k b • (⟨R (blk T) a k, hR a k⟩ : Sl l l0) =
        if a = b then 1 else 0 := by
      apply Subtype.ext
      have := R_eq (blk T) a b
      split_ifs at this ⊢ with hab <;> simpa using this
    have h' := congrArg ψ' h
    rw [map_add, map_mul, hψ, phi_X, map_sum] at h'
    simp only [phi_smul] at h'
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    have e : ∑ k, r a k * (z • blk T) k b = z * ∑ k, blk T k b • (phi l0 z0 hz ⟨R (blk T) a k, hR a k⟩) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [hr, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      change evz z (R (blk T) a k) * _ = z * (_ * evz z (R (blk T) a k)); ring
    rw [e]; refine h'.trans ?_
    split_ifs
    · exact map_one _
    · exact map_zero _
  have h2 : (1 + z • blk T)⁻¹ = r := Matrix.inv_eq_left_inv h1
  have h3 : (1 + z • blk T) * r = 1 := mul_eq_one_comm.mp h1
  have h4 : Bz T z = 1 - r := by
    rw [Bz, h2, eq_sub_iff_add_eq, ← h3, Matrix.add_mul, Matrix.one_mul, add_comm]
  rw [h4, Matrix.sub_apply, Matrix.one_apply]
  have h5 : (⟨B (blk T) a b, hB a b⟩ : Sl l l0) = (if a = b then 1 else 0) - ⟨R (blk T) a b, hR a b⟩ := by
    apply Subtype.ext
    have := B_eq (blk T) a b
    split_ifs at this ⊢ with hab <;> simpa using this
  have h6 := congrArg ψ' h5
  rw [map_sub] at h6
  refine h6.trans ?_
  congr 1
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- The value of R_j. -/
theorem evz_Rj {T : Matrix (Fin n) (Fin n) ℝ} {l z : ℝ} (l0 : 0 ≤ l) (z0 : 0 ≤ z) (hz : z ≤ l) (hB : ∀ a b, B (blk T) a b ∈ Sl l l0) (j : ℕ) :
    evz z (Rj (B (blk T)) j) = Rj (Bz T z) j := by
  have h1 := map_Rj (fun a b => (⟨B (blk T) a b, hB a b⟩ : Sl l l0)) (Sl l l0).val.toRingHom (fun c a => rfl) j
  have h2 := map_Rj (fun a b => (⟨B (blk T) a b, hB a b⟩ : Sl l l0)) (phi l0 z0 hz) (phi_smul l0 z0 hz) j
  have h3 : (fun u v => phi l0 z0 hz (⟨B (blk T) u v, hB u v⟩ : Sl l l0)) = Bz T z := by
    funext u v; exact evz_B l0 z0 hz hB u v
  rw [h3] at h2
  rw [← h2]
  change _ = evz z ((Sl l l0).val.toRingHom _)
  rw [h1]; rfl

/-! ## Derivatives -/

/-- z d/dz. -/
def th (f : ℝ → ℝ) (z : ℝ) : ℝ := z * deriv f z

theorem Bd_D {s s' : ℝ} (hs : 0 < s) (h : s < s') {f : PowerSeries ℝ} (hf : ∃ c, Bd s' f c) : ∃ c, Bd s (D f) c := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c1, c10, h1⟩ := poly_exp (q := s' / s) (by rwa [one_lt_div hs]) 1
  refine ⟨c1 * c, fun K => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc K) c10.le)
  rw [nrm, nrm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h2 := h1 k
  rw [pow_one, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h2
  rw [coeff_D, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
  calc _ = |PowerSeries.coeff k f| * (k * s ^ k) := by ring
    _ ≤ |PowerSeries.coeff k f| * (c1 * s' ^ k) := by gcongr
    _ = _ := by ring

theorem deriv_evz {s : ℝ} (hs : 0 < s) {f : PowerSeries ℝ} (hf : ∃ c, Bd s f c) {z : ℝ} (hz : z ∈ Set.Ioo 0 s) : z * deriv (fun z => evz z f) z = evz z (D f) := by
  obtain ⟨s1, h1, h2⟩ := exists_between hz.2
  have s10 : 0 < s1 := hz.1.trans h1
  obtain ⟨c, hc⟩ := Bd_D s10 h2 hf
  have S := (hc.summable' s10.le).mul_left s1⁻¹
  obtain ⟨c', hc'⟩ := hf
  have h : HasDerivAt (fun z => ∑' k, PowerSeries.coeff k f * z ^ k) (∑' k, PowerSeries.coeff k f * (k * z ^ (k - 1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (y : ℝ) => PowerSeries.coeff k f * y ^ k)
      (g' := fun (k : ℕ) (y : ℝ) => PowerSeries.coeff k f * (k * y ^ (k - 1))) (t := Set.Ioo 0 s1) (y₀ := z) S isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨hz.1, h1⟩ ?_ ⟨hz.1, h1⟩
    · intro k y _; exact (hasDerivAt_pow k y).const_mul _
    · intro k y hy
      rw [Real.norm_eq_abs, coeff_D, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg (pow_nonneg hy.1.le _)]
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel]
        have : y ^ k ≤ s1 ^ k := pow_le_pow_left₀ hy.1.le hy.2.le k
        calc _ ≤ |PowerSeries.coeff (k + 1) f| * (((k + 1 : ℕ) : ℝ) * s1 ^ k) := by gcongr
          _ = _ := by rw [pow_succ]; field_simp
    · refine Summable.of_norm_bounded (hc'.summable' hs.le) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1.le k)]
      have := pow_le_pow_left₀ hz.1.le hz.2.le k
      gcongr
  have e : deriv (fun z => evz z f) z = ∑' k, PowerSeries.coeff k f * (k * z ^ (k - 1)) := h.deriv
  rw [e, evz, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [coeff_D]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

theorem iter_th {s : ℝ} {f : PowerSeries ℝ} (hf : ∃ c, Bd s f c) {g : ℝ → ℝ} (hg : ∀ z ∈ Set.Ioo 0 s, g z = evz z f) (a : ℕ) :
    ∀ s1, 0 < s1 → s1 < s → (∃ c, Bd s1 (D^[a] f) c) ∧ ∀ z ∈ Set.Ioo 0 s1, th^[a] g z = evz z (D^[a] f) := by
  induction a with
  | zero =>
    intro s1 h0 h1
    obtain ⟨c, hc⟩ := hf
    refine ⟨⟨c, fun K => le_trans (sum_le_sum fun k _ => ?_) (hc K)⟩, fun z hz => hg z ⟨hz.1, hz.2.trans h1⟩⟩
    have := pow_le_pow_left₀ h0.le h1.le k
    simp only [Function.iterate_zero, id]
    gcongr
  | succ a ih =>
    intro s1 h0 h1
    obtain ⟨s2, h2, h3⟩ := exists_between h1
    obtain ⟨b1, b2⟩ := ih s2 (h0.trans h2) h3
    rw [Function.iterate_succ', Function.iterate_succ']
    refine ⟨Bd_D h0 h2 b1, fun z hz => ?_⟩
    have hz2 : z ∈ Set.Ioo 0 s2 := ⟨hz.1, hz.2.trans h2⟩
    rw [Function.comp_apply, th, Function.comp_apply, ← deriv_evz (h0.trans h2) b1 hz2]
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz2] with y hy using b2 y hy

theorem coeff_iter (a k : ℕ) (f : PowerSeries ℝ) : PowerSeries.coeff k (D^[a] f) = (k : ℝ) ^ a * PowerSeries.coeff k f := by
  induction a with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ', Function.comp_apply, coeff_D, ih, pow_succ]; ring

/-- (p(z d/dz) g)(1). -/
def opv (p : Polynomial ℝ) (g : ℝ → ℝ) : ℝ := p.sum fun a c => c * th^[a] g 1

theorem opv_eq {s : ℝ} (hs : 1 < s) {f : PowerSeries ℝ} (hf : ∃ c, Bd s f c) {g : ℝ → ℝ} (hg : ∀ z ∈ Set.Ioo 0 s, g z = evz z f) (p : Polynomial ℝ) :
    (Summable fun k : ℕ => p.eval (k : ℝ) * PowerSeries.coeff k f) ∧ opv p g = ∑' k : ℕ, p.eval (k : ℝ) * PowerSeries.coeff k f := by
  obtain ⟨s1, h1, h2⟩ := exists_between hs
  have h := fun a => iter_th hf hg a s1 (by linarith) h2
  have S : ∀ a, Summable fun k : ℕ => p.coeff a * ((k : ℝ) ^ a * PowerSeries.coeff k f) := by
    intro a
    obtain ⟨c, hc⟩ := (h a).1
    have := (hc.summable h1.le).mul_left (p.coeff a)
    simpa only [coeff_iter] using this
  have e : ∀ k : ℕ, p.eval (k : ℝ) * PowerSeries.coeff k f = ∑ a ∈ p.support, p.coeff a * ((k : ℝ) ^ a * PowerSeries.coeff k f) := by
    intro k
    rw [Polynomial.eval_eq_sum, Polynomial.sum, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [e]
  refine ⟨summable_sum fun a _ => S a, ?_⟩
  rw [Summable.tsum_finsetSum fun a _ => S a, opv, Polynomial.sum]
  refine sum_congr rfl fun a _ => ?_
  rw [(h a).2 1 ⟨one_pos, h1⟩, evz, tsum_mul_left]
  congr 1
  exact tsum_congr fun k => by rw [coeff_iter, one_pow, mul_one]

end DiagonalOrders
