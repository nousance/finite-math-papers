module

public import Review.DiagonalSecondProof.Low

@[expose] public section

/-! # The sums S_p = Σ w_i M_{pi} and T_{p,q} = Σ w_i B_ij M_{pi+qj} -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

def SS (x : Ctx) (a b : ℝ) (p : ℕ) : PowerSeries ℝ := ∑ i, ty x a b i • x.M (single i p)
def TT (x : Ctx) (a b : ℝ) (p q : ℕ) : PowerSeries ℝ := ∑ i, ∑ j, ty x a b i • (x.B i j * x.M (single i p + single j q))
def VV (x : Ctx) (a b : ℝ) (p q : ℕ) : PowerSeries ℝ := ∑ i, ∑ j, ty x a b i • (x.B i j * x.U (single i p + single j q) j)

/-- Σ_j f_j ≤ 2 e if f_j ≤ e s^2. -/
theorem tot (h : Ok A x) (f : x.V → PowerSeries ℝ) {e : ℝ} (hf : ∀ j, x.N (f j) ≤ e * x.s ^ 2) : x.N (∑ j, f j) ≤ 2 * e := by
  refine (N_sum x _ _).trans ((sum_le_sum fun j _ => hf j).trans (le_of_eq ?_))
  rw [card_V h]
  have := h.ns
  linear_combination 2 * e * this

theorem totw (h : Ok A x) (a b : ℝ) (f : x.V → PowerSeries ℝ) {e : ℝ} (hf : ∀ j, x.N (f j) ≤ e * x.s ^ 2) :
    x.N (∑ j, ty x a b j • f j) ≤ 2 * ((|a| + |b|) * e) := by
  refine tot h _ fun j => ?_
  rw [N_smul, mul_assoc]
  exact mul_le_mul (ty_le a b j) (hf j) (N0 x _) (by positivity)

theorem PPsum (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ (a b e : ℝ) (v : x.V → x.V → PowerSeries ℝ), (∀ j k, x.N (v j k) ≤ e * x.s) →
    x.N (∑ j, ∑ k, PP x a b j k * v j k) ≤ c * (|a| + |b|) * e := by
  obtain ⟨c, c0, hc⟩ := PP_row A
  refine ⟨2 * c, by positivity, fun x h a b e v hv => ?_⟩
  have hs := h.s0
  refine (tot h (fun j => ∑ k, PP x a b j k * v j k) (e := c * (|a| + |b|) * e) fun j => ?_).trans (le_of_eq (by ring))
  have e0 : 0 ≤ e * x.s := (N0 x _).trans (hv j j)
  exact (N_sum_mul x _ _ (hv j)).trans ((mul_le_mul_of_nonneg_right (hc x h a b j) e0).trans (le_of_eq (by ring)))

theorem GGsum (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ (a b e : ℝ) (v : x.V → x.V → PowerSeries ℝ), (∀ j k, x.N (v j k) ≤ e) →
    x.N (∑ j, ∑ k, GG x a b j k * v j k) ≤ c * (|a| + |b|) * (x.s * e) := by
  obtain ⟨c, c0, hc⟩ := GG_row A
  refine ⟨2 * c, by positivity, fun x h a b e v hv => ?_⟩
  have hs := h.s0
  refine (tot h (fun j => ∑ k, GG x a b j k * v j k) (e := c * (|a| + |b|) * (x.s * e)) fun j => ?_).trans (le_of_eq (by ring))
  have e0 : 0 ≤ e := (N0 x _).trans (hv j j)
  exact (N_sum_mul x _ _ (hv j)).trans ((mul_le_mul_of_nonneg_right (hc x h a b j) e0).trans (le_of_eq (by ring)))

/-- Σ w_i B_ij v_ij with v small. -/
theorem Bsum (h : Ok A x) (a b e : ℝ) (v : x.V → x.V → PowerSeries ℝ) (hv : ∀ i j, x.N (v i j) ≤ e * x.s ^ 2) :
    x.N (∑ i, ∑ j, ty x a b i • (x.B i j * v i j)) ≤ 2 * CC A * (|a| + |b|) * e := by
  have hC := h.C1
  simp only [← smul_sum]
  refine (totw h a b (fun i => ∑ j, x.B i j * v i j) (e := CC A * e) fun i => ?_).trans (le_of_eq (by ring))
  exact (step_le h i _ (hv i)).trans (le_of_eq (by ring))

/-! ## Identities -/

theorem VV_eq (a b : ℝ) (p q : ℕ) : VV x a b p q = TT x a b p q - VV x a b p (q + 1) := by
  rw [VV, VV, TT, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := U_eq x.S (single i p + single j q) j
  rw [add_assoc, ← single_add] at this
  rw [show x.U (single i p + single j q) j = DiagonalExpansion.U x.S (single i p + single j q) j from rfl, this, mul_sub, smul_sub]

theorem SS_eq (h : Ok A x) (a b : ℝ) (p : ℕ) : SS x a b (p + 1) =
    ∑ i, ty x a b i • ((p : PowerSeries ℝ) * (x.B i i * x.M (single i (p - 1)))) + VV x a b p 2 := by
  rw [SS, VV, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [single_add, show x.M (single i p + single i 1) = DiagonalExpansion.M x.S (single i p + single i 1) from rfl,
    rec1 x.S h.sm.sym h.sm.row i i p, smul_add, smul_sum]

theorem TT1_eq (h : Ok A x) (a b : ℝ) (p : ℕ) : TT x a b 1 p = ∑ j, (p : PowerSeries ℝ) * (PP x a b j j * x.M (single j (p - 1))) +
    ∑ j, ∑ k, PP x a b j k * x.U (single j p + single k 2) k := by
  rw [TT, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : ∀ i, ty x a b i • (x.B i j * x.M (single i 1 + single j p)) =
      (p : PowerSeries ℝ) * (ty x a b i • (x.B i j * x.B i j) * x.M (single j (p - 1))) +
        ∑ k, ty x a b i • (x.B i j * x.B i k) * x.U (single j p + single k 2) k := fun i => by
    rw [add_comm, show x.M (single j p + single i 1) = DiagonalExpansion.M x.S (single j p + single i 1) from rfl,
      rec1 x.S h.sm.sym h.sm.row i j p, mul_add, smul_add, mul_sum, smul_sum]
    congr 1
    · simp only [smul_mul_assoc, mul_smul_comm]; congr 1; ring
    · refine sum_congr rfl fun k _ => ?_
      simp only [smul_mul_assoc]; congr 1; ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← sum_mul]; rfl

theorem VV_le (A : ℝ) (p q : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ,
    x.N (VV x a b p (q + 1)) ≤ c * (|a| + |b|) * x.s ^ (2 * ((p + q) / 2)) * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A (p + (q + 1))
  refine ⟨2 * |CC A| * c1, by positivity, fun x h a b => ?_⟩
  have hC := h.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ CC A)]
  refine (Bsum h a b (c1 * x.s ^ (2 * ((p + q) / 2)) * x.Y) (fun i j => x.U (single i p + single j (q + 1)) j) fun i j => ?_).trans
    (le_of_eq (by ring))
  refine ((h1 x h _ (dg2 _ _ _ _)).2 j).trans (le_of_eq ?_)
  rw [show 2 * ((p + (q + 1) + 1) / 2) = 2 * ((p + q) / 2) + 2 by omega, pow_add]; ring

/-! ## T_{1,p} -/

theorem PM_le (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ,
    x.N (∑ j, PP x a b j j * x.M (single j p)) ≤ c * (|a| + |b|) * x.s ^ (2 * ((p + 1) / 2)) * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A p
  refine ⟨2 * CC A ^ 2 * c1, by positivity, fun x h a b => ?_⟩
  refine (tot h _ (e := CC A ^ 2 * (|a| + |b|) * (c1 * x.s ^ (2 * ((p + 1) / 2)) * x.Y)) fun j => ?_).trans (le_of_eq (by ring))
  exact (N_mul_le x (PP_ent h a b j j) (h1 x h _ (dg1 _ _)).1).trans (le_of_eq (by ring))

theorem T1p (A : ℝ) (p : ℕ) (hp : 3 ≤ p) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ,
    x.N (TT x a b 1 p - (p : PowerSeries ℝ) * ∑ j, PP x a b j j * x.M (single j (p - 1))) ≤ c * (|a| + |b|) * x.s ^ 5 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A (p + 2)
  obtain ⟨c2, c20, h2⟩ := PPsum A
  refine ⟨c2 * c1, by positivity, fun x h a b => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hs1 := h.s1
  rw [TT1_eq h, mul_sum, add_sub_cancel_left]
  refine (h2 x h a b (c1 * x.s ^ 5 * x.Y) _ fun j k => ?_).trans (le_of_eq (by ring))
  refine ((h1 x h _ (dg2 _ _ _ _)).2 k).trans ?_
  have : x.s ^ (2 * ((p + 2 + 1) / 2)) ≤ x.s ^ 6 := pow_le_pow_of_le_one hs.le hs1 (by omega)
  calc _ ≤ c1 * x.s ^ 6 * x.Y := by gcongr
    _ = _ := by ring

theorem T12s (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, x.N (TT x a b 1 2) ≤ c * (|a| + |b|) * x.s ^ 3 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := size A 4
  obtain ⟨c2, c20, h2⟩ := PPsum A
  obtain ⟨c3, c30, h3⟩ := M1s A
  refine ⟨4 * CC A ^ 2 * c3 + c2 * c1, by positivity, fun x h a b => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hs1 := h.s1
  rw [TT1_eq h]
  have t2 := h2 x h a b (c1 * x.s ^ 3 * x.Y) (fun j k => x.U (single j 2 + single k 2) k) fun j k =>
    ((h1 x h _ (dg2 _ _ _ _)).2 k).trans (le_of_eq (by norm_num; ring))
  have t1 := tot h (fun j => ((2 : ℕ) : PowerSeries ℝ) * (PP x a b j j * x.M (single j (2 - 1))))
    (e := 2 * (CC A ^ 2 * (|a| + |b|) * (c3 * x.s ^ 4 * x.Y))) fun j => by
      rw [N_nat]
      have := N_mul_le x (PP_ent h a b j j) (h3 x h j)
      push_cast
      calc _ ≤ 2 * (CC A ^ 2 * (|a| + |b|) * x.s ^ 2 * (c3 * x.s ^ 4 * x.Y)) := by gcongr
        _ = _ := by ring
  refine (N_add x _ _).trans ((add_le_add t1 t2).trans ?_)
  have p : x.s ^ 4 ≤ x.s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  calc _ = 4 * CC A ^ 2 * c3 * (|a| + |b|) * x.s ^ 4 * x.Y + c2 * c1 * (|a| + |b|) * x.s ^ 3 * x.Y := by ring
    _ ≤ 4 * CC A ^ 2 * c3 * (|a| + |b|) * x.s ^ 3 * x.Y + c2 * c1 * (|a| + |b|) * x.s ^ 3 * x.Y := by gcongr
    _ = _ := by ring

/-- 2 Σ_jk P_jk B_jk^2. -/
def HH (x : Ctx) (a b : ℝ) : PowerSeries ℝ := ∑ j, ∑ k, PP x a b j k * (2 * (x.B j k * x.B j k))

theorem PP_ker (h : Ok A x) (a b : ℝ) (j : x.V) : ∑ k, PP x a b j k * x.c k = 0 := by
  simp only [PP, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have : ∀ k, ty x a b i • (x.B i j * x.B i k) * x.c k = ty x a b i • (x.B i j * (x.B i k * x.c k)) := fun k => by
    rw [smul_mul_assoc, mul_assoc]
  simp only [this, ← smul_sum, ← mul_sum]; rw [c_ker' h, mul_zero, smul_zero]

theorem T12 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, x.N (TT x a b 1 2 - HH x a b * x.F) ≤ c * (|a| + |b|) * x.s ^ 5 * x.Y := by
  obtain ⟨c1, c10, h1⟩ := M22 A
  obtain ⟨c2, c20, h2⟩ := PPsum A
  obtain ⟨c3, c30, h3⟩ := M1s A
  obtain ⟨c4, c40, h4⟩ := PP_diag A
  refine ⟨4 * c4 * c3 + c2 * c1, by positivity, fun x h a b => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hs1 := h.s1
  have t2 := h2 x h a b (c1 * x.s ^ 5 * x.Y)
    (fun j k => x.U (single j 2 + single k 2) k - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) fun j k =>
      ((h1 x h j k).2).trans (le_of_eq (by ring))
  have t1 := tot h (fun j => ((2 : ℕ) : PowerSeries ℝ) * ((PP x a b j j - ty x (pa x b) (pb x a) j • mo 1 2) * x.M (single j 1)))
    (e := 2 * (c4 * (|a| + |b|) * x.s ^ 2 * (c3 * x.s ^ 4 * x.Y))) fun j => by
      rw [N_nat]
      have := N_mul_le x (h4 x h a b j) (h3 x h j)
      push_cast
      calc _ ≤ 2 * (c4 * (|a| + |b|) * x.s ^ 4 * (c3 * x.s ^ 4 * x.Y)) := by gcongr
        _ = _ := by ring
  have z1 : ∑ j, ((2 : ℕ) : PowerSeries ℝ) * ((ty x (pa x b) (pb x a) j • mo 1 2) * x.M (single j 1)) = 0 := by
    have := M_ker h (pa x b) (pb x a) 0
    rw [← mul_sum]
    have e : ∀ j, (ty x (pa x b) (pb x a) j • mo 1 2) * x.M (single j 1) = mo 1 2 * (ty x (pa x b) (pb x a) j • x.M (0 + single j 1)) := fun j => by
      rw [zero_add, smul_mul_assoc, mul_smul_comm]
    simp only [e]; rw [← mul_sum, this, mul_zero, mul_zero]
  have z2 : ∑ j, ∑ k, PP x a b j k * (x.c j * x.c k * x.F) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have : ∀ k, PP x a b j k * (x.c j * x.c k * x.F) = (PP x a b j k * x.c k) * (x.c j * x.F) := fun k => by ring
    simp only [this]; rw [← sum_mul, PP_ker h, zero_mul]
  have e : TT x a b 1 2 - HH x a b * x.F = ∑ j, ((2 : ℕ) : PowerSeries ℝ) * ((PP x a b j j - ty x (pa x b) (pb x a) j • mo 1 2) * x.M (single j 1)) +
      ∑ j, ∑ k, PP x a b j k * (x.U (single j 2 + single k 2) k - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) := by
    have e1 : ∑ j, ∑ k, PP x a b j k * (x.U (single j 2 + single k 2) k - (x.c j * x.c k + 2 * (x.B j k * x.B j k)) * x.F) =
        ∑ j, ∑ k, PP x a b j k * x.U (single j 2 + single k 2) k - HH x a b * x.F := by
      rw [HH, ← sub_zero (∑ j, ∑ k, PP x a b j k * x.U _ k - _), ← z2]
      simp only [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    have e2 : ∑ j, ((2 : ℕ) : PowerSeries ℝ) * ((PP x a b j j - ty x (pa x b) (pb x a) j • mo 1 2) * x.M (single j 1)) =
        ∑ j, ((2 : ℕ) : PowerSeries ℝ) * (PP x a b j j * x.M (single j (2 - 1))) := by
      rw [← sub_zero (∑ j, ((2 : ℕ) : PowerSeries ℝ) * (PP x a b j j * _)), ← z1, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [show 2 - 1 = 1 from rfl]; ring
    rw [e1, e2, TT1_eq h]; ring
  rw [e]
  refine (N_add x _ _).trans ((add_le_add t1 t2).trans ?_)
  have p : x.s ^ 6 ≤ x.s ^ 5 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  calc _ = 4 * c4 * c3 * (|a| + |b|) * x.s ^ 6 * x.Y + c2 * c1 * (|a| + |b|) * x.s ^ 5 * x.Y := by ring
    _ ≤ 4 * c4 * c3 * (|a| + |b|) * x.s ^ 5 * x.Y + c2 * c1 * (|a| + |b|) * x.s ^ 5 * x.Y := by gcongr
    _ = _ := by ring

end DiagonalSecond
