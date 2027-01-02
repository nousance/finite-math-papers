module

public import Review.DiagonalSecondProof.Coarse

@[expose] public section

/-! # S_2, S_3 and S_4 up to errors s^3 -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- The leading parts of S_2, S_3, S_4. -/
def t2 (x : Ctx) (a b : ℝ) : PowerSeries ℝ := ∑ j, ty x a b j • x.B j j - ((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x a b j j * x.c j
def t3 (x : Ctx) (a b : ℝ) : PowerSeries ℝ := ∑ i, ∑ j, ty x a b i • (x.B i j * (2 * (x.B i j * x.B i j)))
def t4 (x : Ctx) (a b : ℝ) : PowerSeries ℝ := ∑ i, ty x a b i • (((3 : ℕ) : PowerSeries ℝ) * (x.c i * x.c i))

/-- c z^k times the bound. -/
def E (x : Ctx) (a b : ℝ) (k : ℕ) (c : ℝ) : ℝ := c * (|a| + |b|) * x.s ^ k * x.Y

theorem E_add (a b : ℝ) (k : ℕ) (c d : ℝ) : E x a b k c + E x a b k d = E x a b k (c + d) := by unfold E; ring

theorem E_mono (h : Ok A x) (a b : ℝ) {k l : ℕ} (hk : k ≤ l) {c : ℝ} (hc : 0 ≤ c) : E x a b l c ≤ E x a b k c := by
  have hY := Y0 x
  have := pow_le_pow_of_le_one h.s0.le h.s1 hk
  unfold E; gcongr

theorem E0 (h : Ok A x) (a b : ℝ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ E x a b k c := by
  have := Y0 x; have := h.s0; unfold E; positivity

theorem natm (x : Ctx) (k : ℕ) {f : PowerSeries ℝ} {e : ℝ} (hf : x.N f ≤ e) : x.N ((k : PowerSeries ℝ) * f) ≤ k * e := by
  rw [N_nat]; exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem VVc (A : ℝ) (p q k : ℕ) (hk : k ≤ 2 * ((p + q) / 2)) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ,
    x.N (VV x a b p (q + 1)) ≤ E x a b k c := by
  obtain ⟨c, c0, hc⟩ := VV_le A p q
  exact ⟨c, c0, fun x h a b => (hc x h a b).trans (E_mono h a b hk c0)⟩

/-- Σ_j PP_jj v_j with v small. -/
theorem PPd (h : Ok A x) (a b e : ℝ) (v : x.V → PowerSeries ℝ) (hv : ∀ j, x.N (v j) ≤ e) :
    x.N (∑ j, PP x a b j j * v j) ≤ 2 * CC A ^ 2 * (|a| + |b|) * e := by
  refine (tot h _ (e := CC A ^ 2 * (|a| + |b|) * e) fun j => ?_).trans (le_of_eq (by ring))
  exact (N_mul_le x (PP_ent h a b j j) (hv j)).trans (le_of_eq (by ring))

/-- The expansion of S_2 with four terms. -/
theorem S2_eq (h : Ok A x) (a b : ℝ) : SS x a b 2 = (∑ j, ty x a b j • x.B j j) * x.F + (TT x a b 1 2 - TT x a b 1 3 + TT x a b 1 4 - TT x a b 1 5 + VV x a b 1 6) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, SS_eq h, VV_eq, VV_eq, VV_eq, VV_eq, sum_mul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp [smul_mul_assoc]
  · ring

theorem coarse2 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, x.N (SS x a b 2 - t2 x a b * x.F) ≤ E x a b 3 c := by
  obtain ⟨c1, c10, h1⟩ := T12s A
  obtain ⟨c2, c20, h2⟩ := T1p A 3 (by norm_num)
  obtain ⟨c3, c30, h3⟩ := T1p A 4 (by norm_num)
  obtain ⟨c4, c40, h4⟩ := T1p A 5 (by norm_num)
  obtain ⟨c5, c50, h5⟩ := VVc A 1 5 3 (by norm_num)
  obtain ⟨c6, c60, h6⟩ := M2c A
  obtain ⟨c7, c70, h7⟩ := PM_le A 3
  obtain ⟨c8, c80, h8⟩ := PM_le A 4
  refine ⟨c1 + (3 * (2 * CC A ^ 2 * c6) + c2) + (4 * c7 + c3) + (5 * c8 + c4) + c5, by positivity, fun x h a b => ?_⟩
  have e : SS x a b 2 - t2 x a b * x.F = TT x a b 1 2 -
      (((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x a b j j * (x.M (single j 2) - x.c j * x.F)) + (TT x a b 1 3 - ((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x a b j j * x.M (single j (3 - 1)))) +
      (((4 : ℕ) : PowerSeries ℝ) * (∑ j, PP x a b j j * x.M (single j 3)) + (TT x a b 1 4 - ((4 : ℕ) : PowerSeries ℝ) * ∑ j, PP x a b j j * x.M (single j (4 - 1)))) -
      (((5 : ℕ) : PowerSeries ℝ) * (∑ j, PP x a b j j * x.M (single j 4)) + (TT x a b 1 5 - ((5 : ℕ) : PowerSeries ℝ) * ∑ j, PP x a b j j * x.M (single j (5 - 1)))) + VV x a b 1 6 := by
    rw [S2_eq h, t2]
    have : ∑ j, PP x a b j j * (x.M (single j 2) - x.c j * x.F) = ∑ j, PP x a b j j * x.M (single j 2) - (∑ j, PP x a b j j * x.c j) * x.F := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]; norm_num; ring
  have hs := h.s0; have hY := Y0 x
  have b1 : x.N (TT x a b 1 2) ≤ E x a b 3 c1 := h1 x h a b
  have b2 := (natm x 3 (PPd h a b _ _ (h6 x h)))
  have b2' : x.N (((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x a b j j * (x.M (single j 2) - x.c j * x.F))) ≤ E x a b 3 (3 * (2 * CC A ^ 2 * c6)) :=
    (b2.trans (le_of_eq (by unfold E; push_cast; ring))).trans (E_mono h a b (show 3 ≤ 4 by norm_num) (by positivity))
  have b3 := (h2 x h a b).trans (E_mono h a b (show 3 ≤ 5 by norm_num) c20)
  have b4 : x.N (((4 : ℕ) : PowerSeries ℝ) * (∑ j, PP x a b j j * x.M (single j 3))) ≤ E x a b 3 (4 * c7) :=
    ((natm x 4 (h7 x h a b)).trans (le_of_eq (by unfold E; push_cast; ring))).trans (E_mono h a b (show 3 ≤ 4 by norm_num) (by positivity))
  have b5 := (h3 x h a b).trans (E_mono h a b (show 3 ≤ 5 by norm_num) c30)
  have b6 : x.N (((5 : ℕ) : PowerSeries ℝ) * (∑ j, PP x a b j j * x.M (single j 4))) ≤ E x a b 3 (5 * c8) :=
    ((natm x 5 (h8 x h a b)).trans (le_of_eq (by unfold E; push_cast; norm_num; ring))).trans (E_mono h a b (show 3 ≤ 4 by norm_num) (by positivity))
  have b7 := (h4 x h a b).trans (E_mono h a b (show 3 ≤ 5 by norm_num) c40)
  rw [e]
  simp only [← E_add]
  refine (N_add x _ _).trans (add_le_add ((N_sub x _ _).trans (add_le_add ((N_add x _ _).trans (add_le_add ((N_sub x _ _).trans (add_le_add b1 ?_)) ?_)) ?_)) (h5 x h a b))
  · exact (N_add x _ _).trans (add_le_add b2' b3)
  · exact (N_add x _ _).trans (add_le_add b4 b5)
  · exact (N_add x _ _).trans (add_le_add b6 b7)

theorem coarse3 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, x.N (SS x a b 3 - t3 x a b * x.F) ≤ E x a b 3 c := by
  obtain ⟨c1, c10, h1⟩ := M1s A
  obtain ⟨c2, c20, h2⟩ := M22 A
  refine ⟨4 * |CC A| * c1 + 2 * |CC A| * c2, by positivity, fun x h a b => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1
  have z : ∑ i, ∑ j, ty x a b i • (x.B i j * (x.c i * x.c j * x.F)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have : ∀ j, ty x a b i • (x.B i j * (x.c i * x.c j * x.F)) = ty x a b i • ((x.c i * x.F) * (x.B i j * x.c j)) := fun j => by congr 1; ring
    simp only [this]; rw [← smul_sum, ← mul_sum, c_ker' h, mul_zero, smul_zero]
  have e : SS x a b 3 - t3 x a b * x.F = ∑ i, ty x a b i • (((2 : ℕ) : PowerSeries ℝ) * (x.B i i * x.M (single i 1))) +
      ∑ i, ∑ j, ty x a b i • (x.B i j * (x.U (single i 2 + single j 2) j - (x.c i * x.c j + 2 * (x.B i j * x.B i j)) * x.F)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, SS_eq h, add_sub_assoc, t3, VV]
    congr 1
    rw [← sub_zero (∑ i, ∑ j, ty x a b i • (x.B i j * x.U (single i 2 + single j 2) j) - _), ← z]
    simp only [sum_mul, ← sum_sub_distrib, smul_mul_assoc, ← smul_sub]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by congr 1; ring
  rw [e]
  have b1 := totw h a b (fun i => ((2 : ℕ) : PowerSeries ℝ) * (x.B i i * x.M (single i 1))) (e := 2 * (CC A * (c1 * x.s ^ 4 * x.Y))) fun i =>
    (natm x 2 (N_mul_le x (B_ent h i i) (h1 x h i))).trans (le_of_eq (by push_cast; ring))
  have b2 := Bsum h a b (c2 * x.s ^ 4 * x.Y) (fun i j => x.U (single i 2 + single j 2) j - (x.c i * x.c j + 2 * (x.B i j * x.B i j)) * x.F)
    fun i j => ((h2 x h i j).2).trans (le_of_eq (by ring))
  refine (N_add x _ _).trans ((add_le_add b1 b2).trans ((le_of_eq ?_).trans (E_mono h a b (show 3 ≤ 4 by norm_num) (by positivity))))
  rw [abs_of_nonneg (by linarith : 0 ≤ CC A)]; unfold E; ring

theorem coarse4 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ a b : ℝ, x.N (SS x a b 4 - t4 x a b * x.F) ≤ E x a b 3 c := by
  obtain ⟨c1, c10, h1⟩ := M2c A
  obtain ⟨c2, c20, h2⟩ := B_diag A
  obtain ⟨c3, c30, h3⟩ := VVc A 3 1 3 (by norm_num)
  obtain ⟨c4, c40, h4⟩ := size A 2
  refine ⟨6 * (c2 * c4 + 32 * |A| * c1) + c3, by positivity, fun x h a b => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1; have hA := h.A1
  have e : SS x a b 4 - t4 x a b * x.F = ∑ i, ty x a b i • (((3 : ℕ) : PowerSeries ℝ) * ((x.B i i - x.c i) * x.M (single i 2) +
      x.c i * (x.M (single i 2) - x.c i * x.F))) + VV x a b 3 2 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, SS_eq h, add_sub_right_comm, t4, sum_mul, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, ← smul_sub]; congr 1
    rw [show 3 - 1 = 2 from rfl]; ring
  rw [e]
  have b1 := totw h a b (fun i => ((3 : ℕ) : PowerSeries ℝ) * ((x.B i i - x.c i) * x.M (single i 2) + x.c i * (x.M (single i 2) - x.c i * x.F)))
    (e := 3 * ((c2 * c4 + 32 * |A| * c1) * x.s ^ 4 * x.Y)) fun i => by
      refine (natm x 3 ((N_add x _ _).trans (add_le_add (N_mul_le x (h2 x h i) (h4 x h _ (dg1 _ _)).1) (N_mul_le x (c_le h i) (h1 x h i))))).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith : 0 ≤ A)]; norm_num; ring
  have b1' : 2 * ((|a| + |b|) * (3 * ((c2 * c4 + 32 * |A| * c1) * x.s ^ 4 * x.Y))) ≤ E x a b 3 (6 * (c2 * c4 + 32 * |A| * c1)) :=
    (le_of_eq (by unfold E; ring)).trans (E_mono h a b (show 3 ≤ 4 by norm_num) (by positivity))
  rw [← E_add]
  exact (N_add x _ _).trans (add_le_add (b1.trans b1') (h3 x h a b))

end DiagonalSecond
