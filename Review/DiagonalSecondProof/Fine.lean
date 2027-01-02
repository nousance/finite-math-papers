module

public import Review.DiagonalSecondProof.Tri

@[expose] public section

/-! # T_{p,q} with p ≥ 2, unweighted -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

def XA (x : Ctx) (p q : ℕ) : PowerSeries ℝ := ∑ i, ∑ j, x.B i j * (x.B i i * x.M (single i p + single j q))
def XQ (x : Ctx) (p q : ℕ) : PowerSeries ℝ := ∑ i, ∑ j, x.B i j * (x.B i j * x.M (single i p + single j q))
def XK (x : Ctx) (p q : ℕ) : PowerSeries ℝ := ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * x.U (single i p + single j q + single l 2) l)
def KM (x : Ctx) (q r : ℕ) : PowerSeries ℝ := ∑ i, ∑ j, ∑ l, x.B i j * (x.B i l * x.M (single i 1 + single j (q + 1) + single l (r + 1)))
def KQ (x : Ctx) (q r : ℕ) : PowerSeries ℝ :=
  ∑ i, ∑ j, ∑ l, ∑ t, x.B i j * (x.B i l * (x.B i t * x.U (single j (q + 1) + single l (r + 1) + single t 2) t))

theorem ty11 (h : Ok A x) (i j : x.V) : ty x 1 1 i • x.B i j = x.B i j := by
  have s : ∀ k, ty x 1 1 i * x.S i k = x.S i k := fun k => by
    rcases i with i | i <;> rcases k with k | k <;> simp [ty, Ctx.S, blk, h.bin.off]
  ext l
  simp only [map_smul, Ctx.B, DiagonalExpansion.B, PowerSeries.coeff_mk, smul_eq_mul]
  rcases l with _ | l
  · simp
  · rw [if_neg (by omega), npow, pow_succ' x.S, Matrix.mul_apply, mul_sum, ← sum_neg_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    linear_combination -((-1 : ℝ) ^ (l + 1) * (x.S ^ l) k j) * s k

theorem ty11' (h : Ok A x) (i j : x.V) (f : PowerSeries ℝ) : ty x 1 1 i • (x.B i j * f) = x.B i j * f := by
  rw [← smul_mul_assoc, ty11 h]

theorem TT11 (h : Ok A x) (p q : ℕ) : TT x 1 1 p q = ∑ i, ∑ j, x.B i j * x.M (single i p + single j q) := by
  simp only [TT, ty11' h]

theorem swap (h : Ok A x) (f : x.V → x.V → PowerSeries ℝ) : ∑ i, ∑ j, x.B i j * f i j = ∑ i, ∑ j, x.B i j * f j i := by
  rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [B_sym h j i]

theorem TT_swap (h : Ok A x) (p q : ℕ) : TT x 1 1 p q = TT x 1 1 q p := by
  rw [TT11 h, TT11 h, swap h]; simp only [add_comm]

theorem TTrec (h : Ok A x) (p q : ℕ) : TT x 1 1 (p + 2) (q + 1) =
    ((p + 1 : ℕ) : PowerSeries ℝ) * XA x p (q + 1) + ((q + 1 : ℕ) : PowerSeries ℝ) * XQ x (p + 1) q + XK x (p + 1) (q + 1) := by
  rw [TT11 h, XA, XQ, XK]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e := rec2g h i j i p q
  rw [show (single i (p + 1) + single j (q + 1) + single i 1 : x.V →₀ ℕ) = single i (p + 2) + single j (q + 1) by
    rw [show p + 2 = p + 1 + 1 by ring, single_add i (p + 1)]; abel] at e
  rw [e, mul_add, mul_add, mul_sum]; ring_nf

/-- Σ B_ij v_ij, unweighted. -/
theorem Bsum1 (h : Ok A x) (e : ℝ) (v : x.V → x.V → PowerSeries ℝ) (hv : ∀ i j, x.N (v i j) ≤ e * x.s ^ 2) :
    x.N (∑ i, ∑ j, x.B i j * v i j) ≤ 4 * CC A * e := by
  have := Bsum h 1 1 e v hv
  simp only [ty11' h] at this
  exact this.trans (le_of_eq (by rw [abs_one]; ring))

theorem E11 (x : Ctx) (k : ℕ) (c : ℝ) : E x 1 1 k c = 2 * c * x.s ^ k * x.Y := by unfold E; rw [abs_one]; ring

theorem killl (h : Ok A x) (g : x.V → PowerSeries ℝ) : ∑ i, ∑ j, x.B i j * (x.c i * g j) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have : ∀ i, x.B i j * (x.c i * g j) = (x.B j i * x.c i) * g j := fun i => by rw [B_sym h i j]; ring
  simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]

theorem killr (h : Ok A x) (g : x.V → PowerSeries ℝ) : ∑ i, ∑ j, x.B i j * (g i * x.c j) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have : ∀ j, x.B i j * (g i * x.c j) = (x.B i j * x.c j) * g i := fun j => by ring
  simp only [this]; rw [← sum_mul, c_ker' h, zero_mul]

theorem XA02 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (XA x 0 2) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := M2c A
  obtain ⟨c2, c20, h2⟩ := B_diag A
  refine ⟨2 * |CC A| * (c2 * c1), by positivity, fun x h => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x
  have e : XA x 0 2 = ∑ i, ∑ j, x.B i j * ((x.B i i - x.c i) * (x.M (single j 2) - x.c j * x.F)) := by
    have z1 := killl h fun j => x.M (single j 2) - x.c j * x.F
    have z2 := killr h fun i => x.B i i * x.F
    rw [XA, ← sub_zero (∑ i, ∑ j, _), ← z1, ← sub_zero (∑ i, ∑ j, _ - _), ← z2]
    simp only [← sum_sub_distrib, Finsupp.single_zero, zero_add]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  refine (Bsum1 h (c2 * c1 * x.s ^ 6 * x.Y) _ fun i j => (N_mul_le x (h2 x h i) (h1 x h j)).trans (le_of_eq (by ring))).trans ?_
  refine (le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity))
  rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring

theorem XA0 (A : ℝ) (q : ℕ) (hq : 3 ≤ q) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (XA x 0 q) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A q
  obtain ⟨c2, c20, h2⟩ := B_diag A
  refine ⟨2 * |CC A| * (c2 * c1), by positivity, fun x h => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x
  have e : XA x 0 q = ∑ i, ∑ j, x.B i j * ((x.B i i - x.c i) * x.M (single j q)) := by
    have z1 := killl h fun j => x.M (single j q)
    rw [XA, ← sub_zero (∑ i, ∑ j, _), ← z1]
    simp only [← sum_sub_distrib, Finsupp.single_zero, zero_add]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  have p : x.s ^ (2 * ((q + 1) / 2)) ≤ x.s ^ 4 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (Bsum1 h (c2 * c1 * x.s ^ 6 * x.Y) _ fun i j => (N_mul_le x (h2 x h i) (h1 x h _ (dg1 j q)).1).trans ?_).trans ?_
  · calc _ ≤ c2 * x.s ^ 4 * (c1 * x.s ^ 4 * x.Y) := by gcongr
      _ = _ := by ring
  refine (le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity))
  rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring

theorem XA1 (A : ℝ) (q : ℕ) (hq : 2 ≤ q) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x →
    x.N (XA x 1 q - mo 1 2 * TT x (ca x) (cb x) 1 q) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A (1 + q)
  obtain ⟨c2, c20, h2⟩ := B_diag A
  refine ⟨2 * |CC A| * (c2 * c1), by positivity, fun x h => ?_⟩
  have hC := h.C1; have hs := h.s0; have hY := Y0 x
  have e : XA x 1 q - mo 1 2 * TT x (ca x) (cb x) 1 q = ∑ i, ∑ j, x.B i j * ((x.B i i - x.c i) * x.M (single i 1 + single j q)) := by
    rw [XA, TT]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [c_ty h, mul_smul_comm, sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm]; congr 2; ring
  rw [e]
  have p : x.s ^ (2 * ((1 + q + 1) / 2)) ≤ x.s ^ 4 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (Bsum1 h (c2 * c1 * x.s ^ 6 * x.Y) _ fun i j => (N_mul_le x (h2 x h i) (h1 x h _ (dg2 i j 1 q)).1).trans ?_).trans ?_
  · calc _ ≤ c2 * x.s ^ 4 * (c1 * x.s ^ 4 * x.Y) := by gcongr
      _ = _ := by ring
  refine (le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity))
  rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring

/-! ## Squares -/

theorem XQ1 (A : ℝ) (q : ℕ) (hq : 2 ≤ q) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x →
    x.N (XQ x 1 q - x.p • (mo 1 1 * TT x 1 1 1 q)) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A (1 + q)
  obtain ⟨c2, c20, h2⟩ := Er_l1 A
  refine ⟨c2 * c1, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x
  have z : ∑ i, ∑ j, χ x j i • (mo x.q 2 * x.M (single i 1 + single j q)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have := M_ker h (Sum.elim (fun _ => 0) (fun _ => 1) j) (Sum.elim (fun i => act x.m i) (fun _ => 0) j) (single j q)
    have e : ∀ i, χ x j i • (mo x.q 2 * x.M (single i 1 + single j q)) = mo x.q 2 * (χ x j i • x.M (single j q + single i 1)) := fun i => by
      rw [mul_smul_comm, add_comm]
    simp only [e, ← mul_sum]
    rw [show ∑ i, χ x j i • x.M (single j q + single i 1) = 0 from this, mul_zero]
  have e : XQ x 1 q - x.p • (mo 1 1 * TT x 1 1 1 q) = ∑ j, ∑ i, Er x i j * x.M (single i 1 + single j q) := by
    rw [XQ, TT11 h, sum_comm (f := fun j i => Er x i j * _), ← sub_zero (∑ i, ∑ j, _ - _), ← z]
    simp only [mul_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, sqB h]
    simp only [add_mul, smul_mul_assoc, mul_assoc]; abel
  rw [e]
  have p : x.s ^ (2 * ((1 + q + 1) / 2)) ≤ x.s ^ 4 := pow_le_pow_of_le_one hs.le h.s1 (by omega)
  refine (tot h _ (e := c2 * c1 * x.s ^ 5 * x.Y) fun j => ?_).trans (le_of_eq (by rw [E11]; ring))
  refine (N_sum_mul x _ _ (b := c1 * x.s ^ 4 * x.Y) fun i => ((h1 x h _ (dg2 i j 1 q)).1).trans (by gcongr)).trans ?_
  calc _ ≤ c2 * x.s ^ 3 * (c1 * x.s ^ 4 * x.Y) := mul_le_mul_of_nonneg_right (h2 x h j) (by positivity)
    _ = _ := by ring

theorem XQ_swap (h : Ok A x) (p q : ℕ) : XQ x p q = XQ x q p := by
  rw [XQ, XQ, swap h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [B_sym h j i, add_comm]

theorem XQ12 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (XQ x 1 2) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := XQ1 A 2 le_rfl
  obtain ⟨c2, c20, h2⟩ := T12s A
  refine ⟨c1 + 4 * |A| * c2, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hA := h.A1
  have t : x.N (x.p • (mo 1 1 * TT x 1 1 1 2)) ≤ E x 1 1 5 (4 * |A| * c2) := by
    rw [N_smul]
    refine (mul_le_mul (p_le h) (N_mul_le x (N_mo x 1 1) (h2 x h 1 1)) (N0 x _) (by positivity)).trans (le_of_eq ?_)
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ A)]; norm_num; ring
  have := N_add x (XQ x 1 2 - x.p • (mo 1 1 * TT x 1 1 1 2)) (x.p • (mo 1 1 * TT x 1 1 1 2))
  rw [sub_add_cancel] at this
  rw [← E_add]; exact this.trans (add_le_add (h1 x h) t)

theorem XQ13 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x →
    x.N (XQ x 1 3 - x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x 1 1 j j * x.c j)) * x.F) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := XQ1 A 3 (by norm_num)
  obtain ⟨c2, c20, h2⟩ := T1p A 3 le_rfl
  obtain ⟨c3, c30, h3⟩ := M2c A
  refine ⟨c1 + 4 * |A| * (c2 + 6 * |CC A| ^ 2 * c3), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hA := h.A1; have hC := h.C1
  have p1 := natm x 3 (PPd h 1 1 _ _ (h3 x h))
  have e1 : TT x 1 1 1 3 - ((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x 1 1 j j * x.c j) * x.F =
      (TT x 1 1 1 3 - ((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x 1 1 j j * x.M (single j (3 - 1))) +
        ((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x 1 1 j j * (x.M (single j 2) - x.c j * x.F) := by
    have : ∑ j, PP x 1 1 j j * (x.M (single j 2) - x.c j * x.F) = ∑ j, PP x 1 1 j j * x.M (single j 2) - (∑ j, PP x 1 1 j j * x.c j) * x.F := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]; norm_num; ring
  have t0 : x.N (TT x 1 1 1 3 - ((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x 1 1 j j * x.c j) * x.F) ≤ E x 1 1 3 (c2 + 6 * |CC A| ^ 2 * c3) := by
    rw [e1, ← E_add]
    refine (N_add x _ _).trans (add_le_add ((h2 x h 1 1).trans (E_mono h 1 1 (show 3 ≤ 5 by norm_num) c20)) ?_)
    refine (p1.trans (le_of_eq ?_)).trans (E_mono h 1 1 (show 3 ≤ 4 by norm_num) (by positivity))
    rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; norm_num; ring
  have t : x.N (x.p • (mo 1 1 * (TT x 1 1 1 3 - ((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x 1 1 j j * x.c j) * x.F))) ≤
      E x 1 1 5 (4 * |A| * (c2 + 6 * |CC A| ^ 2 * c3)) := by
    rw [N_smul]
    refine (mul_le_mul (p_le h) (N_mul_le x (N_mo x 1 1) t0) (N0 x _) (by positivity)).trans (le_of_eq ?_)
    rw [E11, E11, abs_of_nonneg (by linarith : 0 ≤ A)]; norm_num; ring
  have e : XQ x 1 3 - x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, PP x 1 1 j j * x.c j)) * x.F =
      (XQ x 1 3 - x.p • (mo 1 1 * TT x 1 1 1 3)) + x.p • (mo 1 1 * (TT x 1 1 1 3 - ((3 : ℕ) : PowerSeries ℝ) * (∑ j, PP x 1 1 j j * x.c j) * x.F)) := by
    rw [mul_sub, smul_sub, smul_mul_assoc, mul_assoc (mo 1 1)]; abel
  rw [e, ← E_add]
  exact (N_add x _ _).trans (add_le_add (h1 x h) t)

theorem XQ11 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x →
    x.N (XQ x 1 1 - (∑ i, ∑ j, x.B i j * (x.B i j * x.B i j)) * x.F) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := size A 3
  obtain ⟨c2, c20, h2⟩ := GGsum A
  refine ⟨c2 * c1, by positivity, fun x h => ?_⟩
  have e : XQ x 1 1 - (∑ i, ∑ j, x.B i j * (x.B i j * x.B i j)) * x.F = ∑ i, ∑ t, GG x 1 1 i t * x.U (single i 1 + single t 2) t := by
    have r : ∀ i j, x.M (single i 1 + single j 1) = x.B i j * x.F + ∑ t, x.B j t * x.U (single i 1 + single t 2) t := fun i j => by
      have := rec1 x.S h.sm.sym h.sm.row j i 1
      rw [show x.M _ = DiagonalExpansion.M x.S _ from rfl, this, B_sym h i j]; simp
    have g : ∀ i t, GG x 1 1 i t * x.U (single i 1 + single t 2) t = ∑ j, x.B i j * (x.B i j * (x.B j t * x.U (single i 1 + single t 2) t)) := fun i t => by
      rw [GG, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ty11' h, B_sym h j i]; ring
    rw [XQ, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [g]
    rw [sum_comm, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [r, ← mul_sum, ← mul_sum]; ring
  rw [e]
  refine (h2 x h 1 1 (c1 * x.s ^ 4 * x.Y) _ fun i t => ((h1 x h _ (dg2 _ _ _ _)).2 t).trans (le_of_eq (by norm_num))).trans (le_of_eq ?_)
  rw [E11]; norm_num; ring

theorem XQ22 (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x →
    x.N (XQ x 2 2 - (∑ i, ∑ j, x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j)))) * x.F) ≤ E x 1 1 5 c := by
  obtain ⟨c1, c10, h1⟩ := M22 A
  refine ⟨2 * |CC A| ^ 2 * c1, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hY := Y0 x; have hC := h.C1
  have e : XQ x 2 2 - (∑ i, ∑ j, x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j)))) * x.F =
      ∑ i, ∑ j, x.B i j * (x.B i j * (x.M (single i 2 + single j 2) - (x.c i * x.c j + 2 * (x.B i j * x.B i j)) * x.F)) := by
    simp only [XQ, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  refine (Bsum1 h (CC A * c1 * x.s ^ 6 * x.Y) _ fun i j => (N_mul_le x (B_ent h i j) (h1 x h i j).1).trans (le_of_eq (by ring))).trans ?_
  refine (le_of_eq ?_).trans (E_mono h 1 1 (show 5 ≤ 6 by norm_num) (by positivity))
  rw [E11, abs_of_nonneg (by linarith : 0 ≤ CC A)]; ring

end DiagonalSecond
