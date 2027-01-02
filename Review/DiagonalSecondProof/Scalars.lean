module

public import Review.DiagonalSecondProof.Total

@[expose] public section

/-! # The explicit part of the logarithmic derivative as a polynomial in z, up to s^5 -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

/-- f = g + O(s^5). -/
def Eq5 (A : ℝ) (f g : Ctx → PowerSeries ℝ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (f x - g x) ≤ c * x.s ^ 5

theorem Eq5.add {f g f' g' : Ctx → PowerSeries ℝ} (h1 : Eq5 A f g) (h2 : Eq5 A f' g') : Eq5 A (fun x => f x + f' x) (fun x => g x + g' x) := by
  obtain ⟨c, c0, h1⟩ := h1; obtain ⟨d, d0, h2⟩ := h2
  refine ⟨c + d, by positivity, fun x h => ?_⟩
  rw [add_mul, show f x + f' x - (g x + g' x) = (f x - g x) + (f' x - g' x) by ring]
  exact (N_add x _ _).trans (add_le_add (h1 x h) (h2 x h))

theorem Eq5.sub {f g f' g' : Ctx → PowerSeries ℝ} (h1 : Eq5 A f g) (h2 : Eq5 A f' g') : Eq5 A (fun x => f x - f' x) (fun x => g x - g' x) := by
  obtain ⟨c, c0, h1⟩ := h1; obtain ⟨d, d0, h2⟩ := h2
  refine ⟨c + d, by positivity, fun x h => ?_⟩
  rw [add_mul, show f x - f' x - (g x - g' x) = (f x - g x) - (f' x - g' x) by ring]
  exact (N_sub x _ _).trans (add_le_add (h1 x h) (h2 x h))

theorem Eq5.nat (k : ℕ) {f g : Ctx → PowerSeries ℝ} (h1 : Eq5 A f g) : Eq5 A (fun x => (k : PowerSeries ℝ) * f x) (fun x => (k : PowerSeries ℝ) * g x) := by
  obtain ⟨c, c0, h1⟩ := h1
  refine ⟨k * c, by positivity, fun x h => ?_⟩
  rw [← mul_sub, mul_assoc]; exact natm x k (h1 x h)

theorem Eq5.trans {f g k : Ctx → PowerSeries ℝ} (h1 : Eq5 A f g) (h2 : Eq5 A g k) : Eq5 A f k := by
  obtain ⟨c, c0, h1⟩ := h1; obtain ⟨d, d0, h2⟩ := h2
  refine ⟨c + d, by positivity, fun x h => ?_⟩
  rw [add_mul, show f x - k x = (f x - g x) + (g x - k x) by ring]
  exact (N_add x _ _).trans (add_le_add (h1 x h) (h2 x h))

theorem Eq5.of_eq {f g : Ctx → PowerSeries ℝ} (h1 : ∀ x, Ok A x → f x = g x) : Eq5 A f g :=
  ⟨0, le_rfl, fun x h => by rw [h1 x h, sub_self, N_zero]; simp⟩

theorem Eq5.of_le {f g : Ctx → PowerSeries ℝ} (k : ℕ) (hk : 5 ≤ k) (h1 : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.N (f x - g x) ≤ c * x.s ^ k) : Eq5 A f g := by
  obtain ⟨c, c0, h1⟩ := h1
  exact ⟨c, c0, fun x h => (h1 x h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.s0.le h.s1 hk) c0)⟩

/-- Multiplication by z^2. -/
theorem Eq5.mo2 {f g : Ctx → PowerSeries ℝ} (h1 : Eq5 A f g) : Eq5 A (fun x => mo 1 2 * f x) (fun x => mo 1 2 * g x) := by
  obtain ⟨c, c0, h1⟩ := h1
  refine ⟨16 * c, by positivity, fun x h => ?_⟩
  rw [← mul_sub]
  exact (N_mul_le x (N_mo x 1 2) (h1 x h)).trans (le_of_eq (by rw [abs_one]; ring))

/-- tr S^k and Σ (S^2)_ij^3. -/
def tS (x : Ctx) (k : ℕ) : ℝ := ∑ j, (x.S ^ k) j j
def K3 (x : Ctx) : ℝ := ∑ i, ∑ j, (x.S ^ 2) i j ^ 3

/-- Rows of two remainders. -/
theorem rowsum2 (h : Ok A x) (f g : x.V → x.V → ℝ) (hf0 : ∀ i j, 0 ≤ f i j) (hg0 : ∀ i j, 0 ≤ g i j) {c d : ℝ} (c0 : 0 ≤ c) (d0 : 0 ≤ d) (k l : ℕ)
    (hf : ∀ i, ∑ j, f i j ^ 2 ≤ c * x.s ^ (2 * k)) (hg : ∀ i, ∑ j, g i j ^ 2 ≤ d * x.s ^ (2 * l)) :
    ∑ i, ∑ j, f i j * g i j ≤ 2 * x.n * (√(c * d) * x.s ^ (k + l)) := by
  have hs := h.s0
  have r : ∀ i ∈ univ, ∑ j, f i j * g i j ≤ √(c * d) * x.s ^ (k + l) := fun i _ => by
    refine (abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => (le_abs_self _).trans h)
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul (hf i) (hg i) (sum_nonneg fun _ _ => by positivity) (by positivity)).trans (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact (sum_le_sum r).trans (le_of_eq (card_V h _))

/-- B_jj to higher order. -/
theorem B_jj (j : x.V) : x.B j j = x.c j + mo (-(x.S ^ 4) j j) 4 + mo (-(x.S ^ 6) j j) 6 + Rem x 7 j j ∧
    x.B j j = x.c j + mo (-(x.S ^ 4) j j) 4 + Rem x 5 j j := by
  have h1 : x.B j j = x.c j + Rem x 3 j j := by
    rw [B_same (same_self j), Rem1_split, Ctx.c]; congr 1; exact Rem_same (same_self j) 1
  have h2 : Rem x 3 j j = mo (-(x.S ^ 4) j j) 4 + Rem x 5 j j := by
    rw [Rem_succ, Rem_same (same_self j) 2]; norm_num
  have h3 : Rem x 5 j j = mo (-(x.S ^ 6) j j) 6 + Rem x 7 j j := by
    rw [Rem_succ, Rem_same (same_self j) 3]; norm_num
  constructor
  · rw [h1, h2, h3]; ring
  · rw [h1, h2]; ring

theorem c_mo (j : x.V) : x.c j = mo (-(x.S ^ 2) j j) 2 := rfl

theorem trB (A : ℝ) : Eq5 A (fun x => ∑ j, x.B j j) (fun x => mo (-tS x 2) 2 + mo (-tS x 4) 4 + mo (-tS x 6) 6) := by
  obtain ⟨c, c0, hc⟩ := Rem_ent A 7
  refine Eq5.of_le 6 (by norm_num) ⟨2 * c, by positivity, fun x h => ?_⟩
  have e : ∑ j, x.B j j - (mo (-tS x 2) 2 + mo (-tS x 4) 4 + mo (-tS x 6) 6) = ∑ j, Rem x 7 j j := by
    simp only [tS, ← sum_neg_distrib, ← mo_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [B_jj j |>.1, c_mo]; ring
  rw [e]
  exact (tot h _ (e := c * x.s ^ 6) fun j => (hc x h j j).trans (le_of_eq (by ring))).trans (le_of_eq (by ring))

/-! ## Σ B^3 -/

theorem S2_row (h : Ok A x) (i : x.V) : ∑ j, (x.S ^ 2) i j ^ 2 ≤ A ^ 4 * x.s ^ (2 * 2) := by
  have := pow_row h 1 i
  exact this.trans (le_of_eq (by ring))

theorem S2_ent (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j : x.V, |(x.S ^ 2) i j| ≤ c * x.s ^ 2 := by
  refine ⟨A ^ 2, by positivity, fun x h i j => ?_⟩
  have hs := h.s0
  have h1 := (single_le_sum (f := fun j => (x.S ^ 2) i j ^ 2) (fun _ _ => by positivity) (mem_univ j)).trans (S2_row h i)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  exact h1.trans (le_of_eq (by ring))

/-- Pairing with S^2 = pS + qχ. -/
theorem SqR (h : Ok A x) (f : x.V → x.V → PowerSeries ℝ) (k : ℕ) (hf : ∀ j, ∑ i, χ x j i • f i j = 0) :
    ∑ i, ∑ j, mo (x.S i j ^ 2) k * f i j = x.p • ∑ i, ∑ j, mo (x.S i j) k * f i j := by
  have z : ∑ i, ∑ j, mo x.q k * (χ x j i • f i j) = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun j _ => by rw [← mul_sum, hf, mul_zero]
  rw [← sub_zero (∑ i, ∑ j, _), ← z]
  simp only [smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sqS h, ← mo_add, ← mo_smul, mul_comm x.q, ← mo_smul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]; ring

theorem χB (h : Ok A x) (j : x.V) : ∑ i, χ x j i • x.B i j = 0 := by
  simp only [fun i => B_sym h i j]; exact B_ker h _ _ j

theorem χS (h : Ok A x) (j : x.V) : ∑ i, χ x j i * x.S i j = 0 := by
  have := ty_ker h (Sum.elim (fun _ => 0) (fun _ => 1) j) (Sum.elim (fun i => act x.m i) (fun _ => 0) j) j
  rw [← this]; exact sum_congr rfl fun i _ => by rw [S_sym i j, mul_comm]; rfl

theorem S3sum (h : Ok A x) : ∑ i, ∑ j, x.S i j ^ 3 = x.p * tS x 2 := by
  have z : ∑ i, ∑ j, x.q * (χ x j i * x.S i j) = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun j _ => by rw [← mul_sum, χS h, mul_zero]
  have e : tS x 2 = ∑ i, ∑ j, x.S i j ^ 2 := by
    rw [tS]; refine sum_congr rfl fun i _ => ?_
    rw [sq, Matrix.mul_apply]; exact sum_congr rfl fun j _ => by rw [S_sym j i, sq]
  rw [e, mul_sum, ← sub_zero (∑ i, ∑ j, _), ← z]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := sqS h i j
  linear_combination x.S i j * this

theorem SS3 : ∑ i, ∑ j, x.S i j * (x.S ^ 3) i j = tS x 4 := by
  rw [tS]; refine sum_congr rfl fun i _ => ?_
  rw [show (x.S ^ 4) i i = (x.S * x.S ^ 3) i i by rw [← pow_succ'], Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have : (x.S ^ 3).transpose = x.S ^ 3 := by rw [Matrix.transpose_pow, Ctx.S, symT]
  rw [← congrFun (congrFun this i) j]; rfl

theorem Rem_sq (A : ℝ) (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i : x.V, ∑ j, x.N (Rem x p i j) ^ 2 ≤ c * x.s ^ (2 * (p + 1)) := by
  obtain ⟨c, c0, hc⟩ := Rem_row A p
  exact ⟨c, c0, fun x h i => (hc x h i).trans (le_of_eq (by ring))⟩

/-- p Σ S_ij Rem_1(i,j) z^2. -/
theorem pSR (A : ℝ) : Eq5 A (fun x => x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rem x 1 i j) (fun x => mo (x.p * tS x 4) 5) := by
  obtain ⟨c, c0, hc⟩ := Rem_sq A 4
  refine Eq5.of_le 6 (by norm_num) ⟨32 * |A| * √(A ^ 2 * c), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hA := h.A1; have hn := h.ns
  have e : x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rem x 1 i j - mo (x.p * tS x 4) 5 = x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rem x 4 i j := by
    rw [← mo_smul, ← smul_sub, ← SS3]
    simp only [← mo_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hh : same i j
    · have : x.S i j = 0 := by simpa using par_same (x := x) 0 hh
      rw [this]; simp [mo_zero]
    · rw [Rem_cross hh 0, Rem_succ, Rem_cross hh 1, mul_add, mo_mul]; norm_num
  rw [e, N_smul]
  have r := rowsum2 h (fun i j => |x.S i j|) (fun i j => x.N (Rem x 4 i j)) (fun _ _ => abs_nonneg _) (fun _ _ => N0 x _) (c := A ^ 2) (d := c)
    (by positivity) c0 1 5 (fun i => by simp only [sq_abs]; exact (S_row h i).trans (le_of_eq (by ring))) (fun i => (hc x h i).trans (le_of_eq (by norm_num)))
  have t : x.N (∑ i, ∑ j, mo (x.S i j) 2 * Rem x 4 i j) ≤ 16 * (2 * x.n * (√(A ^ 2 * c) * x.s ^ (1 + 5))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by norm_num))
    refine (N_sum x _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => (N_sum x _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => (N_mul_le x (N_mo x _ _) le_rfl).trans (le_of_eq (by norm_num; ring))
  refine (mul_le_mul (p_le h) t (N0 x _) (by positivity)).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by linarith : 0 ≤ A)]
  linear_combination 32 * A * √(A ^ 2 * c) * x.s ^ 6 * hn

/-- Σ B^3. -/
theorem cubes (A : ℝ) : Eq5 A (fun x => ∑ i, ∑ j, x.B i j * (x.B i j * x.B i j))
    (fun x => mo (x.p * tS x 2) 3 + ((3 : ℕ) : PowerSeries ℝ) * mo (x.p * tS x 4) 5 - mo (K3 x) 6) := by
  obtain ⟨c1, c10, h1⟩ := Rem_sq A 1
  obtain ⟨c2, c20, h2⟩ := Rem_sq A 2
  obtain ⟨c3, c30, h3⟩ := Rem_sq A 3
  obtain ⟨e1, e10, g1⟩ := Rem_ent A 1
  obtain ⟨e2, e20, g2⟩ := S2_ent A
  -- the error term
  set W : ∀ x : Ctx, x.V → x.V → PowerSeries ℝ := fun x i j => x.B i j * (x.B i j * x.B i j) - mo (x.S i j ^ 3) 3 -
    ((3 : ℕ) : PowerSeries ℝ) * (mo (x.S i j ^ 2) 2 * Rem x 1 i j) + mo ((x.S ^ 2) i j ^ 3) 6 with hW
  have bW : ∀ x, Ok A x → ∀ i j : x.V, x.N (W x i j) ≤ (12 * A + e1) * x.s ^ 2 * (x.N (Rem x 2 i j) * x.N (Rem x 2 i j)) +
      (e1 + 16 * e2) * x.s ^ 2 * (2 * (x.N (Rem x 3 i j) * x.N (Rem x 1 i j)) + 16 * (x.N (Rem x 3 i j) * |(x.S ^ 2) i j|)) := by
    intro x h i j
    have hs := h.s0; have hA := h.A1
    have n1 := N0 x (Rem x 1 i j); have n2 := N0 x (Rem x 2 i j); have n3 := N0 x (Rem x 3 i j)
    by_cases hh : same i j
    · have z : x.S i j = 0 := by simpa using par_same (x := x) 0 hh
      have r : Rem x 1 i j = mo (-(x.S ^ 2) i j) 2 + Rem x 3 i j := by rw [Rem1_split]; congr 1; exact Rem_same hh 1
      set g := (x.S ^ 2) i j with hg
      have e : W x i j = Rem x 3 i j * (Rem x 1 i j * Rem x 1 i j + Rem x 1 i j * mo (-g) 2 + mo (-g) 2 * mo (-g) 2) := by
        have m : mo (g ^ 3) 6 = -(mo (-g) 2 * mo (-g) 2 * mo (-g) 2) := by rw [mo_mul, mo_mul, mo_neg]; congr 1; ring
        simp only [hW]
        rw [B_same hh, z, m, r]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mo_zero]; ring
      have gg : x.N (mo (-g) 2) ≤ 16 * |g| := (N_mo x _ _).trans (le_of_eq (by rw [abs_neg]; ring))
      have g3 : 16 * |g| ≤ 16 * e2 * x.s ^ 2 := by have := g2 x h i j; linarith
      have g4 : x.N (Rem x 1 i j) ≤ e1 * x.s ^ 2 := by simpa using g1 x h i j
      rw [e]
      have t1 := N_mul_le x g4 (le_refl (x.N (Rem x 1 i j)))
      have t2 := N_mul_le x g4 gg
      have t3 := N_mul_le x (gg.trans g3) gg
      refine (N_mul_le x le_rfl ((N_add x _ _).trans (add_le_add ((N_add x _ _).trans (add_le_add t1 t2)) t3))).trans ?_
      have q0 : 0 ≤ (12 * A + e1) * x.s ^ 2 * (x.N (Rem x 2 i j) * x.N (Rem x 2 i j)) := by positivity
      have q1 : 0 ≤ x.N (Rem x 3 i j) * (16 * e2 * x.s ^ 2 * x.N (Rem x 1 i j)) := by positivity
      have q2 : 0 ≤ (e1 + 16 * e2) * x.s ^ 2 * (x.N (Rem x 3 i j) * x.N (Rem x 1 i j)) := by positivity
      nlinarith
    · have z : (x.S ^ 2) i j = 0 := by simpa using par_cross (x := x) 1 hh
      have r : Rem x 1 i j = Rem x 2 i j := Rem_cross hh 0
      have e : W x i j = Rem x 2 i j * Rem x 2 i j * (((3 : ℕ) : PowerSeries ℝ) * mo (x.S i j) 1 + Rem x 2 i j) := by
        have m1 : mo (x.S i j ^ 3) 3 = mo (x.S i j) 1 * mo (x.S i j) 1 * mo (x.S i j) 1 := by rw [mo_mul, mo_mul]; congr 1; ring
        have m2 : mo (x.S i j ^ 2) 2 = mo (x.S i j) 1 * mo (x.S i j) 1 := by rw [mo_mul]; congr 1; ring
        simp only [hW]
        rw [B_split, z, r, m1, m2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mo_zero]; push_cast; ring
      have g4 : x.N (Rem x 2 i j) ≤ e1 * x.s ^ 2 := by rw [← r]; simpa using g1 x h i j
      rw [e]
      have t1 := (N_add x _ _).trans (add_le_add (natm x 3 (N_moS h i j)) g4)
      refine (N_mul_le x (N_mul_le x le_rfl le_rfl) t1).trans ?_
      have q0 : 0 ≤ (e1 + 16 * e2) * x.s ^ 2 * (2 * (x.N (Rem x 3 i j) * x.N (Rem x 1 i j)) + 16 * (x.N (Rem x 3 i j) * |(x.S ^ 2) i j|)) := by positivity
      push_cast
      nlinarith
  have hWs : Eq5 A (fun x => ∑ i, ∑ j, W x i j) (fun _ => 0) := by
    refine Eq5.of_le 6 (by norm_num) ⟨(12 * |A| + e1) * (2 * √(c2 * c2)) + (e1 + 16 * e2) * (2 * (2 * √(c3 * c1)) + 16 * (2 * √(c3 * A ^ 4))), by positivity, fun x h => ?_⟩
    have hs := h.s0; have hA := h.A1; have hn := h.ns
    have r1 := rowsum2 h (fun i j => x.N (Rem x 2 i j)) (fun i j => x.N (Rem x 2 i j)) (fun _ _ => N0 x _) (fun _ _ => N0 x _) c20 c20 3 3 (h2 x h) (h2 x h)
    have r2 := rowsum2 h (fun i j => x.N (Rem x 3 i j)) (fun i j => x.N (Rem x 1 i j)) (fun _ _ => N0 x _) (fun _ _ => N0 x _) c30 c10 4 2 (h3 x h) (h1 x h)
    have r3 := rowsum2 h (fun i j => x.N (Rem x 3 i j)) (fun i j => |(x.S ^ 2) i j|) (fun _ _ => N0 x _) (fun _ _ => abs_nonneg _) (d := A ^ 4) c30 (by positivity) 4 2
      (h3 x h) (fun i => by simp only [sq_abs]; exact S2_row h i)
    rw [sub_zero]
    refine (N_sum x _ _).trans ((sum_le_sum fun i _ => (N_sum x _ _).trans (sum_le_sum fun j _ => bW x h i j)).trans ?_)
    simp only [sum_add_distrib, ← mul_sum]
    rw [abs_of_nonneg (by linarith : 0 ≤ A)]
    calc _ ≤ (12 * A + e1) * x.s ^ 2 * (2 * x.n * (√(c2 * c2) * x.s ^ (3 + 3))) + (e1 + 16 * e2) * x.s ^ 2 *
          (2 * (2 * x.n * (√(c3 * c1) * x.s ^ (4 + 2))) + 16 * (2 * x.n * (√(c3 * A ^ 4) * x.s ^ (4 + 2)))) := by gcongr
      _ = _ := by linear_combination ((12 * A + e1) * (2 * √(c2 * c2)) + (e1 + 16 * e2) * (2 * (2 * √(c3 * c1)) + 16 * (2 * √(c3 * A ^ 4)))) * x.s ^ 6 * hn
  have a := hWs.add ((pSR A).nat 3)
  have b : Eq5 A (fun x => mo (x.p * tS x 2) 3 - mo (K3 x) 6) (fun x => mo (x.p * tS x 2) 3 - mo (K3 x) 6) := Eq5.of_eq fun _ _ => rfl
  have cc := a.add b
  obtain ⟨c, c0, hc⟩ := cc
  refine ⟨c, c0, fun x h => le_trans (le_of_eq ?_) (hc x h)⟩
  congr 1
  have s := SqR h (Rem x 1) 2 (fun j => by
    have e1 : ∀ i, χ x j i • Rem x 1 i j = χ x j i • x.B i j - mo (χ x j i * x.S i j) 1 := fun i => by rw [B_split, smul_add, mo_smul]; ring
    simp only [e1, sum_sub_distrib]; rw [χB h, mo_sum, χS h, mo_zero, sub_zero])
  have w : ∑ i, ∑ j, W x i j = ∑ i, ∑ j, x.B i j * (x.B i j * x.B i j) - mo (x.p * tS x 2) 3 - ((3 : ℕ) : PowerSeries ℝ) * (x.p • ∑ i, ∑ j, mo (x.S i j) 2 * Rem x 1 i j) + mo (K3 x) 6 := by
    rw [← s, ← S3sum h, K3]
    simp only [hW, sum_add_distrib, sum_sub_distrib, ← mo_sum, mul_sum]
  beta_reduce
  rw [w]; ring

end DiagonalSecond
