module

public import Review.DiagonalSecondProof.Weighted

@[expose] public section

/-! # The logarithmic derivative as a polynomial in z -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open Finsupp (single single_add)
open scoped Classical

variable {A : ℝ} {x : Ctx}

theorem mo_nat (k : ℕ) (a : ℝ) (l : ℕ) : (k : PowerSeries ℝ) * mo a l = mo (k * a) l := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, mo_smul]

theorem RL (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.s ^ 6 * ∑ i, ∑ j, x.N (Rem x 1 i j) ≤ c * x.s ^ 5 := by
  obtain ⟨c, c0, hc⟩ := Rem_l1 A 1
  refine ⟨2 * c, by positivity, fun x h => ?_⟩
  have hs := h.s0
  have : ∑ i, ∑ j, x.N (Rem x 1 i j) ≤ 2 * x.n * (c * x.s) := by
    rw [← card_V h]; exact sum_le_sum fun i _ => by simpa using hc x h i
  calc _ ≤ x.s ^ 6 * (2 * x.n * (c * x.s)) := by gcongr
    _ = _ := by linear_combination 2 * c * x.s ^ 5 * h.ns

/-- ww. -/
theorem wws (A : ℝ) : Eq5 A ww (fun x => x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, -x.c j * x.c j))) := by
  obtain ⟨d, d0, hd⟩ := PPc A
  refine Eq5.of_le 6 (by norm_num) ⟨|A| * (4 * (3 * (2 * (d * (32 * |A|))))), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hA := h.A1
  rw [abs_of_nonneg (by linarith : 0 ≤ A)]
  have e : ww x - x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, -x.c j * x.c j)) =
      x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, -(-PP x 1 1 j j - x.c j) * x.c j)) := by
    rw [ww, ← smul_sub, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
    congr 3; exact sum_congr rfl fun j _ => by ring
  rw [e, N_smul]
  have t := tot h (fun j => -(-PP x 1 1 j j - x.c j) * x.c j) (e := d * (32 * A) * x.s ^ 4) fun j =>
    (N_mul_le x ((le_of_eq (N_neg x _)).trans (hd x h j)) (c_le h j)).trans (le_of_eq (by ring))
  refine (mul_le_mul (p_le h) (N_mul_le x (N_mo x 1 1) (natm x 3 t)) (N0 x _) (by positivity)).trans (le_of_eq ?_)
  rw [abs_one]; push_cast; ring

/-- The leading part of Σ P^c_jj c_j. -/
def k5 (x : Ctx) : PowerSeries ℝ := ∑ j, (ty x (pa x (cb x)) (pb x (ca x)) j • mo 1 2) * x.c j

theorem PPcs (A : ℝ) : Eq5 A (fun x => ∑ j, PP x (ca x) (cb x) j j * x.c j) k5 := by
  obtain ⟨d, d0, hd⟩ := PP_diag A
  refine Eq5.of_le 6 (by norm_num) ⟨2 * (d * (2 * |A|) * (32 * |A|)), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hA := h.A1
  rw [abs_of_nonneg (by linarith : 0 ≤ A), k5, ← sum_sub_distrib]
  refine (tot h _ (e := d * (2 * A) * (32 * A) * x.s ^ 6) fun j => ?_).trans (le_of_eq (by ring))
  rw [← sub_mul]
  refine (N_mul_le x (hd x h (ca x) (cb x) j) (c_le h j)).trans ?_
  have := cab_le h
  calc _ ≤ d * (2 * A * x.s ^ 2) * x.s ^ 4 * (32 * A * x.s ^ 2) := by gcongr
    _ = _ := by ring

/-- Σ w_j B_jj with weights c. -/
def k6 (x : Ctx) : PowerSeries ℝ := ∑ j, ty x (ca x) (cb x) j • (x.c j + mo (-(x.S ^ 4) j j) 4)

theorem t2s (A : ℝ) : Eq5 A (fun x => t2 x (ca x) (cb x)) (fun x => k6 x - ((3 : ℕ) : PowerSeries ℝ) * k5 x) := by
  obtain ⟨d, d0, hd⟩ := Rem_ent A 5
  refine Eq5.sub ?_ ((PPcs A).nat 3)
  refine Eq5.of_le 6 (by norm_num) ⟨2 * ((2 * |A|) * d), by positivity, fun x h => ?_⟩
  have hs := h.s0; have hA := h.A1
  rw [abs_of_nonneg (by linarith : 0 ≤ A), k6, ← sum_sub_distrib]
  have e : ∀ j, ty x (ca x) (cb x) j • x.B j j - ty x (ca x) (cb x) j • (x.c j + mo (-(x.S ^ 4) j j) 4) = ty x (ca x) (cb x) j • Rem x 5 j j := fun j => by
    rw [← smul_sub, (B_jj j).2]; congr 1; ring
  simp only [e]
  refine (totw h _ _ _ (e := d * x.s ^ 4) fun j => (hd x h j j).trans (le_of_eq (by ring))).trans ?_
  have := cab_le h
  calc _ ≤ 2 * ((2 * A * x.s ^ 2) * (d * x.s ^ 4)) := by gcongr
    _ = _ := by ring

def k7 (x : Ctx) : PowerSeries ℝ := ∑ i, ∑ j, ty x (ca x) (cb x) i • mo (2 * x.S i j ^ 3) 3

/-- B^3 and B^4 in ℓ1. -/
theorem pw (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → ∀ i j : x.V,
    x.N (x.B i j * x.B i j - mo (x.S i j ^ 2) 2) ≤ c * x.s ^ 2 * x.N (Rem x 1 i j) ∧
    x.N (x.B i j * (x.B i j * x.B i j) - mo (x.S i j ^ 3) 3) ≤ c * x.s ^ 4 * x.N (Rem x 1 i j) ∧
    x.N (x.B i j * (x.B i j * (x.B i j * x.B i j)) - mo (x.S i j ^ 4) 4) ≤ c * x.s ^ 6 * x.N (Rem x 1 i j) := by
  refine ⟨(|CC A| + 4 * |A|) + (|CC A| + 4 * |A|) ^ 2 + (|CC A| + 4 * |A|) ^ 3, by positivity, fun x h i j => ?_⟩
  have hs := h.s0; have hA := h.A1; have hC := h.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ A), abs_of_nonneg (by linarith : 0 ≤ CC A)]
  set r := x.N (Rem x 1 i j) with hr
  have r0 : 0 ≤ r := N0 x _
  set a := mo (x.S i j) 1 with ha
  have eB := B_split i j
  rw [← ha] at eB
  have m2 : mo (x.S i j ^ 2) 2 = a * a := by rw [ha, mo_mul]; congr 1; ring
  have m3 : mo (x.S i j ^ 3) 3 = a * (a * a) := by rw [ha, mo_mul, mo_mul]; congr 1; ring
  have m4 : mo (x.S i j ^ 4) 4 = a * (a * (a * a)) := by rw [ha, mo_mul, mo_mul, mo_mul]; congr 1; ring
  have bB := B_ent h i j
  have bA := N_moS h i j
  rw [← ha] at bA
  set u := (CC A + 4 * A) with hu
  have u0 : 0 ≤ u := by positivity
  have s1 : x.N (x.B i j + a) ≤ u * x.s ^ 2 := (N_add x _ _).trans ((add_le_add bB bA).trans (le_of_eq (by rw [hu]; ring)))
  have bB' : x.N (x.B i j) ≤ u * x.s ^ 2 := bB.trans (by rw [hu]; gcongr; linarith)
  have bA' : x.N a ≤ u * x.s ^ 2 := bA.trans (by rw [hu]; gcongr; linarith)
  have q2 : x.N (x.B i j * x.B i j + x.B i j * a + a * a) ≤ u ^ 2 * x.s ^ 4 := by
    have b1 := N_mul_le x bB s1
    have b2 := N_mul_le x bA bA
    refine (le_of_eq (by congr 1; ring)).trans ((N_add x (x.B i j * (x.B i j + a)) (a * a)).trans ((add_le_add b1 b2).trans ?_))
    have : 4 * A * x.s ^ 2 * (4 * A * x.s ^ 2) ≤ 4 * A * x.s ^ 2 * (u * x.s ^ 2) := by rw [hu]; gcongr; linarith
    calc _ ≤ CC A * x.s ^ 2 * (u * x.s ^ 2) + 4 * A * x.s ^ 2 * (u * x.s ^ 2) := by linarith
      _ = _ := by rw [hu]; ring
  have dB : x.B i j - a = Rem x 1 i j := by rw [eB]; ring
  have k2 : x.N (x.B i j * x.B i j - mo (x.S i j ^ 2) 2) ≤ r * (u * x.s ^ 2) := by
    rw [m2, show x.B i j * x.B i j - a * a = (x.B i j - a) * (x.B i j + a) by ring, dB]
    exact N_mul_le x le_rfl s1
  have k3 : x.N (x.B i j * (x.B i j * x.B i j) - mo (x.S i j ^ 3) 3) ≤ r * (u ^ 2 * x.s ^ 4) := by
    rw [m3, show x.B i j * (x.B i j * x.B i j) - a * (a * a) = (x.B i j - a) * (x.B i j * x.B i j + x.B i j * a + a * a) by ring, dB]
    exact N_mul_le x le_rfl q2
  have q3 : x.N ((x.B i j + a) * (x.B i j * x.B i j + a * a)) ≤ u ^ 3 * x.s ^ 6 := by
    have t : x.N (x.B i j * x.B i j + a * a) ≤ u ^ 2 * x.s ^ 4 := by
      refine (N_add x _ _).trans ((add_le_add (N_mul_le x bB bB) (N_mul_le x bA bA)).trans ?_)
      have : 0 ≤ 2 * (CC A * (4 * A)) * x.s ^ 4 := by positivity
      rw [hu]; nlinarith
    exact (N_mul_le x s1 t).trans (le_of_eq (by ring))
  have k4 : x.N (x.B i j * (x.B i j * (x.B i j * x.B i j)) - mo (x.S i j ^ 4) 4) ≤ r * (u ^ 3 * x.s ^ 6) := by
    rw [m4, show x.B i j * (x.B i j * (x.B i j * x.B i j)) - a * (a * (a * a)) = (x.B i j - a) * ((x.B i j + a) * (x.B i j * x.B i j + a * a)) by ring, dB]
    exact N_mul_le x le_rfl q3
  refine ⟨k2.trans ?_, k3.trans ?_, k4.trans ?_⟩
  · have : 0 ≤ (u ^ 2 + u ^ 3) * x.s ^ 2 * r := by positivity
    linarith
  · have : 0 ≤ (u + u ^ 3) * x.s ^ 4 * r := by positivity
    linarith
  · have : 0 ≤ (u + u ^ 2) * x.s ^ 6 * r := by positivity
    linarith

theorem t3s (A : ℝ) : Eq5 A (fun x => t3 x (ca x) (cb x)) k7 := by
  obtain ⟨c, c0, hc⟩ := pw A
  obtain ⟨d, d0, hd⟩ := RL A
  refine ⟨2 * |A| * (2 * c) * d, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hA := h.A1
  show x.N (t3 x (ca x) (cb x) - k7 x) ≤ _
  rw [abs_of_nonneg (by linarith : 0 ≤ A), t3, k7]
  simp only [← sum_sub_distrib]
  have b : ∀ i j, x.N (ty x (ca x) (cb x) i • (x.B i j * (2 * (x.B i j * x.B i j))) - ty x (ca x) (cb x) i • mo (2 * x.S i j ^ 3) 3) ≤
      2 * A * x.s ^ 2 * (2 * (c * x.s ^ 4 * x.N (Rem x 1 i j))) := fun i j => by
    have e : x.B i j * (2 * (x.B i j * x.B i j)) - mo (2 * x.S i j ^ 3) 3 = ((2 : ℕ) : PowerSeries ℝ) * (x.B i j * (x.B i j * x.B i j) - mo (x.S i j ^ 3) 3) := by
      rw [← mo_smul 2, two_smul]; push_cast; ring
    rw [← smul_sub, e, N_smul]
    exact mul_le_mul ((ty_le _ _ i).trans (cab_le h)) (natm x 2 ((hc x h i j).2.1)) (N0 x _) (by positivity)
  refine (N_sum x _ _).trans ((sum_le_sum fun i _ => (N_sum x _ _).trans (sum_le_sum fun j _ => b i j)).trans ?_)
  simp only [← mul_sum]
  have := hd x h
  calc _ = 2 * A * (2 * c) * (x.s ^ 6 * ∑ i, ∑ j, x.N (Rem x 1 i j)) := by ring
    _ ≤ 2 * A * (2 * c) * (d * x.s ^ 5) := by gcongr
    _ = _ := by ring

def k9 (x : Ctx) : PowerSeries ℝ := ∑ i, ∑ j, (mo (x.S i j ^ 2) 2 * (x.c i * x.c j) + ((2 : ℕ) : PowerSeries ℝ) * mo (x.S i j ^ 4) 4)

theorem fours (A : ℝ) : Eq5 A (fun x => ∑ i, ∑ j, x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j)))) k9 := by
  obtain ⟨c, c0, hc⟩ := pw A
  obtain ⟨d, d0, hd⟩ := RL A
  refine ⟨(c * (32 * |A|) ^ 2 + 2 * c) * d, by positivity, fun x h => ?_⟩
  have hs := h.s0; have hA := h.A1
  rw [abs_of_nonneg (by linarith : 0 ≤ A), k9]
  simp only [← sum_sub_distrib]
  have b : ∀ i j, x.N (x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j))) - (mo (x.S i j ^ 2) 2 * (x.c i * x.c j) + ((2 : ℕ) : PowerSeries ℝ) * mo (x.S i j ^ 4) 4)) ≤
      (c * (32 * A) ^ 2 + 2 * c) * (x.s ^ 6 * x.N (Rem x 1 i j)) := fun i j => by
    have e : x.B i j * (x.B i j * (x.c i * x.c j + 2 * (x.B i j * x.B i j))) - (mo (x.S i j ^ 2) 2 * (x.c i * x.c j) + ((2 : ℕ) : PowerSeries ℝ) * mo (x.S i j ^ 4) 4) =
        (x.B i j * x.B i j - mo (x.S i j ^ 2) 2) * (x.c i * x.c j) + ((2 : ℕ) : PowerSeries ℝ) * (x.B i j * (x.B i j * (x.B i j * x.B i j)) - mo (x.S i j ^ 4) 4) := by
      push_cast; ring
    rw [e]
    refine (N_add x _ _).trans ((add_le_add (N_mul_le x (hc x h i j).1 (N_mul_le x (c_le h i) (c_le h j))) (natm x 2 (hc x h i j).2.2)).trans (le_of_eq ?_))
    push_cast; ring
  refine (N_sum x _ _).trans ((sum_le_sum fun i _ => (N_sum x _ _).trans (sum_le_sum fun j _ => b i j)).trans ?_)
  simp only [← mul_sum]
  have := hd x h
  calc _ ≤ (c * (32 * A) ^ 2 + 2 * c) * (d * x.s ^ 5) := by gcongr
    _ = _ := by ring

def k8 (x : Ctx) : PowerSeries ℝ := ∑ j, mo (-(x.S ^ 4) j j) 4 * x.c j

theorem dcs (A : ℝ) : Eq5 A (fun x => ∑ i, (x.B i i - x.c i) * x.c i) k8 ∧
    Eq5 A (fun x => ∑ i, (-PP x 1 1 i i - x.c i) * x.c i) (fun x => ((3 : ℕ) : PowerSeries ℝ) * k8 x) := by
  constructor
  · obtain ⟨d, d0, hd⟩ := Rem_ent A 5
    refine Eq5.of_le 6 (by norm_num) ⟨2 * (d * (32 * |A|)), by positivity, fun x h => ?_⟩
    have hs := h.s0; have hA := h.A1
    rw [abs_of_nonneg (by linarith : 0 ≤ A), k8, ← sum_sub_distrib]
    refine (tot h _ (e := d * (32 * A) * x.s ^ 6) fun j => ?_).trans (le_of_eq (by ring))
    rw [show (x.B j j - x.c j) * x.c j - mo (-(x.S ^ 4) j j) 4 * x.c j = Rem x 5 j j * x.c j by rw [(B_jj j).2]; ring]
    exact (N_mul_le x (hd x h j j) (c_le h j)).trans (le_of_eq (by ring))
  · obtain ⟨d, d0, hd⟩ := Rp_ent A 5
    refine Eq5.of_le 6 (by norm_num) ⟨2 * (d * (32 * |A|)), by positivity, fun x h => ?_⟩
    have hs := h.s0; have hA := h.A1
    rw [abs_of_nonneg (by linarith : 0 ≤ A), k8, mul_sum, ← sum_sub_distrib]
    refine (tot h _ (e := d * (32 * A) * x.s ^ 6) fun j => ?_).trans (le_of_eq (by ring))
    have rp : PP x 1 1 j j = -x.c j + mo (3 * (x.S ^ 4) j j) 4 + Rp x 5 j j := by
      have a := Rp_succ (x := x) 1 j j
      have b := Rp_succ (x := x) 3 j j
      have r2 : Rp x 2 j j = Rp x 3 j j := Rp_same (same_self j) 1
      have r4 : Rp x 4 j j = Rp x 5 j j := Rp_same (same_self j) 2
      norm_num at a b
      rw [PP_Rp h, a, r2, b, r4, c_mo, mo_neg, neg_neg]; ring
    rw [show (-PP x 1 1 j j - x.c j) * x.c j - ((3 : ℕ) : PowerSeries ℝ) * (mo (-(x.S ^ 4) j j) 4 * x.c j) = -(Rp x 5 j j * x.c j) by
      rw [rp, show mo (3 * (x.S ^ 4) j j) 4 = -(((3 : ℕ) : PowerSeries ℝ) * mo (-(x.S ^ 4) j j) 4) by
        rw [mo_nat, mo_neg]; congr 1; push_cast; ring]
      ring, N_neg]
    exact (N_mul_le x (hd x h j j) (c_le h j)).trans (le_of_eq (by ring))

/-- The polynomial. -/
def Pol (x : Ctx) : PowerSeries ℝ :=
  -(mo (-tS x 2) 2 + mo (-tS x 4) 4 + mo (-tS x 6) 6 + ((2 : ℕ) : PowerSeries ℝ) * (mo (-(2 * (x.p * tS x 4))) 5 + mo (K3 x) 6) +
      ((3 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (k6 x - ((3 : ℕ) : PowerSeries ℝ) * k5 x) + ((3 : ℕ) : PowerSeries ℝ) * k8 x) -
      ((4 : ℕ) : PowerSeries ℝ) * (mo 1 2 * k7 x) + ((5 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t4 x (ca x) (cb x))) +
    (((2 : ℕ) : PowerSeries ℝ) * (mo (x.p * tS x 2) 3 + ((3 : ℕ) : PowerSeries ℝ) * mo (x.p * tS x 4) 5 - mo (K3 x) 6) +
      ((4 : ℕ) : PowerSeries ℝ) * (x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, -x.c j * x.c j)))) -
    (((3 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (k6 x - ((3 : ℕ) : PowerSeries ℝ) * k5 x) + k8 x) -
      (((2 : ℕ) : PowerSeries ℝ) * (mo 1 2 * (((3 : ℕ) : PowerSeries ℝ) * k5 x)) + ((3 : ℕ) : PowerSeries ℝ) * k9 x)) +
    (((4 : ℕ) : PowerSeries ℝ) * (mo 1 2 * k7 x) + ((4 : ℕ) : PowerSeries ℝ) * (x.p • (mo 1 1 * (((3 : ℕ) : PowerSeries ℝ) * ∑ j, -x.c j * x.c j)))) -
    ((5 : ℕ) : PowerSeries ℝ) * (mo 1 2 * t4 x (ca x) (cb x))

theorem Eq5.refl (f : Ctx → PowerSeries ℝ) : Eq5 A f f := Eq5.of_eq fun _ _ => rfl

theorem Θs (A : ℝ) : Eq5 A Θ Pol := by
  have a2 := ((((((trB A).add (HHs A)).add (((t2s A).mo2.add (dcs A).2).nat 3)).sub ((t3s A).mo2.nat 4))).add ((Eq5.refl (A := A) fun x => t4 x (ca x) (cb x)).mo2.nat 5))
  have a3 := ((cubes A).nat 2).add ((wws A).nat 4)
  have a4 := (((t2s A).mo2.add (dcs A).1).nat 3).sub (((((PPcs A).nat 3).mo2).nat 2).add ((fours A).nat 3))
  have a5 := ((t3s A).mo2.nat 4).add ((wws A).nat 4)
  have a6 := (Eq5.refl (A := A) fun x => t4 x (ca x) (cb x)).mo2.nat 5
  obtain ⟨c, c0, hc⟩ := ((((a3.sub a2).sub a4).add a5).sub a6)
  refine ⟨c, c0, fun x h => le_trans (le_of_eq ?_) (hc x h)⟩
  congr 1
  beta_reduce
  rw [Θ, Θ2, Θ3, Θ4, Θ5, Θ6, Pol]; ring

end DiagonalSecond
