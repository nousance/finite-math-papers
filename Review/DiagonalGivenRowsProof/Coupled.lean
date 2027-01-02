module

public import Review.DiagonalGivenRowsProof.Tab
public import Review.DiagonalGivenRowsProof.Law
public import Review.DiagonalFourth.Solution
public import Review.DiagonalLogProof.Response

@[expose] public section

/-! # Display (coupled): the mean of R with h prescribed rows -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalGiven
open Finset
open DiagonalLog
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (singularSq)
open FiniteMath.Verification.MarginPairs (DenseEnumeration)
open scoped Classical Matrix.Norms.L2Operator

/-- The operator norm on a tame table. -/
theorem tame_op {m n d : ℕ} {η C1 B : ℝ} (hη : 0 < η) (hn : 1 ≤ n) (h1 : η ≤ density n d) (C10 : 0 < C1) (B0 : 0 ≤ B) (H : Fin m → Fin n → Bool)
    (h : Tame C1 (B * n) d H) : ‖T d H‖ ≤ √(C1 * (1 + B)) / η * (1 / √n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : 0 < density n d := by linarith
  have w : ‖W d H‖ ^ 2 ≤ C1 * (1 + B) * n := by
    refine op_sing (W d H) (by positivity) fun i => (h i).trans ?_
    have : B * n / ((i : ℝ) + 1) ≤ B * n := div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    calc _ ≤ C1 * (n + B * n) := by gcongr
      _ = _ := by ring
  have w2 : ‖W d H‖ ≤ √(C1 * (1 + B)) * √n := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le w
  have t : T d H = (density n d * n)⁻¹ • W d H := rfl
  rw [t, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (η * n)⁻¹ * (√(C1 * (1 + B)) * √n) := by gcongr
    _ = _ := by
      have : √(n : ℝ) * √n = n := Real.mul_self_sqrt n0.le
      have : 0 < √(n : ℝ) := by positivity
      field_simp
      nlinarith

/-- The two means of the deviation dv differ by o(n^(-2)). -/
theorem dv_close (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
        (0 : ℝ) < #(fam m n d e (Given ρ u)) ∧ (0 : ℝ) < #(fam m n d e fun _ => True) ∧
        |mean m n d e (Given ρ u) (dv d) - mean m n d e (fun _ => True) (dv d)| ≤ ε / n ^ 2 := by
  obtain ⟨C1, C10, hs⟩ := FiniteMath.Verification.DiagonalFourth.singular_values
  obtain ⟨Ca, Ca0, ha⟩ := point_any hη
  obtain ⟨C, C0, n₁, h11, hp⟩ := given_prob cgm h hl hη
  set A0 := 1 / η with hA0
  have A00 : 0 < A0 := by positivity
  set B := A0 + C + 2 with hB
  have B0 : 0 ≤ B := by positivity
  set A := max 1 (max A0 (√(C1 * (1 + B)) / η)) with hA
  have A1 : 1 ≤ A := le_max_left _ _
  have Aη : 1 / η ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have AT : √(C1 * (1 + B)) / η ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c, c0, n₂, h21, ht⟩ := tables hη A A1 Aη
  -- κ with c κ ≤ ε/2
  set κ := ε / (4 * (c + 1)) with hκ
  have κ0 : 0 < κ := by positivity
  have cκ : c * κ ≤ ε / 4 := by
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨n₃, h31, hw⟩ := transport cgm h hl hη (θ := κ ^ 2) (by positivity)
  obtain ⟨n₄, h4⟩ := exists_nat_ge (max ((4 * (c + 1) / ε) ^ 2) (24 * Ca * C1 * 4 / ε))
  refine ⟨max (max n₁ n₂) (max n₃ n₄), h11.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro m n hn hm hmn d e hde h1 h2 ρ u hu
  have hna : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnb : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnc : n₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnd : (n₄ : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have g1 := ((le_max_left _ _).trans h4).trans hnd
  have g2 := ((le_max_right _ _).trans h4).trans hnd
  have hn1 := h11.trans hna
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  obtain ⟨L, hL, L1⟩ := hp m n hna hm hmn d e hde h1 h2 ρ u hu
  obtain ⟨f0, t0, L0⟩ := fam_pos hL
  obtain ⟨w, w0, wr, wc, cost⟩ := hw m n hnc hm hmn d e hde h1 h2 ρ u hu
  have hex : ∃ H : Fin m → Fin n → Bool, Regular d e H := by
    obtain ⟨H, hH⟩ := card_pos.mp (by exact_mod_cast f0 : 0 < #(fam m n d e (Given ρ u)))
    exact ⟨H, (mem_fam.mp hH).1⟩
  have hT := pr_true hex
  obtain ⟨t0', -, -⟩ := fam_pos hT
  refine ⟨f0, t0', ?_⟩
  set S1 := fam m n d e (Given ρ u) with hS1
  set S2 := fam m n d e fun _ => True with hS2
  have ne1 : S1.Nonempty := card_pos.mp (by exact_mod_cast f0)
  have ne2 : S2.Nonempty := card_pos.mp (by exact_mod_cast t0')
  -- bad tables
  set Q : (Fin m → Fin n → Bool) → Prop := Tame C1 (B * n) d with hQ
  have bad := hs m n d e hmn (B * n) (by rw [hB]; nlinarith)
  have b1 : mean m n d e (Given ρ u) (fun H => if Q H then 0 else 1) ≤ 0 + 1 * (C1 * Real.exp (-(B * n)) * Real.exp L) :=
    mean_split (Q := Q) le_rfl zero_le_one hL bad (fun H _ hq => by simp [hq]) fun H _ => by split_ifs <;> norm_num
  have b2 : mean m n d e (fun _ => True) (fun H => if Q H then 0 else 1) ≤ 0 + 1 * (C1 * Real.exp (-(B * n)) * Real.exp 0) :=
    mean_split (Q := Q) le_rfl zero_le_one hT bad (fun H _ hq => by simp [hq]) fun H _ => by split_ifs <;> norm_num
  set M := Ca * A0 ^ n with hM
  have M0 : 0 ≤ M := by positivity
  have small : M * (C1 * Real.exp (-(B * n)) * Real.exp L) ≤ Ca * C1 * (6 / n ^ 3) := by
    have An : A0 ^ n ≤ Real.exp (A0 * n) := by
      calc A0 ^ n ≤ Real.exp A0 ^ n := by gcongr; have := Real.add_one_le_exp A0; linarith
        _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
    have : A0 ^ n * (Real.exp (-(B * n)) * Real.exp L) ≤ Real.exp (-n) := by
      calc _ ≤ Real.exp (A0 * n) * (Real.exp (-(B * n)) * Real.exp L) := by gcongr
        _ = Real.exp (A0 * n + (-(B * n) + L)) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr (by rw [hB]; nlinarith)
    calc _ = Ca * C1 * (A0 ^ n * (Real.exp (-(B * n)) * Real.exp L)) := by rw [hM]; ring
      _ ≤ _ := by gcongr; exact this.trans (exp_cube n0)
  -- one pair of tables
  set s := 1 / √(n : ℝ) with hs'
  have s0 : 0 < s := by positivity
  have ns : s ^ 2 = 1 / n := by rw [hs', div_pow, Real.sq_sqrt n0.le, one_pow]
  set b : (Fin m → Fin n → Bool) → ℝ := fun H => if Q H then 0 else 1 with hb
  have pair : ∀ H ∈ S1, ∀ H' ∈ S2, |dv d H - dv d H'| ≤ c * (s ^ 5 + s ^ 4 * κ / 2) + c * s ^ 4 / (2 * κ * n ^ 2) * mis H H' + 2 * M * (b H + b H') := by
    intro H hH H' hH'
    have r1 := (mem_fam.mp hH).1
    have r2 := (mem_fam.mp hH').1
    have mi : 0 ≤ mis H H' := by unfold mis; positivity
    have bH : ∀ H, 0 ≤ b H := fun H => by simp only [hb]; split_ifs <;> norm_num
    have ge : 0 ≤ c * (s ^ 5 + s ^ 4 * κ / 2) + c * s ^ 4 / (2 * κ * n ^ 2) * mis H H' := by positivity
    by_cases q : Q H ∧ Q H'
    · have t := ht m n d e hnb hm1 hmn h1 h2 H H' r1 r2 ((tame_op hη hn1 h1 C10 B0 H q.1).trans (by gcongr)) ((tame_op hη hn1 h1 C10 B0 H' q.2).trans (by gcongr))
      have am : √(mis H H') / n ≤ κ / 2 + mis H H' / (2 * κ * n ^ 2) := by
        have e1 : κ / 2 + mis H H' / (2 * κ * n ^ 2) - √(mis H H') / n = (√(mis H H') - κ * n) ^ 2 / (2 * κ * n ^ 2) := by
          have := Real.sq_sqrt mi
          field_simp; rw [this.symm]; rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
        have : 0 ≤ (√(mis H H') - κ * n) ^ 2 / (2 * κ * n ^ 2) := by positivity
        linarith
      have z : 0 ≤ 2 * M * (b H + b H') := by have := bH H; have := bH H'; positivity
      refine t.trans ?_
      calc _ = c * (s ^ 5 + s ^ 4 * (√(mis H H') / n)) := by rw [hs']; ring
        _ ≤ c * (s ^ 5 + s ^ 4 * (κ / 2 + mis H H' / (2 * κ * n ^ 2))) := by gcongr
        _ = c * (s ^ 5 + s ^ 4 * κ / 2) + c * s ^ 4 / (2 * κ * n ^ 2) * mis H H' := by ring
        _ ≤ _ := by linarith
    · have : 1 ≤ b H + b H' := by
        have q1 := bH H; have q2 := bH H'
        rcases not_and_or.mp q with q | q
        · have : b H = 1 := by simp only [hb, if_neg q]
          linarith
        · have : b H' = 1 := by simp only [hb, if_neg q]
          linarith
      have k1 := ha m n d e hm1 hmn h1 h2 H r1
      have k2 := ha m n d e hm1 hmn h1 h2 H' r2
      have k3 := abs_sub (dv d H) (dv d H')
      have : 2 * M * 1 ≤ 2 * M * (b H + b H') := by gcongr
      change |dv d H| ≤ M at k1; change |dv d H'| ≤ M at k2
      linarith
  -- averages
  have a1 : ∀ f : (Fin m → Fin n → Bool) → ℝ, ∑ x, ∑ y, w x y * f x = mean m n d e (Given ρ u) f := by
    intro f; simp only [← sum_mul, wr]; rw [uni_sum, mean_eq]
  have a2 : ∀ f : (Fin m → Fin n → Bool) → ℝ, ∑ x, ∑ y, w x y * f y = mean m n d e (fun _ => True) f := by
    intro f; rw [sum_comm]; simp only [← sum_mul, wc]; rw [uni_sum, mean_eq]
  have supp : ∀ x y, w x y ≠ 0 → x ∈ S1 ∧ y ∈ S2 := by
    intro x y hxy
    constructor
    · by_contra hc
      have z : ∑ y, w x y = 0 := by rw [wr, uni, if_neg hc]
      exact hxy ((sum_eq_zero_iff_of_nonneg fun y _ => w0 x y).1 z y (mem_univ _))
    · by_contra hc
      have z : ∑ x, w x y = 0 := by rw [wc, uni, if_neg hc]
      exact hxy ((sum_eq_zero_iff_of_nonneg fun x _ => w0 x y).1 z x (mem_univ _))
  have tot : ∑ x, ∑ y, w x y = 1 := by simp only [wr]; exact uni_one ne1
  have e0 : mean m n d e (Given ρ u) (dv d) - mean m n d e (fun _ => True) (dv d) = ∑ x, ∑ y, w x y * (dv d x - dv d y) := by
    rw [← a1, ← a2, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  set g := c * (s ^ 5 + s ^ 4 * κ / 2) with hg
  set k := c * s ^ 4 / (2 * κ * n ^ 2) with hk
  have k0 : 0 ≤ k := by positivity
  rw [e0]
  have st : |∑ x, ∑ y, w x y * (dv d x - dv d y)| ≤ g + k * (κ ^ 2 * n ^ 2) + 2 * M * (mean m n d e (Given ρ u) b + mean m n d e (fun _ => True) b) := by
    calc _ ≤ ∑ x, ∑ y, w x y * |dv d x - dv d y| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (le_of_eq (sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (w0 x y)])))
      _ ≤ ∑ x, ∑ y, w x y * (g + k * mis x y + 2 * M * (b x + b y)) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          by_cases hz : w x y = 0
          · rw [hz]; simp
          · exact mul_le_mul_of_nonneg_left (pair x (supp x y hz).1 y (supp x y hz).2) (w0 x y)
      _ = g * ∑ x, ∑ y, w x y + k * ∑ x, ∑ y, w x y * mis x y + 2 * M * (∑ x, ∑ y, w x y * b x + ∑ x, ∑ y, w x y * b y) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ ≤ _ := by rw [tot, a1, a2, mul_one]; gcongr
  refine st.trans ?_
  have s4 : s ^ 4 = 1 / n ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, ns]; ring
  have r1 : c * s ^ 5 ≤ ε / 4 / n ^ 2 := by
    have : c * s ≤ ε / 4 := by
      have q : 4 * (c + 1) / ε ≤ √n := Real.le_sqrt_of_sq_le g1
      rw [hs', mul_one_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at q
      nlinarith
    calc c * s ^ 5 = c * s * s ^ 4 := by ring
      _ ≤ ε / 4 * s ^ 4 := by gcongr
      _ = _ := by rw [s4]; ring
  have r2 : c * (s ^ 4 * κ / 2) + k * (κ ^ 2 * n ^ 2) ≤ ε / 4 / n ^ 2 := by
    have : c * (s ^ 4 * κ / 2) + k * (κ ^ 2 * n ^ 2) = c * κ * s ^ 4 := by rw [hk]; field_simp; ring
    rw [this, s4]
    calc _ ≤ ε / 4 * (1 / n ^ 2) := by gcongr
      _ = _ := by ring
  have r3 : 2 * M * (mean m n d e (Given ρ u) b + mean m n d e (fun _ => True) b) ≤ ε / 4 / n ^ 2 := by
    have x1 : Real.exp 0 ≤ Real.exp L := Real.exp_le_exp.mpr L0
    have x2 : C1 * Real.exp (-(B * n)) * Real.exp 0 ≤ C1 * Real.exp (-(B * n)) * Real.exp L := by gcongr
    calc _ ≤ 2 * M * (C1 * Real.exp (-(B * n)) * Real.exp L + C1 * Real.exp (-(B * n)) * Real.exp L) := by gcongr <;> linarith
      _ = 4 * (M * (C1 * Real.exp (-(B * n)) * Real.exp L)) := by ring
      _ ≤ 4 * (Ca * C1 * (6 / n ^ 3)) := by gcongr
      _ = 24 * Ca * C1 / n / n ^ 2 := by field_simp; ring
      _ ≤ _ := by
        have : 24 * Ca * C1 / n ≤ ε / 4 := by rw [div_le_iff₀ n0]; rw [div_le_iff₀ hε] at g2; linarith
        gcongr
  have : g = c * s ^ 5 + c * (s ^ 4 * κ / 2) := by rw [hg]; ring
  have fin : ε / 4 / (n : ℝ) ^ 2 + ε / 4 / n ^ 2 + ε / 4 / n ^ 2 ≤ ε / n ^ 2 := by
    have : 0 ≤ ε / (n : ℝ) ^ 2 := by positivity
    have e : ε / 4 / (n : ℝ) ^ 2 = ε / n ^ 2 / 4 := by ring
    rw [e]; linarith
  linarith

end DiagonalGiven
