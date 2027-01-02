module

public import Review.DiagonalRepeatedProof.Size

@[expose] public section

/-! # The increase for repeated rows -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRepeated
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog (fam mem_fam pr_eq)
open scoped Classical

/-- The ratio M(F). -/
def ratio {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

theorem choose_step (q : ℕ) : 4 * ((q + q).choose q : ℝ) / ((q + 1 + (q + 1)).choose (q + 1)) = (2 * q + 2) / (2 * q + 1) := by
  have h := Nat.succ_mul_centralBinom_succ q
  rw [Nat.centralBinom, Nat.centralBinom] at h
  have h1 : (2 * (q + 1)).choose (q + 1) = (q + 1 + (q + 1)).choose (q + 1) := by rw [two_mul]
  have h2 : (2 * q).choose q = (q + q).choose q := by rw [two_mul]
  rw [h1, h2] at h
  have h' : ((q : ℝ) + 1) * ((q + 1 + (q + 1)).choose (q + 1)) = 2 * (2 * q + 1) * ((q + q).choose q) := by exact_mod_cast h
  have b : (0 : ℝ) < ((q + 1 + (q + 1)).choose (q + 1)) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff b.ne' (by positivity)]
  linarith

/-- The probability of the first requirements, normalized. -/
theorem choose_prod (s q : ℕ) : Real.log (4 ^ s * ((q + q).choose q : ℝ) / ((s + q + (s + q)).choose (s + q))) =
    ∑ i ∈ range s, Real.log ((2 * ((q : ℝ) + i) + 2) / (2 * (q + i) + 1)) := by
  have b : ∀ k : ℕ, (0 : ℝ) < ((k + k).choose k) := fun k => by exact_mod_cast Nat.choose_pos (by omega)
  induction s with
  | zero => simp [(b q).ne']
  | succ s ih =>
    have st := choose_step (s + q)
    have e1 : s + 1 + q = s + q + 1 := by ring
    have b1 := b (s + q)
    have b2 := b (s + q + 1)
    have b3 := b q
    rw [sum_range_succ, ← ih, e1]
    have e : (4 : ℝ) ^ (s + 1) * ((q + q).choose q : ℝ) / ((s + q + 1 + (s + q + 1)).choose (s + q + 1)) =
        (4 ^ s * ((q + q).choose q : ℝ) / ((s + q + (s + q)).choose (s + q))) *
          (4 * ((s + q + (s + q)).choose (s + q) : ℝ) / ((s + q + 1 + (s + q + 1)).choose (s + q + 1))) := by
      rw [pow_succ]; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), st]
    congr 2; push_cast; ring

/-- The sum of the logarithms: s/n + s^2/n^2 up to 9 s/n^2 + 8 s^3/n^3. -/
theorem log_sum {s q : ℕ} (hs : 1 ≤ s) (hq : 3 * s ≤ q) : let n : ℝ := 2 * s + 2 * q
    |∑ i ∈ range s, Real.log ((2 * ((q : ℝ) + i) + 2) / (2 * (q + i) + 1)) - (s / n + s ^ 2 / n ^ 2)| ≤ 9 * (s / n ^ 2) + 8 * (s ^ 3 / n ^ 3) := by
  intro n
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq' : 3 * (s : ℝ) ≤ q := by exact_mod_cast hq
  have n0 : 0 < n := by show 0 < 2 * (s : ℝ) + 2 * q; linarith
  have nd : n = 2 * s + 2 * q := rfl
  have term : ∀ i ∈ range s, |Real.log ((2 * ((q : ℝ) + i) + 2) / (2 * (q + i) + 1)) - (1 / n + 2 * (s - 1 - i) / n ^ 2)| ≤ 8 / n ^ 2 + 8 * s ^ 2 / n ^ 3 := by
    intro i hi
    have i1 : (i : ℝ) + 1 ≤ s := by exact_mod_cast (mem_range.1 hi)
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    set x := 2 * ((q : ℝ) + i) + 2 with hx
    set j := (s : ℝ) - 1 - i with hj
    have xn : x = n - 2 * j := by rw [hx, hj, nd]; ring
    have j0 : 0 ≤ j := by linarith
    have js : j ≤ s := by linarith
    have x2 : n / 2 ≤ x := by rw [xn, nd]; linarith
    have x0 : 0 < x := by linarith
    have x3 : n / 4 ≤ x - 1 := by rw [xn, nd]; linarith
    have x1 : 0 < x - 1 := by linarith
    have e0 : (2 * ((q : ℝ) + i) + 1) = x - 1 := by rw [hx]; ring
    rw [e0]
    have up : Real.log (x / (x - 1)) ≤ 1 / (x - 1) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_); field_simp; ring
    have lo : 1 / x ≤ Real.log (x / (x - 1)) := by
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity)); field_simp; ring
    have g1 : 1 / (x - 1) ≤ 1 / x + 8 / n ^ 2 := by
      have : 1 / (x - 1) - 1 / x = 1 / (x * (x - 1)) := by field_simp; ring
      have : 1 / (x * (x - 1)) ≤ 8 / n ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : n / 2 * (n / 4) ≤ x * (x - 1) := by gcongr
        nlinarith
      linarith
    have g2 : 1 / x = 1 / n + 2 * j / n ^ 2 + 4 * j ^ 2 / (n ^ 2 * x) := by
      have : n = x + 2 * j := by rw [xn]; ring
      rw [this]
      have : x + 2 * j ≠ 0 := by positivity
      field_simp; ring
    have g3 : 4 * j ^ 2 / (n ^ 2 * x) ≤ 8 * s ^ 2 / n ^ 3 := by
      calc _ ≤ 4 * (s : ℝ) ^ 2 / (n ^ 2 * (n / 2)) := by gcongr
        _ = _ := by field_simp; norm_num
    have g4 : 0 ≤ 4 * j ^ 2 / (n ^ 2 * x) := by positivity
    have g5 : 0 ≤ 8 * (s : ℝ) ^ 2 / n ^ 3 := by positivity
    have g6 : 0 ≤ 8 / n ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have tot : ∑ i ∈ range s, (1 / n + 2 * ((s : ℝ) - 1 - i) / n ^ 2) = s / n + s * (s - 1) / n ^ 2 := by
    have g : ∀ t : ℕ, ∑ i ∈ range t, (i : ℝ) = t * (t - 1) / 2 := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
    have : ∀ i ∈ range s, (1 / n + 2 * ((s : ℝ) - 1 - i) / n ^ 2) = (1 / n + 2 * ((s : ℝ) - 1) / n ^ 2) - 2 / n ^ 2 * i := fun i _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, g, sum_const, card_range, nsmul_eq_mul]
    ring
  have a := (abs_sum_le_sum_abs _ _).trans (sum_le_sum term)
  rw [sum_sub_distrib, tot, sum_const, card_range, nsmul_eq_mul] at a
  have e : ∑ i ∈ range s, Real.log ((2 * ((q : ℝ) + i) + 2) / (2 * (q + i) + 1)) - (s / n + s ^ 2 / n ^ 2) =
      (∑ i ∈ range s, Real.log ((2 * ((q : ℝ) + i) + 2) / (2 * (q + i) + 1)) - (s / n + s * (s - 1) / n ^ 2)) - s / n ^ 2 := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ (s : ℝ) / n ^ 2 by positivity)]
  calc _ ≤ s * (8 / n ^ 2 + 8 * s ^ 2 / n ^ 3) + s / n ^ 2 := by gcongr
    _ = _ := by ring

/-- The bookkeeping of the three logarithms. -/
theorem log_total {s n C A L1 L2 x1 x2 : ℝ} (s1 : 1 ≤ s) (n0 : 0 < n) (C0 : 0 < C) (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 1 / (2 * n ^ 2))
    (hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1 / (2 * n ^ 2)) (ls : |A - (s / n + s ^ 2 / n ^ 2)| ≤ 9 * (s / n ^ 2) + 8 * (s ^ 3 / n ^ 3))
    (u1 : |L1 - (1 / 2 - s / n + x1)| ≤ C * (1 / n ^ 2)) (u2 : |L2 - (1 / 2 + x2)| ≤ C * (1 / n ^ 2)) :
    |A + L1 - L2 - s ^ 2 / n ^ 2| ≤ (9 + 1 + 2 * C) * (s / n ^ 2 + s ^ 3 / n ^ 3) := by
  have w3 : 1 / (2 * n ^ 2) ≤ 1 / n ^ 2 := by gcongr; nlinarith [pow_pos n0 2]
  have w4 : 1 / n ^ 2 ≤ s / n ^ 2 := by gcongr
  have w5 : C * (1 / n ^ 2) ≤ C * (s / n ^ 2) := by gcongr
  have w6 : 0 ≤ s ^ 3 / n ^ 3 := by positivity
  have w7 : 0 ≤ C * (s ^ 3 / n ^ 3) := by positivity
  have a1 := abs_le.1 ls
  have a2 := abs_le.1 u1
  have a3 := abs_le.1 u2
  have KE : (9 + 1 + 2 * C) * (s / n ^ 2 + s ^ 3 / n ^ 3) = 9 * (s / n ^ 2) + 9 * (s ^ 3 / n ^ 3) + (s / n ^ 2 + s ^ 3 / n ^ 3) +
      2 * (C * (s / n ^ 2)) + 2 * (C * (s ^ 3 / n ^ 3)) := by ring
  rw [KE, abs_le]
  constructor
  · linarith [a1.1, a2.1, a3.2]
  · linarith [a1.2, a2.2, a3.1]

/-- From the logarithm to the ratio. -/
theorem exp_total {K E R z : ℝ} (K0 : 0 < K) (E0 : 0 ≤ E) (E1 : E ≤ 2) (R0 : 0 < R) (z0 : 0 ≤ z) (z1' : z ≤ 1) (z2' : z ^ 2 ≤ E)
    (lM : |Real.log R - z| ≤ K * E) :
    |R - (1 + z)| ≤ (K + (2 * K * (2 * K + 1) + 1) * Real.exp (2 * K + 1)) * E := by
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * K + 1 := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  rw [← hX]
  set y := Real.log R with hy
  have y1 : |y| ≤ X := by
    have : y = (y - z) + z := by ring
    rw [this, hX]
    refine (abs_add_le _ _).trans (add_le_add (lM.trans ?_) (by rw [abs_of_nonneg z0]; exact z1'))
    calc K * E ≤ K * 2 := by gcongr
      _ = _ := by ring
  have y2 : y ^ 2 ≤ (2 * K * X + 1) * E := by
    have q1 : y ^ 2 - z ^ 2 = (y - z) * (y + z) := by ring
    have q2 : |(y - z) * (y + z)| ≤ K * E * (2 * X) := by
      rw [abs_mul]
      refine mul_le_mul lM ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg z0]
      have : z ≤ X := by rw [hX]; linarith
      linarith
    have := (le_abs_self _).trans q2
    linarith
  have fin : |Real.exp y - 1 - y| ≤ (2 * K * X + 1) * E * Real.exp X := by
    refine (DiagonalLog.exp_two y).trans ?_
    gcongr
  have e2 : R - (1 + z) = (Real.exp y - 1 - y) + (y - z) := by rw [hy, Real.exp_log R0]; ring
  rw [e2]
  exact (abs_add_le _ _).trans ((add_le_add fin lM).trans (le_of_eq (by ring)))

theorem repeated_inv {n t : ℕ} (τ : Equiv.Perm (Fin n)) (H : Fin n → Fin n → Bool) (h : Repeated t H) : Repeated t fun i j => H i (τ j) :=
  ⟨fun i i' h1 h2 => funext fun j => congrFun (h.1 i i' h1 h2) (τ j), fun i i' h1 h2 h3 j => h.2 i i' h1 h2 h3 (τ j)⟩

theorem half_density {s q : ℕ} (h : 1 ≤ s) : density (s + s + (q + q)) (s + q) = 1 / 2 := by
  have : (0 : ℝ) < s := by exact_mod_cast h
  rw [density]; push_cast
  rw [div_eq_div_iff (by positivity) (by norm_num)]; ring

/-- The exact form of the ratio. -/
theorem ratio_eq {s q : ℕ} (hs : 1 ≤ s) (c1 : 0 < cnt (q + q) (s + s + (q + q)) (s + q) q)
    (c2 : 0 < cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q)) :
    pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (fun H => Repeated (s + s) H ∧ Prescribed (Function.Embedding.refl _) H) /
        pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)) =
      ((q + q).choose q : ℝ) / (s + s + (q + q)).choose (s + q) * pr (q + q) (s + s + (q + q)) (s + q) q (Prescribed (Fin.natAddEmb (s + s))) := by
  have h1 := count_top_all (q := q) hs Top (Prescribed (Fin.natAddEmb (s + s))) (Prescribed (Function.Embedding.refl _)) diag_build
  rw [count_top] at h1
  have c1' : (0 : ℝ) < cnt (q + q) (s + s + (q + q)) (s + q) q := by exact_mod_cast c1
  have c2' : (0 : ℝ) < cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) := by exact_mod_cast c2
  have b0 : (0 : ℝ) < (s + s + (q + q)).choose (s + q) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [pr_repeated hs]
  have e1 : pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (fun H => Repeated (s + s) H ∧ Prescribed (Function.Embedding.refl _) H) =
      (((q + q).choose q : ℝ) * #{G : Fin (q + q) → Fin (s + s + (q + q)) → Bool | Regular (s + q) q G ∧ Prescribed (Fin.natAddEmb (s + s)) G}) /
        cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) := by
    unfold pr; congr 1
    rw [← Nat.cast_mul]; refine congrArg Nat.cast ?_; convert h1
  have e2 : pr (q + q) (s + s + (q + q)) (s + q) q (Prescribed (Fin.natAddEmb (s + s))) =
      (#{G : Fin (q + q) → Fin (s + s + (q + q)) → Bool | Regular (s + q) q G ∧ Prescribed (Fin.natAddEmb (s + s)) G} : ℝ) /
        cnt (q + q) (s + s + (q + q)) (s + q) q := rfl
  rw [e1, e2]; field_simp

set_option maxHeartbeats 1000000 in
theorem increase (hw : HansonWrightStatement) : ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ s q : ℕ, t₀ ≤ s → 3 * s ≤ q →
    ∀ π, let n : ℕ := s + s + (q + q)
    |ratio (s + q) (s + q) (π : Fin n ↪ Fin n) (Repeated (s + s)) - (1 + s ^ 2 / (n : ℝ) ^ 2)| ≤
      C * ((s : ℝ) / n ^ 2 + s ^ 3 / n ^ 3) := by
  obtain ⟨C, C0, h⟩ := FiniteMath.Verification.DiagonalResponse.unrestricted hw (1 / 2) (by norm_num)
  obtain ⟨M₀, M1, hc⟩ := cnt_rate
  obtain ⟨t₁, hz⟩ := size
  set K := 9 + 1 + 2 * C with hK
  have K0 : 0 < K := by positivity
  set X := 2 * K + 1 with hX
  refine ⟨K + (2 * K * X + 1) * Real.exp X, max M₀ t₁, by positivity, M1.trans (le_max_left _ _), ?_⟩
  intro s q hs0 hq π n
  have hs : M₀ ≤ s := (le_max_left _ _).trans hs0
  have s1 : 1 ≤ s := M1.trans hs
  have sR : (1 : ℝ) ≤ s := by exact_mod_cast s1
  have hq' : 3 * (s : ℝ) ≤ q := by exact_mod_cast hq
  have nR : (n : ℝ) = 2 * s + 2 * q := by show ((s + s + (q + q) : ℕ) : ℝ) = _; push_cast; ring
  have n0 : (0 : ℝ) < n := by linarith
  have n8 : 8 * (s : ℝ) ≤ n := by linarith
  have hd : density n (s + q) = 1 / 2 := half_density s1
  obtain ⟨c1, -⟩ := hc (q + q) n (s + q) q (by omega) (by omega) (by rw [nR]; push_cast; ring) (by push_cast; ring)
  obtain ⟨c2, -⟩ := hc n n (s + q) (s + q) (by omega) le_rfl (by rw [nR]; push_cast; ring) (by rw [nR]; push_cast; ring)
  have ex : ∀ {m d e : ℕ}, 0 < cnt m n d e → ∃ H : Fin m → Fin n → Bool, Regular d e H := by
    intro m d e h; obtain ⟨H, hH⟩ := card_pos.1 h; exact ⟨H, (mem_filter.1 hH).2⟩
  -- the ratio does not depend on the positions
  have same : ratio (s + q) (s + q) π (Repeated (s + s)) = ratio (s + q) (s + q) (Function.Embedding.refl (Fin n)) (Repeated (s + s)) := by
    have p1 := permute (d := s + q) (e := s + q) (by omega : 1 ≤ n) (by omega) π (Repeated (s + s)) repeated_inv
    have p2 := permute (d := s + q) (e := s + q) (by omega : 1 ≤ n) (by omega) (Function.Embedding.refl (Fin n)) (Repeated (s + s)) repeated_inv
    exact p1.trans p2.symm
  rw [same]
  obtain ⟨z1, u1⟩ := h (q + q) n (s + q) q (by omega) (by omega) hd.ge (hd.le.trans (by norm_num)) (ex c1) (Fin.natAddEmb (s + s))
  obtain ⟨z2, u2⟩ := h n n (s + q) (s + q) (by omega) le_rfl hd.ge (hd.le.trans (by norm_num)) (ex c2) (Function.Embedding.refl (Fin n))
  have hd' : FiniteMath.Verification.DiagonalResponse.density n (s + q) = 1 / 2 := hd
  have hv : ∀ m : ℕ, FiniteMath.Verification.DiagonalResponse.v m n (s + q) = m / n := by
    intro m
    rw [FiniteMath.Verification.DiagonalResponse.v, FiniteMath.Verification.DiagonalResponse.a, hd']; norm_num
  have ha : FiniteMath.Verification.DiagonalResponse.a n (s + q) = 1 := by
    rw [FiniteMath.Verification.DiagonalResponse.a, hd']; norm_num
  rw [hd', hv, ha] at u1 u2
  obtain ⟨Z1, hZ1⟩ : ∃ Z, Z = pr (q + q) n (s + q) q (Prescribed (Fin.natAddEmb (s + s))) := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2⟩ : ∃ Z, Z = pr n n (s + q) (s + q) (Prescribed (Function.Embedding.refl (Fin n))) := ⟨_, rfl⟩
  have z1 : 0 < Z1 := by rw [hZ1]; exact z1
  have z2 : 0 < Z2 := by rw [hZ2]; exact z2
  have u1 : |Real.log (Z1 / (1 / 2) ^ (q + q)) - (((q + q : ℕ) : ℝ) / n / 2 + (1 - 1) * (((q + q : ℕ) : ℝ) / n) / (6 * n) +
      1 * (((q + q : ℕ) : ℝ) / n) / (4 * n * (((q + q : ℕ) : ℝ) - 1)))| ≤ C * (((q + q : ℕ) : ℝ) / n ^ 3) := by rw [hZ1]; exact u1
  have u2 : |Real.log (Z2 / (1 / 2) ^ n) - ((n : ℝ) / n / 2 + (1 - 1) * ((n : ℝ) / n) / (6 * n) +
      1 * ((n : ℝ) / n) / (4 * n * ((n : ℝ) - 1)))| ≤ C * ((n : ℝ) / n ^ 3) := by rw [hZ2]; exact u2
  have b0 : (0 : ℝ) < n.choose (s + q) := by exact_mod_cast Nat.choose_pos (by omega)
  have b1 : (0 : ℝ) < (q + q).choose q := by exact_mod_cast Nat.choose_pos (by omega)
  have M : ratio (s + q) (s + q) (Function.Embedding.refl (Fin n)) (Repeated (s + s)) =
      (4 ^ s * ((q + q).choose q : ℝ) / n.choose (s + q)) * (Z1 / (1 / 2) ^ (q + q)) / (Z2 / (1 / 2) ^ n) := by
    have e := ratio_eq (q := q) s1 c1 c2
    have : ratio (s + q) (s + q) (Function.Embedding.refl (Fin n)) (Repeated (s + s)) =
        pr n n (s + q) (s + q) (fun H => Repeated (s + s) H ∧ Prescribed (Function.Embedding.refl _) H) / pr n n (s + q) (s + q) (Repeated (s + s)) / Z2 := by
      rw [ratio, ← hZ2, div_right_comm]
    rw [this, show pr n n (s + q) (s + q) (fun H => Repeated (s + s) H ∧ Prescribed (Function.Embedding.refl _) H) / pr n n (s + q) (s + q) (Repeated (s + s)) = _ from e,
      ← hZ1]
    have pw : ((1 : ℝ) / 2) ^ n = (1 / 2) ^ (q + q) * (1 / 4) ^ s := by
      rw [show n = q + q + 2 * s from by show s + s + (q + q) = _; ring, pow_add, pow_mul]; norm_num
    have p4 : (4 : ℝ) ^ s * (1 / 4) ^ s = 1 := by rw [← mul_pow]; norm_num
    rw [pw]
    have h4 : (0 : ℝ) < (1 / 4) ^ s := by positivity
    have : (4 : ℝ) ^ s = ((1 / 4) ^ s)⁻¹ := eq_inv_of_mul_eq_one_left p4
    rw [this]; field_simp; exact div_self (show ((s + s + (q + q)).choose (s + q) : ℝ) ≠ 0 from b0.ne')
  set E := (s : ℝ) / n ^ 2 + s ^ 3 / n ^ 3 with hE
  have E0 : 0 ≤ E := by positivity
  have sn : (s : ℝ) / n ≤ 1 := by rw [div_le_one n0]; linarith
  have E1 : E ≤ 2 := by
    have a1 : (s : ℝ) / n ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have a2 : (s : ℝ) ^ 3 / n ^ 3 ≤ 1 := by rw [← div_pow]; exact pow_le_one₀ (by positivity) sn
    linarith
  have ls := log_sum s1 hq
  have cp := choose_prod s q
  have ne : s + q + (s + q) = n := by show _ = s + s + (q + q); ring
  rw [ne] at cp
  rw [← cp, ← nR] at ls
  have R0 : 0 < ratio (s + q) (s + q) (Function.Embedding.refl (Fin n)) (Repeated (s + s)) := by rw [M]; positivity
  have qn : ((q + q : ℕ) : ℝ) = n - 2 * s := by rw [nR]; push_cast; ring
  have one : ∀ m : ℝ, 2 ≤ m → 1 * (m / n) / (4 * n * (m - 1)) ≤ 1 / (2 * n ^ 2) ∧ 0 ≤ 1 * (m / n) / (4 * n * (m - 1)) := by
    intro m hm
    have : 0 < m - 1 := by linarith
    refine ⟨?_, by positivity⟩
    have e : 1 * (m / n) / (4 * n * (m - 1)) = m / (m - 1) * (1 / (4 * n ^ 2)) := by field_simp
    have : m / (m - 1) ≤ 2 := by rw [div_le_iff₀ this]; linarith
    rw [e]
    calc _ ≤ 2 * (1 / (4 * (n : ℝ) ^ 2)) := by gcongr
      _ = _ := by field_simp; norm_num
  have o1 := one ((q + q : ℕ) : ℝ) (by rw [qn]; linarith)
  have o2 := one n (by linarith)
  have q1 : ((q + q : ℕ) : ℝ) / n / 2 = 1 / 2 - s / n := by rw [qn]; field_simp
  have q2 : (n : ℝ) / n / 2 = 1 / 2 := by field_simp
  have w1 : C * (((q + q : ℕ) : ℝ) / n ^ 3) ≤ C * (1 / n ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ C0.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), qn]; nlinarith [pow_pos n0 2]
  have w2 : C * ((n : ℝ) / n ^ 3) = C * (1 / n ^ 2) := by field_simp
  have lM : |Real.log (ratio (s + q) (s + q) (Function.Embedding.refl (Fin n)) (Repeated (s + s))) - s ^ 2 / (n : ℝ) ^ 2| ≤ K * E := by
    rw [M, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    refine log_total sR n0 C0 o1.2 o1.1 o2.2 o2.1 ls ?_ ?_
    · have := u1.trans w1
      rwa [q1, sub_self, zero_mul, zero_div, add_zero] at this
    · rwa [q2, w2, sub_self, zero_mul, zero_div, add_zero] at u2
  have z1' : (s : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by rw [← div_pow]; exact pow_le_one₀ (by positivity) sn
  have z2' : ((s : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ 2 ≤ E := by
    have : ((s : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ 2 = (s : ℝ) ^ 3 / n ^ 3 * (s / n) := by field_simp
    rw [this]
    have : (s : ℝ) ^ 3 / n ^ 3 * (s / n) ≤ (s : ℝ) ^ 3 / n ^ 3 * 1 := mul_le_mul_of_nonneg_left sn (by positivity)
    have : 0 ≤ (s : ℝ) / n ^ 2 := by positivity
    rw [hE]; linarith
  exact exp_total K0 E0 E1 R0 (by positivity) z1' z2' lM

end DiagonalRepeated
