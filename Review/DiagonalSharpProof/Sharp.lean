module

public import Review.DiagonalSharpProof.Dot

@[expose] public section

/-! # The decrease for the orbit of a table with equal intersections -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalSharp
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open scoped Classical Matrix Matrix.Norms.L2Operator

/-- The projection onto the zero-sum vectors. -/
def proj (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i i' => (if i = i' then 1 else 0) - 1 / m

theorem proj_sq {m : ℕ} (hm : 1 ≤ m) : proj m * proj m = proj m := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  ext i i'
  rw [Matrix.mul_apply]
  simp only [proj, Matrix.of_apply]
  have : ∀ x : Fin m, ((if i = x then (1 : ℝ) else 0) - 1 / m) * ((if x = i' then (1 : ℝ) else 0) - 1 / m) =
      (if i = x then (if x = i' then (1 : ℝ) else 0) else 0) - 1 / m * (if i = x then 1 else 0) - 1 / m * (if x = i' then 1 else 0) + 1 / m ^ 2 := by
    intro x; split_ifs <;> ring
  simp only [this]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq, sum_ite_eq, sum_ite_eq', sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [mem_univ, if_true]
  field_simp; ring

theorem proj_trace {m : ℕ} (hm : 1 ≤ m) : (proj m).trace = m - 1 := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, if_true]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- The event that a table is a column permutation of a given one. -/
def orbit {m n : ℕ} (H₀ : Fin m → Fin n → Bool) (H : Fin m → Fin n → Bool) : Prop := ∃ τ : Equiv.Perm (Fin n), H = fun i j => H₀ i (τ j)

theorem R_perm {m n d : ℕ} (H : Fin m → Fin n → Bool) (τ : Equiv.Perm (Fin n)) : R d (fun i j => H i (τ j)) = R d H := by
  have : inj (fun i j => H i (τ j)) = inj H := by
    unfold inj
    refine card_nbij' (fun f => τ ∘ f) (fun f => τ.symm ∘ f) ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨h1, h2⟩ := (mem_filter.1 hf).2
      exact mem_filter.2 ⟨mem_univ _, τ.injective.comp h1, h2⟩
    · intro f hf
      obtain ⟨h1, h2⟩ := (mem_filter.1 hf).2
      exact mem_filter.2 ⟨mem_univ _, τ.symm.injective.comp h1, fun i => by simpa using h2 i⟩
    · intro f _; funext i; simp
    · intro f _; funext i; simp
  rw [R, R, this]

theorem orbit_mean {m n d e : ℕ} {H₀ : Fin m → Fin n → Bool} (h : Regular d e H₀) : mean m n d e (orbit H₀) (R d) = R d H₀ := by
  have f0 : (0 : ℝ) < #(fam m n d e (orbit H₀)) := by
    have : (fam m n d e (orbit H₀)).Nonempty := ⟨H₀, mem_fam.2 ⟨h, 1, rfl⟩⟩
    exact_mod_cast card_pos.2 this
  have : ∀ H, Regular d e H → orbit H₀ H → R d H = R d H₀ := by rintro H - ⟨τ, rfl⟩; exact R_perm H₀ τ
  refine le_antisymm ?_ (le_mean f0 fun H h1 h2 => (this H h1 h2).ge)
  rw [mean_eq, div_le_iff₀ f0, sum_congr rfl fun H hH => this H (mem_fam.1 hH).1 (mem_fam.1 hH).2, sum_const, nsmul_eq_mul, mul_comm]

/-- The ratio M(F). -/
def ratio {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- Equal intersections: M = 1 - v^2 / (4n) + O(m / n^3) on the column orbit. -/
theorem sharp {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 2 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H →
      T d H * (T d H)ᵀ = (v m n d / (m - 1)) • proj m → v m n d ^ 2 / (m - 1) ≤ 1 / 8 → ∀ π : Fin m ↪ Fin n,
        tau d H 2 = v m n d ^ 2 / (m - 1) ∧ tau d H 3 = v m n d ^ 3 / (m - 1) ^ 2 ∧
        |ratio d e π (orbit H) - (1 - v m n d ^ 2 / (4 * n))| ≤ C * (m / n ^ 3) := by
  obtain ⟨c, c0, hc⟩ := det_form (ρ := 3 / 5) hη (by norm_num)
  obtain ⟨B, c', B0, -, hb⟩ := base hη hw
  set A := 1 / η with hA
  have A0 : 0 < A := by positivity
  set K := c * (1 + 2 * A ^ 2) + 2 * (4 * A ^ 3) + B with hK
  have K0 : 0 < K := by positivity
  set X := K + A ^ 2 with hX
  refine ⟨K + (2 * K * X + A ^ 4) * Real.exp X, by positivity, ?_⟩
  intro m n d e hm hmn h1 h2 H h gram small π
  have hm1 : 1 ≤ m := by omega
  have hn : 1 ≤ n := by omega
  have hd := pos_d hη h1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have m1 : (0 : ℝ) < m - 1 := by linarith
  obtain ⟨v0, v1, v2⟩ := v_bounds (m := m) hη hn hmn h1 h2
  set w := v m n d with hwd
  have t2 : tau d H 2 = w ^ 2 / (m - 1) := by
    rw [tau, gram, pow_two, Matrix.smul_mul, Matrix.mul_smul, proj_sq hm1, Matrix.trace_smul, Matrix.trace_smul, proj_trace hm1, smul_eq_mul, smul_eq_mul]
    field_simp
  have t3 : tau d H 3 = w ^ 3 / (m - 1) ^ 2 := by
    rw [tau, gram, pow_succ, pow_two]
    simp only [Matrix.smul_mul, Matrix.mul_smul, proj_sq hm1, Matrix.trace_smul, proj_trace hm1, smul_eq_mul]
    field_simp
  refine ⟨t2, t3, ?_⟩
  have nT : ‖T d H‖ ≤ 3 / 5 := by
    have h4 : ‖T d H‖ ^ 4 ≤ (3 / 5) ^ 4 := (norm4 H).trans (by rw [t2]; exact small.trans (by norm_num))
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
  obtain ⟨R0, l1⟩ := hc m n d e hm1 hmn h1 h2 H h nT
  obtain ⟨G0, g1, g2, -⟩ := logG (ρ := 3 / 5) (by norm_num) (by norm_num) hmn hn hd H h nT
  obtain ⟨-, -, -, -, -, b6⟩ := hb m n d e hm1 hmn h1 h2 ⟨H, h⟩
  have mu0 : 0 < mean m n d e (fun _ => True) (R d) := by
    obtain ⟨c1, c10, hc1⟩ := lower_mean hη
    have := lt_of_lt_of_le c10 (hc1 m n d e hm1 hmn h1 h2 ⟨H, h⟩)
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp this
  have inv : ∀ (τ : Equiv.Perm (Fin n)) H', orbit H H' → orbit H fun i j => H' i (τ j) := by
    rintro τ H' ⟨σ, rfl⟩; exact ⟨τ.trans σ, rfl⟩
  have pm : ratio d e π (orbit H) = mean m n d e (orbit H) (R d) / mean m n d e (fun _ => True) (R d) := permute hn hd π (orbit H) inv
  rw [pm, orbit_mean h]
  set M := R d H / mean m n d e (fun _ => True) (R d) with hM
  have M0 : 0 < M := by positivity
  set E := (m : ℝ) / n ^ 3 with hE
  have E0 : 0 ≤ E := by positivity
  have E1 : E ≤ 1 := by
    rw [hE, div_le_one (by positivity)]
    nlinarith [mul_nonneg n0.le (sub_nonneg.mpr n1), sq_nonneg (n - 1 : ℝ)]
  have w1 : w ≤ A * (m / n) := v1
  have mm : (m : ℝ) / (m - 1) ≤ 2 := by rw [div_le_iff₀ m1]; linarith
  have x2 : tau d H 2 / n ≤ 2 * A ^ 2 * E := by
    rw [t2]
    calc w ^ 2 / (m - 1) / n ≤ (A * (m / n)) ^ 2 / (m - 1) / n := by gcongr
      _ = A ^ 2 * E * (m / (m - 1)) := by rw [hE]; field_simp
      _ ≤ A ^ 2 * E * 2 := by gcongr
      _ = _ := by ring
  have x3 : tau d H 3 ≤ 4 * A ^ 3 * E := by
    rw [t3]
    calc w ^ 3 / (m - 1) ^ 2 ≤ (A * (m / n)) ^ 3 / (m - 1) ^ 2 := by gcongr
      _ = A ^ 3 * E * (m / (m - 1)) ^ 2 := by rw [hE]; field_simp
      _ ≤ A ^ 3 * E * 2 ^ 2 := by gcongr
      _ = _ := by ring
  have lM : |Real.log M - -(w ^ 2 / (4 * n))| ≤ K * E := by
    have e1 : Real.log M - -(w ^ 2 / (4 * n)) =
        (Real.log (R d H) - Real.log (Gt d H) + w * (2 + al n d + 3 * w) / (12 * n)) +
        (Real.log (Gt d H) - (w / 2 + tau d H 2 / 4)) -
        (Real.log (mean m n d e (fun _ => True) (R d)) - (bb m n d + (w ^ 2 / (m - 1) + w ^ 2 / n) / 4)) := by
      rw [hM, Real.log_div R0.ne' mu0.ne', t2, bb]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    have g : |Real.log (Gt d H) - (w / 2 + tau d H 2 / 4)| ≤ 2 * (4 * A ^ 3 * E) := by
      rw [abs_of_nonneg g1]
      refine g2.trans ?_
      have t0 : 0 ≤ tau d H 3 := by rw [t3]; positivity
      calc _ ≤ 2 * tau d H 3 := by gcongr; norm_num
        _ ≤ _ := by gcongr
    have l1' : c * (E + tau d H 2 / n) ≤ c * (E + 2 * A ^ 2 * E) := by gcongr
    calc _ ≤ (c * (E + 2 * A ^ 2 * E) + 2 * (4 * A ^ 3 * E)) + B * E :=
          add_le_add ((abs_add_le _ _).trans (add_le_add (l1.trans l1') g)) b6
      _ = _ := by rw [hK]; ring
  set z := w ^ 2 / (4 * (n : ℝ)) with hz
  have z0 : 0 ≤ z := by positivity
  have z1 : z ≤ A ^ 2 := by
    calc z ≤ A ^ 2 / (4 * n) := by rw [hz]; gcongr
      _ ≤ A ^ 2 := div_le_self (by positivity) (by linarith)
  have z2 : z ^ 2 ≤ A ^ 4 * E := by
    calc z ^ 2 ≤ ((A * (m / n)) ^ 2 / (4 * n)) ^ 2 := by rw [hz]; gcongr
      _ = A ^ 4 / 16 * E * ((m : ℝ) / n) ^ 3 := by rw [hE]; field_simp; ring
      _ ≤ A ^ 4 * E * 1 := by
          have : (m : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact hmn'
          have : ((m : ℝ) / n) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) this
          gcongr
          exact div_le_self (by positivity) (by norm_num)
      _ = _ := by ring
  set y := Real.log M with hy
  have y1 : |y| ≤ X := by
    have : y = (y - -z) + -z := by ring
    rw [this, hX]
    refine (abs_add_le _ _).trans (add_le_add (lM.trans ?_) (by rw [abs_neg, abs_of_nonneg z0]; exact z1))
    calc K * E ≤ K * 1 := by gcongr
      _ = K := mul_one K
  have y2 : y ^ 2 ≤ (2 * K * X + A ^ 4) * E := by
    have q1 : y ^ 2 - z ^ 2 = (y - -z) * (y - z) := by ring
    have q2 : |(y - -z) * (y - z)| ≤ K * E * (2 * X) := by
      rw [abs_mul]
      refine mul_le_mul lM ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg z0]
      have : z ≤ X := by rw [hX]; linarith
      linarith
    have := (le_abs_self _).trans q2
    linarith
  have eM : M = Real.exp y := (Real.exp_log M0).symm
  have fin : |Real.exp y - 1 - y| ≤ (2 * K * X + A ^ 4) * E * Real.exp X := by
    refine (exp_two y).trans ?_
    gcongr
  have e2 : M - (1 - z) = (Real.exp y - 1 - y) + (y - -z) := by rw [eM]; ring
  rw [e2]
  exact (abs_add_le _ _).trans ((add_le_add fin lM).trans (le_of_eq (by ring)))

/-- The facts on the table of dot products. -/
theorem dots_facts {l m n q : ℕ} (hq : 1 ≤ q) (hl : 2 ≤ l) {e : Fin m → NZ l} (he : Function.Bijective e) {c : Fin n → NZ l}
    (hc : ∀ y, #{j | c j = y} = q) : let d := q * 2 ^ (l - 1)
    3 ≤ m ∧ m ≤ n ∧ density n d = (m + 1) / (2 * m) ∧ v m n d = (m - 1) / (m + 1) * (m / n) ∧
      T d (dots e c) * (T d (dots e c))ᵀ = (v m n d / (m - 1)) • proj m ∧ v m n d ^ 2 / (m - 1) ≤ 1 / 8 := by
  intro d
  obtain ⟨h1, h2, h3⟩ := sizes hl he hc
  have hmn : m ≤ n := by rw [h3]; exact Nat.le_mul_of_pos_left m hq
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast h2
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have n0 : (0 : ℝ) < n := by linarith
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have dd := dots_density hq hl h1 h2 h3
  have dv : v m n d = (m - 1) / (m + 1) * (m / n) := by
    have : (m : ℝ) ≠ 0 := by linarith
    rw [v]; show (1 - density n (q * 2 ^ (l - 1))) / density n (q * 2 ^ (l - 1)) * m / n = _
    rw [dd]; field_simp; ring
  refine ⟨h2, hmn, dd, dv, ?_, ?_⟩
  · ext i i'
    rw [dots_gram hq hl he hc, Matrix.smul_apply, dv, proj, Matrix.of_apply, smul_eq_mul]
    congr 1; field_simp
  · have le1 : (m : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact hmn'
    have : v m n d ≤ (m - 1) / (m + 1) := by
      rw [dv]; exact mul_le_of_le_one_right (by positivity) le1
    have v0 : 0 ≤ v m n d := by rw [dv]; positivity
    calc v m n d ^ 2 / ((m : ℝ) - 1) ≤ (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ 2 / ((m : ℝ) - 1) := by gcongr
      _ = ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by field_simp
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ((m : ℝ) - 3)]

/-- The decrease on the orbit of the table of dot products. -/
theorem dots_sharp (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (l m n q : ℕ), 1 ≤ q → 2 ≤ l → ∀ (e : Fin m → NZ l),
    Function.Bijective e → ∀ c : Fin n → NZ l, (∀ y, #{j | c j = y} = q) → let d := q * 2 ^ (l - 1)
    tau d (dots e c) 2 = v m n d ^ 2 / (m - 1) ∧ tau d (dots e c) 3 ≤ m / n ^ 3 ∧ ∀ π : Fin m ↪ Fin n,
      |ratio d (2 ^ (l - 1)) π (orbit (dots e c)) - (1 - v m n d ^ 2 / (4 * n))| ≤ C * (m / n ^ 3) := by
  obtain ⟨C, C0, h⟩ := sharp (η := 1 / 3) (by norm_num) hw
  refine ⟨C, C0, fun l m n q hq hl e he c hc => ?_⟩
  intro d
  obtain ⟨h2, hmn, dd, dv, gr, small⟩ := dots_facts hq hl he hc
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast h2
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have n0 : (0 : ℝ) < n := by linarith
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have H := h m n d (2 ^ (l - 1)) (by omega) hmn
    (by rw [show density n d = _ from dd, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
    (by rw [show density n d = _ from dd, div_le_iff₀ (by positivity)]; linarith) (dots e c) (dots_regular hl he hc) gr small
  obtain ⟨π⟩ : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  refine ⟨(H π).1, ?_, fun π => (H π).2.2⟩
  rw [(H π).2.1, show v m n d = _ from dv]
  have : (((m : ℝ) - 1) / (m + 1) * (m / n)) ^ 3 / (m - 1) ^ 2 = (m - 1) * m ^ 3 / (m + 1) ^ 3 * (1 / n ^ 3) := by field_simp
  rw [this, div_eq_mul_one_div (m : ℝ)]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg n0.le m1.le, pow_pos (show (0 : ℝ) < m by linarith) 3, pow_pos (show (0 : ℝ) < m by linarith) 2]

/-- The traces without the diagonal. -/
theorem tau_facts {l m n q : ℕ} (hq : 1 ≤ q) (hl : 2 ≤ l) {e : Fin m → NZ l} (he : Function.Bijective e) {c : Fin n → NZ l}
    (hc : ∀ y, #{j | c j = y} = q) : let d := q * 2 ^ (l - 1)
    tau d (dots e c) 2 = v m n d ^ 2 / (m - 1) ∧ tau d (dots e c) 3 ≤ m / n ^ 3 := by
  intro d
  obtain ⟨h2, hmn, dd, dv, gr, small⟩ := dots_facts hq hl he hc
  have hm1 : 1 ≤ m := by omega
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast h2
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have n0 : (0 : ℝ) < n := by linarith
  have m1 : (0 : ℝ) < m - 1 := by linarith
  have gr : T d (dots e c) * (T d (dots e c))ᵀ = (v m n d / (m - 1)) • proj m := gr
  constructor
  · rw [tau, gr, pow_two]
    simp only [Matrix.smul_mul, Matrix.mul_smul, proj_sq hm1, Matrix.trace_smul, proj_trace hm1, smul_eq_mul]
    field_simp
  · have t3 : tau d (dots e c) 3 = v m n d ^ 3 / (m - 1) ^ 2 := by
      rw [tau, gr, pow_succ, pow_two]
      simp only [Matrix.smul_mul, Matrix.mul_smul, proj_sq hm1, Matrix.trace_smul, proj_trace hm1, smul_eq_mul]
      field_simp
    rw [t3, show v m n d = _ from dv]
    have : (((m : ℝ) - 1) / (m + 1) * (m / n)) ^ 3 / (m - 1) ^ 2 = (m - 1) * m ^ 3 / (m + 1) ^ 3 * (1 / n ^ 3) := by field_simp
    rw [this, div_eq_mul_one_div (m : ℝ)]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg n0.le m1.le, pow_pos (show (0 : ℝ) < m by linarith) 3, pow_pos (show (0 : ℝ) < m by linarith) 2]

end DiagonalSharp
