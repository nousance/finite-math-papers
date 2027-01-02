module

public import Review.DiagonalGivenRowsProof.Close
public import Review.DiagonalGivenRowsProof.Glue
public import Review.DiagonalLogProof.Average

@[expose] public section

/-! # Two regular tables with operator norm O(n^(-1/2))

The deviations e^(-b) R - 1 - τ_4/4 of two such tables differ by O(n^(-5/2) + ε n^(-2)), ε their distance. -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalGiven
open Finset
open DiagonalLog DiagonalSecond
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (singularSq)
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

/-- The operator norm from the singular values. -/
theorem op_sing (M : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i, singularSq M i ≤ c) : ‖M‖ ^ 2 ≤ c := by
  have hA := Matrix.isHermitian_mul_conjTranspose_self M
  have hp := Matrix.posSemidef_self_mul_conjTranspose M
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self M.conjTranspose
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h1
  rw [pow_two, ← h1]
  have e : ∀ i, hA.eigenvalues i ≤ c := by
    intro i
    have := h (Fin.cast (Fintype.card_fin m) ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i))
    rw [singularSq] at this
    rw [Matrix.IsHermitian.eigenvalues]; exact this
  have s := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at s
  rw [s]
  have u : ‖(hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)‖ =
      ‖(Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix (Fin m) (Fin m) ℝ)‖ := by
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  refine (le_of_eq u).trans ?_
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg c0]
  intro i
  simp only [Function.comp, RCLike.ofReal_real_eq_id, id]
  rw [Real.norm_of_nonneg (hp.eigenvalues_nonneg i)]; exact e i

/-- The context of a table. -/
def ctx (A : ℝ) (d : ℕ) (H : Fin m → Fin n → Bool) : Ctx := ⟨n, m, Kn A n, Tp d H, al n d⟩

theorem ok_ctx {η A : ℝ} (hη : 0 < η) (A1 : 1 ≤ A) (Aη : 1 / η ≤ A) (hn : 1 ≤ n) (hmn : m ≤ n) (h1 : η ≤ density n d)
    (h2 : density n d ≤ 1 - η) (hs : 32 * A * (1 / √n) ≤ 1) (H : Fin m → Fin n → Bool) (h : Regular d e H) (hT : ‖T d H‖ ≤ A * (1 / √n)) :
    Ok A (ctx A d H) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < 1 / √(n : ℝ) := by positivity
  have hd := pos_d hη h1
  have g := good_pad hn hd H h hη h1 h2 hmn (ρ := A * (1 / √n)) (by positivity) (by nlinarith) hT
  obtain ⟨a0, a1, -⟩ := al_bounds hη h1 h2
  refine ⟨A1, ⟨g.n1, g.mn, by linarith, g.r0, g.r1, g.supp, fun i j => (g.ent i j).trans ?_, g.rowsum, g.colsum, g.op, g.opt⟩,
    bin_pad hn hd H h hη h1 h2, a0, a1.trans Aη, hs, ?_⟩
  · change _ ≤ A / (n : ℝ); gcongr
  · change 512 * CC A ^ 3 * (Kn A n : ℝ) ≤ n
    have C1 : 1 ≤ CC A := by rw [CC]; nlinarith [sq_nonneg A]
    have := Nat.floor_le (show 0 ≤ (n : ℝ) / (512 * CC A ^ 3) by positivity)
    rw [Kn]
    rwa [le_div_iff₀ (by positivity), mul_comm] at this

theorem tS4 (hmn : m ≤ n) (A : ℝ) (H : Fin m → Fin n → Bool) : tS (ctx A d H) 4 = 2 * tau d H 2 := by
  have e : tS (ctx A d H) 4 = DiagonalLog.t4 (Tp d H) := by
    change (blk (Tp d H) ^ (2 * 2)).trace = _
    rw [pow_mul, sq (blk (Tp d H) ^ 2), Matrix.trace, DiagonalLog.t4]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun b _ => ?_
    have : (blk (Tp d H) ^ 2).transpose = blk (Tp d H) ^ 2 := by rw [Matrix.transpose_pow, symT]
    rw [pow_two ((blk (Tp d H) ^ 2) a b)]; congr 1
    exact (congrFun (congrFun this a) b)
  rw [e, t4_eq, show (2 : ℕ) = 1 + 1 by rfl, trace_pad hmn]

/-- The distance of the padded tables. -/
theorem dist_tab (hmn : m ≤ n) (hn : 1 ≤ n) (A : ℝ) (H H' : Fin m → Fin n → Bool) :
    dist2 (ctx A d H) (Tp d H') = √(mis H H') / (density n d * n) := by
  have dn : 0 ≤ density n d * n := by rw [density]; positivity
  have e : ∑ i : Fin n, ∑ j, (Tp d H i j - Tp d H' i j) ^ 2 = mis H H' / (density n d * n) ^ 2 := by
    have k : ∀ i : Fin n, ∑ j, (Tp d H i j - Tp d H' i j) ^ 2 = if h : (i : ℕ) < m then ∑ j, (T d H ⟨i, h⟩ j - T d H' ⟨i, h⟩ j) ^ 2 else 0 := by
      intro i; simp only [Tp_apply]; split_ifs <;> simp
    simp only [k]
    rw [sum_pad hmn fun i => ∑ j, (T d H i j - T d H' i j) ^ 2, mis, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [T_apply, T_apply, ← sub_div, div_pow]
    cases H i j <;> cases H' i j <;> simp <;> ring
  change √(∑ i : Fin n, ∑ j, (Tp d H i j - Tp d H' i j) ^ 2) = _
  rw [e, Real.sqrt_div (by unfold mis; positivity), Real.sqrt_sq dn]

theorem tables {η : ℝ} (hη : 0 < η) (A : ℝ) (A1 : 1 ≤ A) (Aη : 1 / η ≤ A) : ∃ c : ℝ, 0 ≤ c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m n d e : ℕ, n₀ ≤ n → 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H H' : Fin m → Fin n → Bool, Regular d e H → Regular d e H' →
      ‖T d H‖ ≤ A * (1 / √n) → ‖T d H'‖ ≤ A * (1 / √n) →
        |dv d H - dv d H'| ≤ c * ((1 / √n) ^ 5 + (1 / √n) ^ 4 * √(mis H H') / n) := by
  obtain ⟨cv, N2, cv0, hv⟩ := value A
  obtain ⟨cc, cc0, hc⟩ := close A
  obtain ⟨cp, cp0, hp⟩ := point hη
  set X := 1 / η + 1 / η * (2 + 4 * (1 / η)) with hX
  set E := Real.exp X with hE
  have E0 : 0 < E := Real.exp_pos _
  set P := cp * (1 + 2 * A ^ 4 + A ^ 8) + A ^ 4 with hP
  have A0 : 0 ≤ A := by linarith
  have P0 : 0 ≤ P := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max N2 ((32 * A) ^ 2))
  refine ⟨E * cv * (1 + cc / η) + (P * (2 * cc) + cc) / η, by positivity, max n₁ 1, le_max_right _ _, ?_⟩
  intro m n d e hn hm hmn h1 h2 H H' h h' hT hT'
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have nn : max N2 ((32 * A) ^ 2) ≤ n := hn₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hd := pos_d hη h1
  set s := 1 / √(n : ℝ) with hs
  have s0 : 0 < s := by positivity
  have ns : s ^ 2 = 1 / n := by rw [hs, div_pow, Real.sq_sqrt n0.le, one_pow]
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr n1
  have sm : 32 * A * s ≤ 1 := by
    rw [hs, mul_one_div, div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans nn)
  have ox := ok_ctx hη A1 Aη hn1 hmn h1 h2 sm H h hT
  have oy := ok_ctx hη A1 Aη hn1 hmn h1 h2 sm H' h' hT'
  have ey : ctx A d H' = tab (ctx A d H) (Tp d H') := rfl
  have t4x := tS4 (d := d) hmn A H
  have t4y := tS4 (d := d) hmn A H'
  have sz := tS_le oy 3
  have hxs : (ctx A d H).s = s := rfl
  have hys : (ctx A d H').s = s := rfl
  have hyn : ((ctx A d H').n : ℝ) = n := rfl
  have v1 := hv (ctx A d H) (Tp d H') ox oy rfl ((le_max_left _ _).trans nn)
  obtain ⟨c1, c2, c3⟩ := hc (ctx A d H) (Tp d H') ox oy
  have p1 : pf (ctx A d H).T = R d H := pf_pad hmn hn1 hd H
  have p2 : pf (Tp d H') = R d H' := pf_pad hmn hn1 hd H'
  change |pf (ctx A d H).T - pf (n := n) (Tp d H') * (1 + e1 (ctx A d H) (tab (ctx A d H) (Tp d H')))| ≤
    cv * (s ^ 5 + s ^ 2 * |tS (ctx A d H) 4 - tS (tab (ctx A d H) (Tp d H')) 4|) at v1
  rw [p1, p2] at v1
  change _ ≤ cc * (s ^ 2 * dist2 (ctx A d H) (Tp d H')) at c1
  change _ ≤ cc * (s ^ 4 * dist2 (ctx A d H) (Tp d H')) at c2
  change _ ≤ cc * (s ^ 4 * dist2 (ctx A d H) (Tp d H')) at c3
  rw [dist_tab hmn hn1] at c1 c2 c3
  rw [hys, hyn] at sz
  norm_num only at sz
  rw [t4y] at sz
  set ε := √(mis H H') / (density n d * n) with hε
  have dn : 0 < density n d := by linarith
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ √(mis H H') / n / η := by
    rw [hε, div_div, mul_comm (density n d)]; gcongr
  set r := √(mis H H') / n with hr
  have r0 : 0 ≤ r := by positivity
  set ee := e1 (ctx A d H) (tab (ctx A d H) (Tp d H')) with hee
  have τ1 : tau d H' 2 ≤ A ^ 4 * s ^ 2 := by
    have k := (abs_le.mp sz).2
    have : 2 * (n : ℝ) * (A * s) ^ 4 = 2 * (A ^ 4 * s ^ 2) * (n * s ^ 2) := by ring
    rw [this, show (n : ℝ) * s ^ 2 = 1 by rw [ns]; field_simp] at k; linarith
  have τ0 := tau_nonneg (d := d) H' hn1 hmn
  have hT2 : ‖T d H'‖ ≤ 1 / 2 := hT'.trans (by linarith)
  obtain ⟨-, -, -, -, q0, q1, -⟩ := logG (by norm_num) (by norm_num) hmn hn1 hd H' h' hT2
  have s4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one s0.le s1 (by norm_num)
  have pt : |dv d H'| ≤ cp * (1 + 2 * A ^ 4 + A ^ 8) * s ^ 2 := by
    refine (hp m n d e hm hmn h1 h2 H' h' hT2).trans ?_
    have g1 : (m : ℝ) / n ^ 3 ≤ s ^ 2 := by
      rw [ns, div_le_div_iff₀ (by positivity) n0]
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith [mul_le_mul this n1 (by norm_num) n0.le, mul_le_mul n1 n1 (by norm_num) n0.le, pow_pos n0 3, pow_pos n0 2]
    have g2 : tau d H' 2 / n ≤ A ^ 4 * s ^ 2 := (div_le_self τ0 n1).trans τ1
    have g4 : tau d H' 2 ^ 2 ≤ A ^ 8 * s ^ 2 := by
      calc _ ≤ (A ^ 4 * s ^ 2) ^ 2 := by gcongr
        _ = A ^ 8 * s ^ 4 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ cp * (s ^ 2 + A ^ 4 * s ^ 2 + A ^ 4 * s ^ 2 + A ^ 8 * s ^ 2) := by gcongr; exact q1.trans τ1
      _ = _ := by ring
  set β := Real.exp (-bb m n d) with hβ
  have β0 : 0 < β := Real.exp_pos _
  have βE : β ≤ E := by
    rw [hβ, hE]; exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (bb_abs hη hn1 hmn h1 h2))
  have R1 : |β * R d H' - 1| ≤ P * s ^ 2 := by
    rw [show β * R d H' - 1 = dv d H' + tau d H' 2 / 4 by rw [dv]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ tau d H' 2 / 4), hP]; nlinarith
  set D4 := tS (ctx A d H) 4 - tS (tab (ctx A d H) (Tp d H')) 4 with hD4
  set D6 := tS (ctx A d H) 6 - tS (tab (ctx A d H) (Tp d H')) 6 with hD6
  set D3 := K3 (ctx A d H) - K3 (tab (ctx A d H) (Tp d H')) with hD3
  have e1' : ee = D4 / 8 + (D6 / 12 - D3 / 3) := rfl
  have rest : |D6 / 12 - D3 / 3| ≤ cc * (s ^ 4 * ε) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : 0 ≤ cc * (s ^ 4 * ε) := by positivity
    linarith
  have ea : |ee| ≤ 2 * cc * (s ^ 2 * ε) := by
    rw [e1']; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have : cc * (s ^ 4 * ε) ≤ cc * (s ^ 2 * ε) := by gcongr
    have : 0 ≤ cc * (s ^ 2 * ε) := by positivity
    linarith
  have D4τ : D4 / 8 = (tau d H 2 - tau d H' 2) / 4 := by rw [hD4, t4x, ← ey, t4y]; ring
  have id : dv d H - dv d H' = β * (R d H - R d H' * (1 + ee)) + (β * R d H' - 1) * ee + (D6 / 12 - D3 / 3) := by
    rw [dv, dv]; linear_combination D4τ + e1'
  rw [id]
  have a1 : |β * (R d H - R d H' * (1 + ee))| ≤ E * (cv * (s ^ 5 + s ^ 2 * (cc * (s ^ 2 * ε)))) := by
    rw [abs_mul, abs_of_pos β0]; gcongr; exact v1.trans (by gcongr)
  have a2 : |(β * R d H' - 1) * ee| ≤ P * s ^ 2 * (2 * cc * (s ^ 2 * ε)) := by rw [abs_mul]; gcongr
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) rest).trans ?_)
  have fin : s ^ 4 * √(mis H H') / n = s ^ 4 * r := by rw [hr]; ring
  rw [fin]
  calc _ = E * cv * s ^ 5 + (E * cv * cc + (P * (2 * cc) + cc)) * s ^ 4 * ε := by ring
    _ ≤ E * cv * s ^ 5 + (E * cv * cc + (P * (2 * cc) + cc)) * s ^ 4 * (r / η) := by gcongr
    _ = E * cv * s ^ 5 + (E * cv * (cc / η) + (P * (2 * cc) + cc) / η) * (s ^ 4 * r) := by ring
    _ ≤ _ := by
      have z1 : 0 ≤ (E * cv * (cc / η) + (P * (2 * cc) + cc) / η) * s ^ 5 := by positivity
      have z2 : 0 ≤ E * cv * (s ^ 4 * r) := by positivity
      linarith

end DiagonalGiven
