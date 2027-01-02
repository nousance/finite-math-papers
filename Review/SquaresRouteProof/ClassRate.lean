module

public import Review.SquaresRouteProof.Class
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Large primes have no large class: the count -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical Topology

lemma log_scale (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ Real.log n ∧ K * Real.log n ^ 6 ≤ ell n := by
  obtain ⟨K', hK'⟩ : ∃ K', K' = max K 1 := ⟨_, rfl⟩
  have K0 : 0 < K' := hK' ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 6)).bound (show (0 : ℝ) < 1 / (K' * 20 ^ 6) by positivity)
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨n₁, H⟩ := ell_large (max x₀ (Real.exp (max K 0)))
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have h := H n (by omega)
  have a1 := (le_max_left _ _).trans h
  have a2 := (le_max_right _ _).trans h
  have L0 : 0 < ell n := (Real.exp_pos _).trans_le a2
  have a3 : max K 0 ≤ Real.log (ell n) := (Real.le_log_iff_exp_le L0).2 a2
  have k0 := le_max_right K 0
  have k1 := le_max_left K 0
  rw [ell_log (by omega : 0 < n)]
  refine ⟨by linarith, ?_⟩
  have b := hx _ a1
  simp only [id, Real.norm_eq_abs, abs_of_pos L0] at b
  have b := (le_abs_self _).trans b
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at b
  have : K ≤ K' := hK' ▸ le_max_left _ _
  calc K * (20 * Real.log (ell n)) ^ 6 ≤ K' * (20 * Real.log (ell n)) ^ 6 := by gcongr
    _ = Real.log (ell n) ^ 6 * (K' * 20 ^ 6) := by ring
    _ ≤ _ := b

/-- Differences of columns on few rows are independent over the rows. -/
lemma rows_diff {n h a : ℕ} {p : ℝ} (hh : h + 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    (ρ : Fin h ↪ Fin n) (k₀ : Fin n) : LinearIndependent ℚ fun l k => ((SquaresLn.bi (X (ρ l) k) - SquaresLn.bi (X (ρ l) k₀) : ℤ) : ℚ) := by
  have n0 : 0 < n := by omega
  have ind := rows_indep hh ha hX ρ
  have nq : (n : ℚ) ≠ 0 := by positivity
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro g hg
  apply ind g
  have h1 : ∀ k, ∑ l, g l * ((SquaresLn.bi (X (ρ l) k) : ℤ) : ℚ) = ∑ l, g l * ((SquaresLn.bi (X (ρ l) k₀) : ℤ) : ℚ) := by
    intro k
    have := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    push_cast at this
    simp only [mul_sub, sum_sub_distrib] at this
    linarith
  have cb : ∀ l k, cenq a (fun l => X (ρ l)) l k = ((SquaresLn.bi (X (ρ l) k) : ℤ) : ℚ) - (a : ℚ) / n := by
    intro l k; unfold cenq SquaresLn.bi; split_ifs <;> simp
  have h2 : ∀ k, ∑ l, g l * cenq a (fun l => X (ρ l)) l k = ∑ l, g l * cenq a (fun l => X (ρ l)) l k₀ := by
    intro k
    simp only [cb, mul_sub, sum_sub_distrib, h1 k]
  have h3 : ∑ k, ∑ l, g l * cenq a (fun l => X (ρ l)) l k = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    rw [← mul_sum, cenq_sum n0 (fun l => reg.1 (ρ l)), mul_zero]
  simp only [h2] at h3
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left nq
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [h2 k, h4]

/-- A class of a prime modulus gives the event of `class_one`. -/
lemma class_event {n a P r : ℕ} [NeZero P] (hP : P.Prime) {p κ β : ℝ} (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (hX : Core p X)
    {u : Fin n → ℤ} (hu : SquaresLn.Rel X u) (c : ℤ) (r2 : 2 ≤ r) (rn : r ≤ n) (hr : r ≤ #{i | (P : ℤ) ∣ u i - c}) (k₀ : Fin n)
    (hT : T κ (fun i => (u i : ZMod P)) ≤ β) : ∃ ρ f : Fin (n - r) → Fin n, Cls κ β ρ f k₀ (SquaresLn.tr X) := by
  obtain ⟨R, hR, cR⟩ := exists_subset_card_eq hr
  have cc : #Rᶜ = n - r := by rw [card_compl, cR, Fintype.card_fin]
  let ρ : Fin (n - r) ↪ Fin n := (Rᶜ.orderEmbOfFin cc).toEmbedding
  have rn : ∀ i, i ∈ R ∨ ∃ l, ρ l = i := by
    intro i
    by_cases h : i ∈ R
    · exact Or.inl h
    · right
      have : i ∈ Set.range (Rᶜ.orderEmbOfFin cc) := by rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_compl.2 h)
      exact this
  have ρR : ∀ l, ρ l ∉ R := fun l => mem_compl.1 (Rᶜ.orderEmbOfFin_mem cc l)
  have z : ∀ i ∈ R, ((u i - c : ℤ) : ZMod P) = 0 := fun i hi => (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 (mem_fl.1 (hR hi)).2
  let w : Fin (n - r) → ZMod P := fun l => ((u (ρ l) - c : ℤ) : ZMod P)
  have ew : ∀ i, ez ρ w i = ((u i - c : ℤ) : ZMod P) := by
    intro i
    unfold ez
    rcases rn i with h | ⟨l, rfl⟩
    · rw [z i h]
      exact sum_eq_zero fun l _ => ite_eq_right fun e => ρR l (by rw [e]; exact h)
    · rw [sum_eq_single l (fun m _ hm => ite_eq_right fun e => hm (ρ.injective e)) (by simp), ite_eq_left rfl]
  obtain ⟨t, ht⟩ : ∃ t : ZMod P, ∀ k, ip ρ w (SquaresLn.tr X k) = t := by
    obtain ⟨⟨c₀, h⟩, -⟩ := hu
    refine ⟨((c₀ - c * a : ℤ) : ZMod P), fun k => ?_⟩
    have e : ∑ i, (u i - c) * SquaresLn.bi (X i k) = c₀ - c * a := by
      simp only [sub_mul, sum_sub_distrib, h k, ← mul_sum]
      rw [SquaresLn.col_int (d := a) reg k]
    rw [← e, ← ip_ez]; push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [ew]; show (if X i k then _ else _) = _
    unfold SquaresLn.bi; split_ifs <;> simp
  let A : Matrix (Fin (n - r)) (Fin n) ℤ := fun l k => SquaresLn.bi (X (ρ l) k) - SquaresLn.bi (X (ρ l) k₀)
  obtain ⟨f, -, hf⟩ := minor A (rows_diff (by omega) ha reg hX ρ k₀)
  have tp : dif ρ f k₀ (SquaresLn.tr X) = (A.submatrix id f).transpose := by funext i j; rfl
  refine ⟨ρ, f, P, hP, inferInstance, w, by rw [tp, Matrix.det_transpose]; exact hf, ?_, ?_, fun k => (ht k).trans (ht k₀).symm⟩
  · rw [tp, Matrix.det_transpose]
    refine prime_dvd hP _ (w := w) (fun w0 => ?_) fun k => ?_
    · obtain ⟨i, hi⟩ := exc_nonempty hP hu c
      refine (mem_fl.1 hi).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).1 ?_)
      rw [← ew, w0]; unfold ez; simp
    · have e : ∀ k, ip ρ w (SquaresLn.tr X k) = ∑ l, w l * ((SquaresLn.bi (X (ρ l) k) : ℤ) : ZMod P) := by
        intro k; unfold ip SquaresLn.bi; exact sum_congr rfl fun l _ => by show (if X (ρ l) k then _ else _) = _; split_ifs <;> simp
      have h1 := ht (f k)
      have h2 := ht k₀
      rw [e] at h1 h2
      calc _ = ∑ l, (w l * ((SquaresLn.bi (X (ρ l) (f k)) : ℤ) : ZMod P) - w l * ((SquaresLn.bi (X (ρ l) k₀) : ℤ) : ZMod P)) := by
            refine sum_congr rfl fun l _ => ?_
            rw [show A.submatrix id f l k = SquaresLn.bi (X (ρ l) (f k)) - SquaresLn.bi (X (ρ l) k₀) from rfl]
            push_cast; ring
        _ = 0 := by rw [sum_sub_distrib, h1, h2, sub_self]
  · have : (ez ρ w) = fun i => (u i : ZMod P) + (-(c : ZMod P)) := by funext i; rw [ew]; push_cast; ring
    rw [this, T_translate]; exact hT

lemma class_numbers {n r : ℕ} {L l : ℝ} (n0 : 0 < n) (hl : l = Real.log n) (l1 : 1 ≤ l) (hL : 1000 * l ^ 6 ≤ L) (PW : L ^ 20 = n) (h1 : (n : ℝ) / l ^ 2 ≤ r) (rn : r ≤ n) (r2 : 2 ≤ r) :
    Real.exp (n * l + 2 * n) * (((n ^ (n - r)) * (n ^ (n - r) * n) : ℕ) * ((n.factorial : ℝ) ^ 2 * (2 * Real.exp (-(L / 4))) ^ (n - (n - r + 1)))) ≤ Real.exp (-(4 / 5 * n)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have np : ∀ k : ℕ, (n : ℝ) ^ k = Real.exp (k * l) := by intro k; rw [Real.exp_nat_mul, hl, Real.exp_log nr]
  have l6 : l ≤ l ^ 6 := le_self_pow₀ l1 (by norm_num)
  have l3 : l ^ 3 ≤ l ^ 6 := pow_le_pow_right₀ l1 (by norm_num)
  have L0 : 1000 ≤ L := by linarith
  have e1 : ((n ^ (n - r)) * (n ^ (n - r) * n) : ℕ) ≤ n ^ (2 * n) := by
    calc _ = n ^ (2 * (n - r) + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right n0 (by omega)
  have e1' : (((n ^ (n - r)) * (n ^ (n - r) * n) : ℕ) : ℝ) ≤ Real.exp ((2 * n : ℕ) * l) := by
    rw [← np]; exact_mod_cast e1
  have e2 : (n.factorial : ℝ) ^ 2 ≤ Real.exp ((2 * n : ℕ) * l) := by
    rw [← np]
    calc (n.factorial : ℝ) ^ 2 ≤ ((n : ℝ) ^ n) ^ 2 := by gcongr; exact_mod_cast Nat.factorial_le_pow n
      _ = _ := by ring
  have e3 : 2 * Real.exp (-(L / 4)) ≤ Real.exp (1 - L / 4) := by
    rw [sub_eq_add_neg, Real.exp_add]; gcongr; linarith [Real.exp_one_gt_d9]
  rw [show n - (n - r + 1) = r - 1 by omega]
  calc _ ≤ Real.exp (n * l + 2 * n) * (Real.exp ((2 * n : ℕ) * l) * (Real.exp ((2 * n : ℕ) * l) * Real.exp (1 - L / 4) ^ (r - 1))) := by gcongr
    _ = Real.exp (n * l + 2 * n + ((2 * n : ℕ) * l + ((2 * n : ℕ) * l + (r - 1 : ℕ) * (1 - L / 4)))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
        have r2' : (2 : ℝ) ≤ r := by exact_mod_cast r2
        have a1 : L / 8 ≤ L / 4 - 1 := by linarith
        have a2 : (r : ℝ) / 2 ≤ r - 1 := by linarith
        have a3 : (n : ℝ) / l ^ 2 / 2 * (L / 8) ≤ (r - 1) * (L / 4 - 1) := by
          calc _ ≤ (r : ℝ) / 2 * (L / 8) := by gcongr
            _ ≤ _ := mul_le_mul a2 a1 (by linarith) (by linarith)
        have a4 : (n : ℝ) * (10 * l) ≤ n / l ^ 2 / 2 * (L / 8) := by
          have : 160 * l ^ 3 ≤ L := by nlinarith [pow_pos (show 0 < l by linarith) 3]
          calc (n : ℝ) * (10 * l) = n / l ^ 2 / 2 * (160 * l ^ 3 / 8) := by field_simp; ring
            _ ≤ _ := by gcongr
        nlinarith

theorem class_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ∃ u, SquaresLn.Rel X u ∧ ∃ P : ℕ, P.Prime ∧ Real.exp (ell n / 4) < P ∧
    ∃ c : ℤ, (n : ℝ) / Real.log n ^ 2 ≤ #{i | (P : ℤ) ∣ u i - c} := by
  obtain ⟨n₁, H1⟩ := ratio hη
  obtain ⟨n₂, H2⟩ := log_scale 1000
  let β : ℕ → ℝ := fun n => 2 * Real.exp (-(ell n / 4))
  let R : ℕ → ℕ := fun n => ⌈(n : ℝ) / Real.log n ^ 2⌉₊
  have facts : ∀ n : ℕ, n₂ ≤ n → 1 ≤ n → 1 ≤ Real.log n ∧ 1000 * Real.log n ^ 6 ≤ ell n ∧ R n ≤ n ∧ 2 ≤ R n := by
    intro n hn n1
    obtain ⟨a1, a2⟩ := H2 n hn
    have nr : (0 : ℝ) < n := by exact_mod_cast n1
    have l1 : 1 ≤ Real.log n := by linarith
    refine ⟨l1, a2, Nat.ceil_le.2 (div_le_self nr.le (one_le_pow₀ l1)), ?_⟩
    have : 1 < R n := by
      apply Nat.lt_ceil.2
      rw [lt_div_iff₀ (by positivity)]
      have PW := ell_pow n
      have b1 : Real.log n ^ 2 ≤ Real.log n ^ 6 := pow_le_pow_right₀ l1 (by norm_num)
      have b0 : 1 ≤ Real.log n ^ 6 := one_le_pow₀ l1
      have b2 : ell n ≤ ell n ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      push_cast; linarith
    omega
  have cnt : Negl η fun n _ _ X => ∃ z : (Fin (n - R n) → Fin n) × (Fin (n - R n) → Fin n) × Fin n, Cls (η / 8) (β n) z.1 z.2.1 z.2.2 (SquaresLn.tr X) := by
    refine negl_count _ (max n₁ (max n₂ 1)) fun n hn p p1 p2 a ha => ?_
    obtain ⟨l1, hL, rn, r2⟩ := facts n (by omega) (by omega)
    refine (H1 n (by omega) p p1 p2 a ha fun c => ∃ z : (Fin (n - R n) → Fin n) × (Fin (n - R n) → Fin n) × Fin n, Cls (η / 8) (β n) z.1 z.2.1 z.2.2 c).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (class_numbers (by omega) rfl l1 hL (ell_pow n) (Nat.le_ceil _) rn r2)
    have L0 : 1000 ≤ ell n := by have : 1 ≤ Real.log n ^ 6 := one_le_pow₀ l1
                                 linarith
    have β1 : β n ≤ 1 := by
      have : Real.exp (-(ell n / 4)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
      show 2 * Real.exp (-(ell n / 4)) ≤ 1
      linarith
    refine (pay_exists (by linarith) (by linarith) a univ _ (fun z c => Cls (η / 8) (β n) z.1 z.2.1 z.2.2 c) fun c ⟨z, hz⟩ => ⟨z, mem_univ _, hz⟩).trans ?_
    refine (sum_le_sum fun z _ => class_one (by omega) z.1 z.2.1 z.2.2 hη hη1 p1 p2 (by positivity) β1).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_univ]
    congr 2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rfl
  refine negl_mono (negl_or (heavy_rare hη hη1) cnt) (max n₂ 1) fun n hn p p1 p2 a ha X reg core hE => ?_
  obtain ⟨u, hu, P, hP, big, c, hc⟩ := hE
  obtain ⟨l1, hL, rn, r2⟩ := facts n (by omega) (by omega)
  haveI : NeZero P := ⟨hP.ne_zero⟩
  by_cases hv : Heavy (η / 8) u P
  · exact Or.inl ⟨u, hu, P, hP.two_le, Or.inr hP, hv⟩
  right
  have hT : T (η / 8) (fun i => (u i : ZMod P)) ≤ β n := by
    by_contra h
    apply hv
    have h := not_le.1 h
    have L0 := ell_nonneg n
    refine ⟨inferInstance, lt_of_le_of_lt ?_ h, lt_of_le_of_lt ?_ h⟩
    · show 2 / (P : ℝ) ≤ 2 * Real.exp (-(ell n / 4))
      rw [Real.exp_neg, div_eq_mul_inv]; gcongr
    · show _ ≤ 2 * Real.exp (-(ell n / 4))
      have : Real.exp (-ell n) ≤ Real.exp (-(ell n / 4)) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-(ell n / 4))]
  obtain ⟨ρ, f, h⟩ := class_event hP ha reg core hu c r2 rn (Nat.ceil_le.2 (hc.trans (le_of_eq (by congr!)))) ⟨0, by omega⟩ hT
  exact ⟨(ρ, f, ⟨0, by omega⟩), h⟩

end SquaresRt
