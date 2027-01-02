module

public import Review.SquaresRouteProof.Ratio

@[expose] public section

/-! # Relations modulo q ≤ exp(√n) with a large atom are rare -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginMatch SquaresAt
open scoped Classical

/-- The scale: all parameters are powers of L = n^(1/20). -/
def ell (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)

lemma ell_pow (n : ℕ) : ell n ^ 20 = n := by
  unfold ell
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma ell_nonneg (n : ℕ) : 0 ≤ ell n := by unfold ell; positivity

lemma ell_large (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ ell n := by
  refine ⟨⌈(max K 0) ^ 20⌉₊, fun n hn => ?_⟩
  have : (max K 0) ^ 20 ≤ ell n ^ 20 := by
    rw [ell_pow]; exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (le_max_left _ _).trans (le_of_pow_le_pow_left₀ (by norm_num) (ell_nonneg n) this)

lemma ell_sqrt (n : ℕ) : Real.sqrt n = ell n ^ 10 := by
  have h : (n : ℝ) = (ell n ^ 10) ^ 2 := by rw [← ell_pow n]; rw [ell_pow]; rw [← pow_mul, ell_pow]
  conv_lhs => rw [h]
  exact Real.sqrt_sq (by have := ell_nonneg n; positivity)

lemma ell_log {n : ℕ} (hn : 0 < n) : Real.log n = 20 * Real.log (ell n) := by
  conv_lhs => rw [← ell_pow n]
  rw [Real.log_pow]; norm_num

/-- Every residue modulo every prime factor of q misses many positions. -/
def Spread {n q : ℕ} (v : Fin n → ZMod q) : Prop :=
  ∀ P : ℕ, P.Prime → P ∣ q → ∀ c : ZMod q, ell n ^ 5 ≤ #{i | ¬ P ∣ (v i - c).val}

/-- The columns have a common inner product with v. -/
def Rela {n q : ℕ} (v : Fin n → ZMod q) (c : Fin n → Fin n → Bool) : Prop := ∃ t, ∀ k, ∑ i, (if c k i then v i else 0) = t

def Conc {n : ℕ} (κ : ℝ) (c : Fin n → Fin n → Bool) (q : ℕ) : Prop :=
  ∃ (_ : NeZero q) (v : Fin n → ZMod q), Rela v c ∧ Spread v ∧ 2 / q < T κ v ∧ Real.exp (-ell n) < T κ v

lemma pay_nonneg {n : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (d : ℕ) (F : (Fin n → Fin n → Bool) → Prop) : 0 ≤ pay p d F :=
  sum_nonneg fun c _ => by
    split_ifs
    · exact prod_nonneg fun k _ => wt_nonneg p0 p1 _
    · exact le_rfl

lemma pay_exists {n : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (d : ℕ) {ι : Type} (S : Finset ι) (F : (Fin n → Fin n → Bool) → Prop)
    (G : ι → (Fin n → Fin n → Bool) → Prop) (h : ∀ c, F c → ∃ x ∈ S, G x c) : pay p d F ≤ ∑ x ∈ S, pay p d (G x) := by
  unfold pay
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  have w : 0 ≤ ∏ k, wt p (c k) := prod_nonneg fun k _ => wt_nonneg p0 p1 _
  have t0 : ∀ x ∈ S, 0 ≤ (if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = d) ∧ G x c then ∏ k, wt p (c k) else 0) := by
    intro x _; split_ifs; exacts [w, le_rfl]
  split_ifs with hc
  · obtain ⟨x, hx, hg⟩ := h c hc.2.2
    exact le_trans (le_of_eq (ite_eq_left ⟨hc.1, hc.2.1, hg⟩).symm) (single_le_sum (f := fun x => if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = d) ∧ G x c then ∏ k, wt p (c k) else 0) t0 hx)
  · exact sum_nonneg t0

/-- The finite form for one q, for all parameters. -/
lemma conc_one {n q M M' m d : ℕ} (hn : n = M + M') (n0 : 0 < n) (q2 : 2 ≤ q) {η p U : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (l1 : 15 / ell n ^ 4 ≤ η / 8 / 2) (l2 : 10 * ell n ≤ Real.exp (η / 8 * ell n / 2)) (l3 : 100 ≤ ell n)
    (hm : 11 * ell n + 11 * ell n ^ 6 ≤ m) (U0 : 0 ≤ U)
    (hU : ∀ e' : Fin n → ℕ, ∑ y : Fin M' → Fin n → Bool, (if (∀ k, #{i | y k i = true} = d) ∧ ∀ i, #{k | y k i = true} = e' i then ∏ k, wt p (y k) else 0) ≤ U) :
    pay (n := n) p d (fun c => Conc (η / 8) c q) ≤
      q * ((40 / η / Real.sqrt n) ^ M * U * (4 ^ n * (q ^ m * (2 ^ n * (40 / ell n) ^ M * Real.exp (ell n * M'))))) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ell n := ⟨_, rfl⟩
  let 𝒜 : Finset (Fin n → ZMod q) := univ.filter fun w => (∃ v : Fin n → ZMod q, Spread v ∧ 2 / q < T (η / 8) v ∧ Real.exp (-ell n) < T (η / 8) v ∧ ∃ b, w = fun i => v i - v b) ∧
    ∃ I : Finset (Fin n), #(I ∪ badpos I w) ≤ m ∧ ell n / 40 * T (η / 8) w ≤ ret I w ∧ Real.exp (-ell n) ≤ T (η / 8) w
  have AF := anti_finite (q := q) hn n0 hη hη1 p1 p2 (L := ell n) (τ := ell n) (m := m) (d := d) (by linarith) (by linarith) (fun _ => d) U0 hU 𝒜
    (fun v hv => (mem_filter.1 hv).2.2)
  refine le_trans ?_ AF
  subst hn
  unfold pay
  refine sum_le_sum fun c _ => ?_
  have w : 0 ≤ ∏ k, wt p (c k) := prod_nonneg fun k _ => wt_nonneg (by linarith) (by linarith) _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    apply h2
    obtain ⟨c1, c2, i, v, ⟨t, ht⟩, sp, t1, t2⟩ := h1
    have L0 : 0 < ell (M + M') := by linarith
    have ce : ((⌈20 * (ell (M + M') / 2)⌉₊ : ℕ) : ℝ) ≤ 11 * ell (M + M') := by
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * (ell (M + M') / 2) by positivity)).le
      linarith
    obtain ⟨b, I, i1, i2⟩ := greedy_T (κ := η / 8) (L := ell (M + M')) (D := ell (M + M') ^ 5) (A := ell (M + M') / 2) (B := 11 * ell (M + M') ^ 6) (by positivity) l1 l2 l3
      (by nlinarith [pow_pos L0 3, pow_pos L0 4, mul_le_mul l3 l3 (by norm_num) L0.le]) n0 sp t1 (by positivity) (by rwa [show -(2 * (ell (M + M') / 2)) = -ell (M + M') by ring]) (by positivity)
      (by calc _ ≤ 11 * ell (M + M') * ell (M + M') ^ 5 := by gcongr
            _ = _ := by ring)
    have tr : T (η / 8) (fun i => v i - v b) = T (η / 8) v := by
      simp only [sub_eq_add_neg]; exact T_translate _ v (-v b)
    refine ⟨c1, c2, fun i => v i - v b, mem_filter.2 ⟨mem_univ _, ⟨v, sp, t1, t2, b, rfl⟩, I, ?_, by rw [tr]; exact i2, by rw [tr]; exact t2.le⟩, t - d • v b, fun k => ?_⟩
    · have : (#(I ∪ badpos I fun i => v i - v b) : ℝ) ≤ m := by linarith
      exact_mod_cast this
    · rw [← ht k, ← c1 k, card_eq_sum_ones, sum_filter, sum_smul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
  · exact w
  · exact le_rfl

end SquaresRt
