module

public import Review.DiagonalLogProof.Floor
public import Review.MarginRate.Solution
public import Review.MarginMatchProof.Rows

@[expose] public section

/-! # Corollary 1.2: events on the rank -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open FiniteMath.Verification.MarginRate (rank deficiency minRank)
open scoped Classical Matrix.Norms.L2Operator Nat

variable {m n d e : ℕ}

theorem rank_perm (H : Fin m → Fin n → Bool) (τ : Equiv.Perm (Fin n)) : rank (fun i j => H i (τ j)) = rank H := by
  unfold rank
  exact Matrix.rank_submatrix (Matrix.of fun i j => if H i j then (1 : ℝ) else 0) (Equiv.refl _) τ

/-- The size of L for the two rank events. -/
theorem rank_events {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (m n d e : ℕ), m₀ ≤ m → m ≤ n → η ≤ density n d → density n d ≤ 1 - η →
    m * d = n * e → ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n d e →
      (∃ L : ℝ, pr m n d e (fun H => deficiency H = k) = Real.exp (-L) ∧ L ≤ 2 * k * n) ∧
      ∃ L : ℝ, pr m n d e (fun H => k ≤ deficiency H) = Real.exp (-L) ∧ L ≤ 2 * k * n := by
  by_cases h2' : η ≤ 1 / 2
  swap
  · refine ⟨1, le_rfl, fun m n d e _ _ h1 h2 => ?_⟩
    exfalso; linarith
  obtain ⟨m₀, h⟩ := FiniteMath.Verification.MarginRate.rate hη h2' one_pos
  refine ⟨max m₀ 1, le_max_right _ _, fun m n d e hm hmn h1 h2 hc k hk hk' => ?_⟩
  have hm0 : 1 ≤ m := (le_max_right _ _).trans hm
  have hn := hm0.trans hmn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : d ≤ n := by
    have : density n d ≤ 1 := by linarith
    rw [density, div_le_one n0] at this; exact_mod_cast this
  have a1 : (d : ℝ) = density n d * n := by rw [density]; field_simp
  have a2 : (e : ℝ) = density n d * m := by
    have : (m : ℝ) * d = n * e := by exact_mod_cast hc
    rw [density]; field_simp; linarith
  obtain ⟨g1, g2, -⟩ := h m n ((le_max_left _ _).trans hm) hmn _ h1 h2 d e a1 a2 k hk hk'
  have ch : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  have key : ∀ E : (Fin m → Fin n → Bool) → Prop, ((n.choose d : ℕ) : ℝ) ^ (-((1 + 1 : ℝ) * k)) ≤ pr m n d e E →
      ∃ L : ℝ, pr m n d e E = Real.exp (-L) ∧ L ≤ 2 * k * n := by
    intro E hE
    have p0 : 0 < pr m n d e E := lt_of_lt_of_le (Real.rpow_pos_of_pos ch _) hE
    refine ⟨-Real.log (pr m n d e E), by rw [neg_neg, Real.exp_log p0], ?_⟩
    have l := Real.log_le_log (Real.rpow_pos_of_pos ch _) hE
    rw [Real.log_rpow ch] at l
    have c : Real.log (n.choose d) ≤ n := by
      have : ((n.choose d : ℕ) : ℝ) ≤ Real.exp n := by
        have h1 : ((n.choose d : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n d
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        calc _ ≤ (2 : ℝ) ^ n := h1
          _ ≤ Real.exp 1 ^ n := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; simp
      rw [Real.log_le_iff_le_exp ch]; exact this
    have : (k : ℝ) * Real.log (n.choose d) ≤ k * n := by gcongr
    linarith
  exact ⟨key _ g1, key _ (g1.trans g2)⟩

theorem rate_bound {L : ℝ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hL : L ≤ 2 * k * n) (L0 : 0 ≤ L) :
    m * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4 ≤ 6 * (m * Real.sqrt k / (n : ℝ) ^ (5 / 2 : ℝ) + k ^ 2 / n ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have s : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr n0
  have p : (n : ℝ) ^ (5 / 2 : ℝ) = n ^ 2 * Real.sqrt n := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add n0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have b1 : Real.sqrt (1 + L) ≤ 2 * (Real.sqrt k * Real.sqrt n) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt n0.le]
    nlinarith
  have c1 : m * Real.sqrt (1 + L) / n ^ 3 ≤ 2 * (m * Real.sqrt k / (n : ℝ) ^ (5 / 2 : ℝ)) := by
    calc m * Real.sqrt (1 + L) / n ^ 3 ≤ m * (2 * (Real.sqrt k * Real.sqrt n)) / n ^ 3 := by gcongr
      _ = _ := by
        rw [p, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
        calc _ = 2 * m * Real.sqrt k * n ^ 2 * (Real.sqrt n * Real.sqrt n) := by ring
          _ = _ := by rw [s]; ring
  have c2 : L / (n : ℝ) ^ 3 ≤ 2 * (k ^ 2 / n ^ 2) := by
    calc L / (n : ℝ) ^ 3 ≤ (2 * k * n) / n ^ 3 := by gcongr
      _ = 2 * ((k : ℝ) / n ^ 2) := by field_simp
      _ ≤ _ := by gcongr; nlinarith
  have c3 : L ^ 2 / (n : ℝ) ^ 4 ≤ 4 * (k ^ 2 / n ^ 2) := by
    calc L ^ 2 / (n : ℝ) ^ 4 ≤ (2 * k * n) ^ 2 / n ^ 4 := by gcongr
      _ = _ := by field_simp; ring
  have z : 0 ≤ m * Real.sqrt k / (n : ℝ) ^ (5 / 2 : ℝ) := by positivity
  linarith

/-- Corollary 1.2, in terms of R. -/
theorem rank_loss {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ (κ C : ℝ) (m₀ : ℕ), 0 < κ ∧ 0 < C ∧ 1 ≤ m₀ ∧
    ∀ (m n d e : ℕ), m₀ ≤ m → m ≤ n → η ≤ density n d → density n d ≤ 1 - η → m * d = n * e →
    ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n d e → (k : ℝ) ≤ κ * n →
      ∀ E : (Fin m → Fin n → Bool) → Prop, (E = fun H => deficiency H = k) ∨ (E = fun H => k ≤ deficiency H) →
      |mean m n d e E (R d) / mean m n d e (fun _ => True) (R d) - 1| ≤ C * (m * Real.sqrt k / (n : ℝ) ^ (5 / 2 : ℝ) + k ^ 2 / n ^ 2) := by
  obtain ⟨κ, C, κ0, κ1, C0, h⟩ := transfer hη hw
  obtain ⟨m₀, hm₀, h'⟩ := rank_events hη
  refine ⟨κ / 2, C * 6, m₀, by positivity, by positivity, hm₀, ?_⟩
  intro m n d e hm hmn h1 h2 hc k hk hk' hkn E hE
  have hm1 := hm₀.trans hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hm1.trans hmn
  obtain ⟨a, b⟩ := h' m n d e hm hmn h1 h2 hc k hk hk'
  have ex : ∃ L : ℝ, pr m n d e E = Real.exp (-L) ∧ L ≤ 2 * k * n := by rcases hE with rfl | rfl <;> assumption
  obtain ⟨L, hL, hLn⟩ := ex
  have L0 := (fam_pos hL).2.2
  have bound : L ≤ κ * n ^ 2 := by
    refine hLn.trans ?_
    calc 2 * (k : ℝ) * n ≤ 2 * (κ / 2 * n) * n := by gcongr
      _ = _ := by ring
  refine (h m n d e hm1 hmn h1 h2 E L hL bound).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_bound (hm1.trans hmn) hk hLn L0) C0.le

/-- rk H = rk T + 1. -/
theorem rank_eq (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) : rank H = (T d H).rank + 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have δ0 : 0 < density n d := by rw [density]; positivity
  refine le_antisymm ?_ (rank_T hm hn hd H h)
  have e : (Matrix.of fun i j => if H i j then (1 : ℝ) else 0) = (density n d * n) • T d H + Matrix.vecMulVec (fun _ => density n d) (fun _ => 1) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, T_apply, Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
    field_simp; ring
  rw [rank, e]
  refine (_root_.MarginMatch.rank_add _ _).trans (add_le_add ?_ (Matrix.rank_vecMulVec_le _ _))
  have : (density n d * n) • T d H = T d H * ((density n d * n) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by simp
  rw [this]; exact Matrix.rank_mul_le_left _ _

/-- The complement. -/
def co (H : Fin m → Fin n → Bool) : Fin m → Fin n → Bool := fun i j => !H i j

theorem co_co (H : Fin m → Fin n → Bool) : co (co H) = H := by funext i j; simp [co]

theorem co_reg (H : Fin m → Fin n → Bool) (h : Regular d e H) : Regular (n - d) (m - e) (co H) := by
  constructor
  · intro i
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => H i j = true)
    rw [h.1 i, card_univ, Fintype.card_fin] at this
    have e2 : #{j | co H i j = true} = #{j | ¬ H i j = true} := by congr 1 <;> simp [co]
    rw [e2]; omega
  · intro j
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => H i j = true)
    rw [h.2 j, card_univ, Fintype.card_fin] at this
    have e2 : #{i | co H i j = true} = #{i | ¬ H i j = true} := by congr 1 <;> simp [co]
    rw [e2]; omega

theorem rank_co (hm : 1 ≤ m) (hd : 1 ≤ d) (hdn : d < n) (H : Fin m → Fin n → Bool) (h : Regular d e H) : rank (co H) = rank H := by
  have hn : 1 ≤ n := by omega
  have hd' : 1 ≤ n - d := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have c : ((n - d : ℕ) : ℝ) = n - d := by push_cast [hdn.le]; ring
  have d0' : (0 : ℝ) < n - d := by rw [← c]; exact_mod_cast hd'
  rw [rank_eq hm hn hd H h, rank_eq hm hn hd' (co H) (co_reg H h)]
  congr 1
  have le : ∀ {d d' : ℕ} (H H' : Fin m → Fin n → Bool) (x : ℝ), T d H = x • T d' H' → (T d H).rank ≤ (T d' H').rank := by
    intro d d' H H' x hx
    have : x • T d' H' = T d' H' * (x • (1 : Matrix (Fin n) (Fin n) ℝ)) := by simp
    rw [hx, this]; exact Matrix.rank_mul_le_left _ _
  have e1 : T (n - d) (co H) = (-(d : ℝ) / (n - d)) • T d H := by
    ext i j
    rw [Matrix.smul_apply, T_apply, T_apply, smul_eq_mul, density, density, c, co]
    have : (n : ℝ) - d ≠ 0 := d0'.ne'
    cases H i j <;> simp <;> field_simp <;> ring
  have e2 : T d H = (-(n - d : ℝ) / d) • T (n - d) (co H) := by
    rw [e1, smul_smul]
    have : (-(n - d : ℝ) / d) * (-(d : ℝ) / (n - d)) = 1 := by have := d0'.ne'; field_simp
    rw [this, one_smul]
  exact le_antisymm (le _ _ _ e1) (le _ _ _ e2)

theorem pr_co (hd : d ≤ n) (he : e ≤ m) (E : (Fin m → Fin n → Bool) → Prop) :
    pr m n d e E = pr m n (n - d) (m - e) fun H => E (co H) := by
  have key : ∀ P Q : (Fin m → Fin n → Bool) → Prop, (∀ H, P H → Q (co H)) → (∀ H, Q H → P (co H)) →
      #(univ.filter P) = #(univ.filter Q) := by
    intro P Q h1 h2
    refine card_nbij' co co ?_ ?_ (fun H _ => co_co H) (fun H _ => co_co H)
    · intro H hH; exact mem_filter.mpr ⟨mem_univ _, h1 H (mem_filter.mp hH).2⟩
    · intro H hH; exact mem_filter.mpr ⟨mem_univ _, h2 H (mem_filter.mp hH).2⟩
  have back : ∀ H : Fin m → Fin n → Bool, Regular (n - d) (m - e) H → Regular d e (co H) := fun H h => by
    have := co_reg H h
    rwa [Nat.sub_sub_self hd, Nat.sub_sub_self he] at this
  have k1 := key (fun H => Regular d e H ∧ E H) (fun H => Regular (n - d) (m - e) H ∧ E (co H))
    (fun H h => ⟨co_reg H h.1, by rw [co_co]; exact h.2⟩) (fun H h => ⟨back H h.1, h.2⟩)
  have k2 := key (fun H => Regular d e H) (fun H => Regular (n - d) (m - e) H) (fun H h => co_reg H h) back
  have q1 : fam m n d e E = univ.filter fun H => Regular d e H ∧ E H := rfl
  have q2 : fam m n (n - d) (m - e) (fun H => E (co H)) = univ.filter fun H => Regular (n - d) (m - e) H ∧ E (co H) := by
    ext H; rw [mem_fam, mem_filter]; simp
  rw [pr_eq, pr_eq, q1, q2]
  refine congrArg₂ (fun x y : ℝ => x / y) (congrArg Nat.cast ?_) (congrArg Nat.cast ?_)
  · convert k1
  · convert k2

theorem deficiency_attained (η : ℝ) (hη : 0 < η) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n d : ℕ, n₀ ≤ n → η ≤ density n d → density n d ≤ 1 - η →
    1 ≤ n - minRank n n d d := by
  by_cases h2' : η ≤ 1 / 2
  swap
  · refine ⟨1, le_rfl, fun n d _ h1 h2 => ?_⟩
    exfalso; linarith
  obtain ⟨C, h⟩ := FiniteMath.Verification.MarginRate.minRank_log hη h2'
  obtain ⟨N, hN⟩ := exists_nat_ge ((4 * |C| + 1) ^ 2)
  refine ⟨max N 2, by have := le_max_right N 2; omega, fun n d hn h1 h2 => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a1 : (d : ℝ) = density n d * n := by rw [density]; field_simp
  have b := h n n hn2 le_rfl _ h1 h2 d d a1 a1
  have big : (4 * |C| + 1) ^ 2 ≤ n := hN.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr n0
  have s : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  have s1 : 4 * |C| + 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le big
  have l : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_sub_one_of_pos s0
    have e : Real.log n = 2 * Real.log (Real.sqrt n) := by rw [Real.log_sqrt n0.le]; ring
    rw [e]; linarith
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have : C * Real.log n ≤ |C| * (2 * Real.sqrt n) := by
    calc _ ≤ |C| * Real.log n := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have k : (minRank n n d d : ℝ) < n := by
    have c0 := abs_nonneg C
    nlinarith
  have : minRank n n d d < n := by exact_mod_cast k
  omega

theorem pr_congr {P Q : (Fin m → Fin n → Bool) → Prop} (h : ∀ H, Regular d e H → (P H ↔ Q H)) : pr m n d e P = pr m n d e Q := by
  have : fam m n d e P = fam m n d e Q := by
    ext H; rw [mem_fam, mem_fam]; exact and_congr_right fun hr => h H hr
  rw [pr_eq, pr_eq, this]

/-- Forbidding loops in a square adjacency matrix. -/
theorem loops {η : ℝ} (hη : 0 < η) (hw : HansonWrightStatement) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (n d : ℕ), n₀ ≤ n → 1 ≤ n →
    η ≤ density n d → density n d ≤ 1 - η →
      0 < pr n n d d (fun X => rank X < n) ∧
      |pr n n d d (fun X => rank X < n ∧ ∀ i, X i i = false) / pr n n d d (fun X => ∀ i, X i i = false) / pr n n d d (fun X => rank X < n) - 1| ≤
        C * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨κ, C, m₀, κ0, C0, m1, h⟩ := rank_loss hη hw
  obtain ⟨n₁, _, h1⟩ := deficiency_attained η hη
  obtain ⟨n₂, _, h2⟩ := rank_events hη
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / κ)
  refine ⟨C * 2, m₀ + n₁ + n₂ + N, by positivity, ?_⟩
  intro n d hn hn1 g1 g2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hd1 := pos_d hη g1
  have hdn : d < n := by
    have : density n d < 1 := by linarith
    rw [density, div_lt_one n0] at this; exact_mod_cast this
  have eδ : density n (n - d) = 1 - density n d := by
    rw [density, density]; push_cast [hdn.le]; field_simp
  have g1' : η ≤ density n (n - d) := by rw [eδ]; linarith
  have g2' : density n (n - d) ≤ 1 - η := by rw [eδ]; linarith
  have att := h1 n (n - d) (by omega) g1' g2'
  have att0 := h1 n d (by omega) g1 g2
  have low : ∀ X : Fin n → Fin n → Bool, (1 ≤ deficiency X ↔ rank X < n) := by
    intro X; unfold deficiency; omega
  have big : (1 : ℕ) ≤ κ * n := by
    have : 1 / κ ≤ n := hN.trans (by exact_mod_cast (by omega : N ≤ n))
    rw [div_le_iff₀ κ0] at this; push_cast; linarith
  have key := h n n (n - d) (n - d) (by omega) le_rfl g1' g2' (by ring) 1 le_rfl att big _ (Or.inr rfl)
  have hP := permute (m := n) (n := n) (d := n - d) (e := n - d) hn1 (by omega) (Function.Embedding.refl (Fin n)) (fun H => 1 ≤ deficiency H)
    (fun τ H hH => by unfold deficiency at hH ⊢; rw [rank_perm]; exact hH)
  rw [← hP] at key
  have inv : ∀ H : Fin n → Fin n → Bool, Regular (n - d) (n - d) H → (rank (co H) < n ↔ 1 ≤ deficiency H) := fun H hH => by
    rw [rank_co hn1 (by omega) (by omega) H hH, low]
  have lo : ∀ H : Fin n → Fin n → Bool, (∀ i, co H i i = false) ↔ Prescribed (Function.Embedding.refl (Fin n)) H := fun H => by
    simp [co, Prescribed]
  have q1 : pr n n d d (fun X => rank X < n ∧ ∀ i, X i i = false) =
      pr n n (n - d) (n - d) fun H => 1 ≤ deficiency H ∧ Prescribed (Function.Embedding.refl (Fin n)) H := by
    rw [pr_co hdn.le hdn.le]; exact pr_congr fun H hH => and_congr (inv H hH) (lo H)
  have q2 : pr n n d d (fun X => ∀ i, X i i = false) = pr n n (n - d) (n - d) (Prescribed (Function.Embedding.refl (Fin n))) := by
    rw [pr_co hdn.le hdn.le]; exact pr_congr fun H hH => lo H
  have q3 : pr n n d d (fun X => rank X < n) = pr n n (n - d) (n - d) fun H => 1 ≤ deficiency H := by
    rw [pr_co hdn.le hdn.le]; exact pr_congr fun H hH => inv H hH
  refine ⟨?_, ?_⟩
  · obtain ⟨-, L, hL, -⟩ := h2 n n (n - d) (n - d) (by omega) le_rfl g1' g2' (by ring) 1 le_rfl att
    rw [q3, hL]; exact Real.exp_pos _
  · rw [q1, q2, q3]
    refine key.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0.le
    have e1 : (n : ℝ) * Real.sqrt (1 : ℕ) / (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [show (-(3 / 2) : ℝ) = 1 - 5 / 2 by norm_num, Real.rpow_sub n0, Real.rpow_one]; simp
    have e2 : ((1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by
      calc ((1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_neg n0.le, Real.rpow_two]; simp
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    rw [e1]; linarith

end DiagonalLog
