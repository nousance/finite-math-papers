module

public import Review.SquaresMainProof.Completions

@[expose] public section

/-! # The core is negligible, given a good third row -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

/-- Every pair of rows has a third row with a small common divisor. -/
def Sel {n : ℕ} (ε : ℝ) (X : Table n n) : Prop :=
  ∀ a : Fin n → ℤ, SquaresLn.Rel X a → ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧
    (Int.gcd (a i - a j) (a i - a k) : ℝ) ≤ Real.exp (ε * n)

def SelRare (η ε : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    prob n a (fun X => Core p X ∧ ¬ Sel ε X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n)

def mu (p : ℝ) : ℝ := 3 * (p * (1 - p)) * Real.log 3

lemma mixed_lower {n : ℕ} {γ p : ℝ} (n0 : 0 < n) {X : Table n n} (h : ¬ BadRows 3 γ p X) (ρ : Fin 3 ↪ Fin n) :
    (3 * (p * (1 - p)) - 2 * γ) * n ≤ #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2} := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have typ : ∀ t : Fin 3 → Bool, (#{k | ∀ l, X (ρ l) k = t l} : ℝ) ≤ (freq p t + γ) * n := by
    intro t
    by_contra hc
    push Not at hc
    apply h
    refine ⟨ρ, t, ?_⟩
    rw [← lt_div_iff₀ nr] at hc
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have f0 := typ fun _ => false
  have f1 := typ fun _ => true
  have e0 : freq p (fun _ : Fin 3 => false) = (1 - p) ^ 3 := by simp [freq]
  have e1 : freq p (fun _ : Fin 3 => true) = p ^ 3 := by simp [freq]
  rw [e0] at f0
  rw [e1] at f1
  have cov : (univ : Finset (Fin n)) ⊆ (univ.filter fun k => weight3 ρ X k = 1 ∨ weight3 ρ X k = 2) ∪
      ((univ.filter fun k => ∀ l, X (ρ l) k = (fun _ : Fin 3 => false) l) ∪ univ.filter fun k => ∀ l, X (ρ l) k = (fun _ : Fin 3 => true) l) := by
    intro k _
    simp only [mem_union, mem_filter, mem_univ, true_and, weight3, Fin.sum_univ_three, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
    rcases h0 : X (ρ 0) k <;> rcases h1 : X (ρ 1) k <;> rcases h2 : X (ρ 2) k <;> simp [h0, h1, h2]
  have c := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fin] at c
  have c' : (n : ℝ) ≤ #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2} + (#{k | ∀ l, X (ρ l) k = (fun _ : Fin 3 => false) l} + #{k | ∀ l, X (ρ l) k = (fun _ : Fin 3 => true) l}) := by
    exact_mod_cast c
  have e : (3 * (p * (1 - p)) - 2 * γ) * n = n - ((1 - p) ^ 3 + γ) * n - (p ^ 3 + γ) * n := by ring
  linarith

/-- The larger diameter is on the left. -/
def Ori {n : ℕ} (X : Table n n) : Prop :=
  ∃ a b : Fin n → ℤ, SquaresLn.Rel X a ∧ SquaresLn.Rel (tr X) b ∧ ∃ i j, i ≠ j ∧
    (∀ l m, |a l - a m| ≤ |a i - a j|) ∧ ∀ l m, |b l - b m| ≤ |a i - a j|

lemma ori_or {n a : ℕ} (hn : 2 ≤ n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (good : SquaresLn.Good a X) : Ori X ∨ Ori (tr X) := by
  obtain ⟨u, hu, -, iu, -⟩ := SquaresLn.vectors hn (d := a) reg good
  obtain ⟨v, hv, -, iv, -⟩ := SquaresLn.vectors hn (d := a) (SquaresLn.regular_tr reg) (SquaresLn.good_tr good)
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have top : ∀ w : Fin n → ℤ, Function.Injective w → ∃ i j, i ≠ j ∧ ∀ l m, |w l - w m| ≤ |w i - w j| := by
    intro w hw
    obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin n × Fin n => |w q.1 - w q.2|
    refine ⟨i, j, ?_, fun l m => h (l, m)⟩
    rintro rfl
    have := h (⟨0, by omega⟩, ⟨1, by omega⟩)
    simp only [sub_self, abs_zero] at this
    have := hw (sub_eq_zero.1 (abs_nonpos_iff.1 this))
    simp at this
  obtain ⟨i, j, ij, h1⟩ := top u iu
  obtain ⟨i', j', ij', h2⟩ := top v iv
  rcases le_total |v i' - v j'| |u i - u j| with h | h
  · exact Or.inl ⟨u, v, hu, hv, i, j, ij, h1, fun l m => (h2 l m).trans h⟩
  · exact Or.inr ⟨v, u, hv, hu, i', j', ij', h2, fun l m => (h1 l m).trans h⟩

/-- Four negligible events, on both sides. -/
lemma eight_terms {c₁ c₂ c₃ c₄ : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ K : ℝ,
      2 * (Real.exp (K - c₁ * n) + Real.exp (K - c₂ * n) + Real.exp (K - c₃ * n) + Real.exp (K - c₄ * n)) ≤ Real.exp (K - c * n) := by
  obtain ⟨c, hc⟩ : ∃ x, x = min (min c₁ c₂) (min c₃ c₄) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨c / 2, by positivity, ⌈16 / c⌉₊, fun n hn K => ?_⟩
  have w : ∀ c', c ≤ c' → Real.exp (K - c' * n) ≤ Real.exp (K - c * n) := by intro c' h; gcongr
  have w1 := w c₁ (by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _))
  have w2 := w c₂ (by rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _))
  have w3 := w c₃ (by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _))
  have w4 := w c₄ (by rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _))
  have eight : (8 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈16 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    have := (Nat.le_ceil (16 / c)).trans this
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * n)]
  calc _ ≤ 8 * Real.exp (K - c * n) := by linarith
    _ ≤ Real.exp (c / 2 * n) * Real.exp (K - c * n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma poly_small {κ : ℝ} (hκ : 0 < κ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (n : ℝ) ^ 3 * (6 * (4 * ((⌈Real.exp (κ / 4 * n)⌉₊ : ℝ) * n ^ 2) + 2) * (n + 1) ^ 2) ≤ Real.exp (κ * n) := by
  obtain ⟨n₁, h1⟩ := log_small (show 0 < κ / 21 by positivity)
  obtain ⟨n₂, h2⟩ := large (show 0 < κ / 3 by positivity) 240
  refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have a1 : (n : ℝ) ^ 7 ≤ Real.exp (κ / 3 * n) := by
    calc (n : ℝ) ^ 7 = Real.exp ((7 : ℕ) * Real.log n) := by rw [Real.exp_natCast_mul, Real.exp_log n0]
      _ ≤ _ := Real.exp_le_exp.2 (by have := h1 n (by omega); push_cast; linarith)
  have a2 : (240 : ℝ) ≤ Real.exp (κ / 3 * n) := by linarith [h2 n (by omega), Real.add_one_le_exp (κ / 3 * n)]
  have a3 : Real.exp (κ / 4 * n) ≤ Real.exp (κ / 3 * n) := by
    apply Real.exp_le_exp.2; gcongr; norm_num
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (κ / 4 * n) := ⟨_, rfl⟩
  have e1 : 1 ≤ e := he ▸ Real.one_le_exp (by positivity)
  rw [← he] at a3 ⊢
  have g : (⌈e⌉₊ : ℝ) ≤ 2 * e := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have en : 1 ≤ e * n ^ 2 := one_le_mul_of_one_le_of_one_le e1 (one_le_pow₀ n1)
  calc _ ≤ (n : ℝ) ^ 3 * (6 * (4 * ((2 * e) * n ^ 2) + 2 * (e * n ^ 2)) * (n + n) ^ 2) := by gcongr; linarith
    _ = 240 * n ^ 7 * e := by ring
    _ ≤ Real.exp (κ / 3 * n) * Real.exp (κ / 3 * n) * Real.exp (κ / 3 * n) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem core_rare {ν : ℝ} (hν : 0 < ν) (sel : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → SelRare η (ν / 16)) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨η, hη'⟩ : ∃ η, η = min (ν / 4) (1 / 2) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη']; positivity
  have hη1 : η ≤ 1 / 2 := by rw [hη']; exact min_le_right _ _
  have hη2 : η ≤ ν / 4 := by rw [hη']; exact min_le_left _ _
  have l3 : Real.log 3 < 6 / 5 := by
    have : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h1 := Real.log_two_lt_d9
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have l3' : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨c₁, c1, n₁, H1⟩ := patterns_rows hη hη1 (show 0 < ν / 16 by positivity) 3
  obtain ⟨c₂, c2, n₂, H2⟩ := others_rare hη hη1
  obtain ⟨c₃, c3, n₃, H3⟩ := sel η hη hη1
  obtain ⟨n₄, H4⟩ := poly_small (show 0 < ν / 4 by positivity)
  obtain ⟨c, c0, n₅, H5⟩ := eight_terms c1 c2 c3 (show 0 < ν / 2 by positivity)
  refine ⟨c, c0, max n₁ (max n₂ (max n₃ (max n₄ (max n₅ 2)))), ?_⟩
  intro n hn p p0 p1 hp a ha
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have H0 : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg p0.le p1.le
  have big : ν ≤ 4 * (p * (1 - p)) := by
    have q0 : 0 < p * (1 - p) := mul_pos p0 (by linarith)
    have : mu p ≤ 4 * (p * (1 - p)) := by unfold mu; nlinarith
    linarith
  have h1 : η ≤ p := by nlinarith
  have h2 : p ≤ 1 - η := by nlinarith
  obtain ⟨G, hG⟩ : ∃ G, G = ⌈Real.exp (ν / 16 * n)⌉₊ := ⟨_, rfl⟩
  let S : Table n n → Prop := fun X => Core p X ∧ ¬ BadRows 3 (ν / 16) p X ∧ ¬ Other a X ∧ Sel (ν / 16) X ∧ Ori X
  let T : Table n n → Prop := fun X => (Core p X ∧ BadRows 3 (ν / 16) p X) ∨ (Core p X ∧ Other a X) ∨ (Core p X ∧ ¬ Sel (ν / 16) X) ∨ S X
  have cT : ∀ X, Core p X → Ori X → T X := by
    intro X hX o
    by_cases b1 : BadRows 3 (ν / 16) p X
    · exact Or.inl ⟨hX, b1⟩
    by_cases b2 : Other a X
    · exact Or.inr (Or.inl ⟨hX, b2⟩)
    by_cases b3 : Sel (ν / 16) X
    · exact Or.inr (Or.inr (Or.inr ⟨hX, b1, b2, b3, o⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hX, b3⟩))
  have s0 : prob n a (Core p) ≤ prob n a T + prob n a (fun X => T (tr X)) :=
    pr_or fun X reg hX => (ori_or (by omega) reg (core_good (by omega) ha hX)).imp (cT X hX) (cT _ (core_tr hX))
  have s1 : prob n a (fun X => T (tr X)) = prob n a T := pr_tr T
  have s2 : prob n a T ≤ prob n a (fun X => Core p X ∧ BadRows 3 (ν / 16) p X) + (prob n a (fun X => Core p X ∧ Other a X) +
      (prob n a (fun X => Core p X ∧ ¬ Sel (ν / 16) X) + prob n a S)) :=
    (pr_or fun X _ h => h).trans (add_le_add le_rfl ((pr_or fun X _ h => h).trans (add_le_add le_rfl (pr_or fun X _ h => h))))
  have b4 : prob n a S ≤ Real.exp (-(n * Real.binEntropy p) - ν / 2 * n) := by
    apply MarginGain.Answer.pr_bound (Real.exp_pos _).le
    obtain ⟨R, hR⟩ : ∃ R, R = #{Y : Table n n | MarginLowRank.Answer.Regular a a Y} := ⟨_, rfl⟩
    have RR : #{X : Table n n | Reg a a X} = R := by
      rw [hR]; congr 1; ext X; simp only [mem_filter, mem_univ, true_and]; exact (MarginLowRank.Answer.reg_same a a X).symm
    rw [RR]
    obtain ⟨W, hW⟩ : ∃ W, W = ⌈(3 * (p * (1 - p)) - 2 * (ν / 16)) * n⌉₊ := ⟨_, rfl⟩
    let Sρ : (Fin 3 ↪ Fin n) → Finset (Table n n) := fun ρ => univ.filter fun X => MarginLowRank.Answer.Regular a a X ∧ S X ∧ Marked G ρ X
    have each : ∀ ρ, #(Sρ ρ) * 3 ^ W ≤ 6 * (4 * (G * n ^ 2) + 2) * (n + 1) ^ 2 * R := by
      intro ρ
      rw [hR]
      refine survivors ρ (Sρ ρ) (fun X hX => (mem_filter.1 hX).2.1) (fun X hX => core_good (by omega) ha (mem_filter.1 hX).2.2.1.1)
        (fun X hX => (mem_filter.1 hX).2.2.2) (fun X hX => (mem_filter.1 hX).2.2.1.2.2.1) fun X hX => ?_
      rw [hW]
      exact Nat.ceil_le.2 (mixed_lower (by omega) (mem_filter.1 hX).2.2.1.2.1 ρ)
    have sub : ({X : Table n n | Reg a a X ∧ S X} : Finset _) ⊆ univ.biUnion Sρ := by
      intro X hX
      obtain ⟨-, reg, hS⟩ := mem_filter.1 hX
      obtain ⟨u, v, hu, hv, i, j, ij, d1, d2⟩ := hS.2.2.2.2
      obtain ⟨k, ki, kj, g⟩ := hS.2.2.2.1 u hu i j ij
      have inj : Function.Injective ![i, j, k] := by
        intro x y e
        fin_cases x <;> fin_cases y <;> simp at e ⊢ <;> first | exact ij e | exact ij e.symm | exact ki e | exact ki e.symm | exact kj e | exact kj e.symm
      refine mem_biUnion.2 ⟨⟨![i, j, k], inj⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, (MarginLowRank.Answer.reg_same a a X).2 reg, hS, u, v, hu, hv, d1, d2, ?_⟩⟩
      rw [hG]
      exact_mod_cast g.trans (Nat.le_ceil _)
    have cρ : (Fintype.card (Fin 3 ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ 3 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast Nat.descFactorial_le_pow n 3
    have pw : Real.exp ((mu p - ν / 4) * n) ≤ (3 : ℝ) ^ W := by
      have w1 : (3 * (p * (1 - p)) - 2 * (ν / 16)) * n ≤ W := by rw [hW]; exact Nat.le_ceil _
      calc _ ≤ Real.exp (W * Real.log 3) := by
            apply Real.exp_le_exp.2
            refine le_trans ?_ (mul_le_mul_of_nonneg_right w1 l3'.le)
            have : (3 * (p * (1 - p)) - 2 * (ν / 16)) * n * Real.log 3 = (mu p - ν / 8 * Real.log 3) * n := by unfold mu; ring
            rw [this]
            have : ν / 8 * Real.log 3 ≤ ν / 4 := by nlinarith
            gcongr
        _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have P := H4 n (by omega)
    rw [show ν / 4 / 4 * (n : ℝ) = ν / 16 * n by ring, ← hG] at P
    have tot : (#{X : Table n n | Reg a a X ∧ S X} : ℝ) * (3 : ℝ) ^ W ≤ Real.exp (ν / 4 * n) * R := by
      calc _ ≤ (∑ ρ, (#(Sρ ρ) : ℝ)) * (3 : ℝ) ^ W := by
            gcongr; exact_mod_cast (card_le_card sub).trans card_biUnion_le
        _ = ∑ ρ, (#(Sρ ρ) : ℝ) * (3 : ℝ) ^ W := by rw [sum_mul]
        _ ≤ ∑ _ρ : Fin 3 ↪ Fin n, (6 * (4 * ((G : ℝ) * n ^ 2) + 2) * (n + 1) ^ 2 * R) := sum_le_sum fun ρ _ => by exact_mod_cast each ρ
        _ = (Fintype.card (Fin 3 ↪ Fin n) : ℝ) * (6 * (4 * ((G : ℝ) * n ^ 2) + 2) * (n + 1) ^ 2 * R) := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 3 * (6 * (4 * ((G : ℝ) * n ^ 2) + 2) * (n + 1) ^ 2 * R) := by gcongr
        _ = (n : ℝ) ^ 3 * (6 * (4 * ((G : ℝ) * n ^ 2) + 2) * (n + 1) ^ 2) * R := by ring
        _ ≤ _ := by gcongr
    have tot2 := (mul_le_mul_of_nonneg_left pw (Nat.cast_nonneg #{X : Table n n | Reg a a X ∧ S X})).trans tot
    rw [← le_div_iff₀ (Real.exp_pos _)] at tot2
    refine le_trans (Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ fun _ h => h)) (tot2.trans ?_)
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, mul_comm (R : ℝ), ← mul_assoc, ← Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    nlinarith
  have q1 := H1 n (by omega) p h1 h2 a ha
  have q2 := H2 n (by omega) p h1 h2 a ha
  have q3 := H3 n (by omega) p h1 h2 a ha
  refine le_trans ?_ (H5 n (by omega) (-(n * Real.binEntropy p)))
  linarith

end SquaresCt
