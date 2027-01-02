module

public import Review.SquaresCountProof.ListAnswer

@[expose] public section

/-! # Lists of rows with an atypical pattern are few -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

/-- Hoeffding's inequality for the count of one letter. -/
lemma letter_tail {A : Type} [Fintype A] (μ : A → ℝ) (μ0 : ∀ x, 0 ≤ μ x) (μ1 : ∑ x, μ x = 1) (t : A) (n : ℕ) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 2) :
    ∑ Z : Fin n → A, (if γ * n < |(#{k | Z k = t} : ℝ) - μ t * n| then ∏ k, μ (Z k) else 0) ≤ 2 * Real.exp (-(γ ^ 2 / 4 * n)) := by
  have mt1 : μ t ≤ 1 := by rw [← μ1]; exact single_le_sum (f := μ) (fun x _ => μ0 x) (mem_univ t)
  let S : (Fin n → A) → ℝ := fun Z => (#{k | Z k = t} : ℝ) - μ t * n
  have mgf : ∀ l : ℝ, |l| ≤ 1 → ∑ Z : Fin n → A, (∏ k, μ (Z k)) * Real.exp (l * S Z) ≤ Real.exp (l ^ 2 * n) := by
    intro l hl
    have e1 : ∀ Z : Fin n → A, (∏ k, μ (Z k)) * Real.exp (l * S Z) = ∏ k, μ (Z k) * Real.exp (l * ((if Z k = t then 1 else 0) - μ t)) := by
      intro Z
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib]
      congr 3
      simp only [S]
      rw [card_filter]; push_cast; simp [mul_comm]
    have e2 : ∑ x, μ x * Real.exp (l * ((if x = t then 1 else 0) - μ t)) = μ t * Real.exp (l * (1 - μ t)) + (1 - μ t) * Real.exp (-(l * μ t)) := by
      rw [← add_sum_erase _ _ (mem_univ t), ite_eq_left rfl]
      congr 1
      have : 1 - μ t = ∑ x ∈ univ.erase t, μ x := by rw [← μ1, ← add_sum_erase _ _ (mem_univ t)]; ring
      rw [this, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [ite_eq_right (ne_of_mem_erase hx)]; congr 2; ring
    have e3 := sum_pow' (univ : Finset A) (fun x => μ x * Real.exp (l * ((if x = t then 1 else 0) - μ t))) n
    rw [Fintype.piFinset_univ] at e3
    calc _ = ∑ Z : Fin n → A, ∏ k, μ (Z k) * Real.exp (l * ((if Z k = t then 1 else 0) - μ t)) := sum_congr rfl fun Z _ => e1 Z
      _ = (∑ x, μ x * Real.exp (l * ((if x = t then 1 else 0) - μ t))) ^ n := by rw [e3]
      _ ≤ Real.exp (l ^ 2) ^ n := by
          refine pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (μ0 x) (Real.exp_pos _).le) ?_ n
          rw [e2]; exact one_bit (μ0 t) mt1 hl
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  obtain ⟨l, hl⟩ : ∃ l, l = γ / 2 := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have l1 : |l| ≤ 1 := by rw [abs_of_nonneg l0, hl]; linarith
  have m1 := mgf l l1
  have m2 := mgf (-l) (by rw [abs_neg]; exact l1)
  rw [neg_sq] at m2
  have pt : ∀ Z : Fin n → A, (if γ * n < |S Z| then ∏ k, μ (Z k) else 0) ≤
      ((∏ k, μ (Z k)) * Real.exp (l * S Z) + (∏ k, μ (Z k)) * Real.exp (-l * S Z)) * Real.exp (-(l * (γ * n))) := by
    intro Z
    have b0 : 0 ≤ ∏ k, μ (Z k) := prod_nonneg fun k _ => μ0 _
    split_ifs with h
    · rw [← mul_add, mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
      refine le_mul_of_one_le_right b0 ?_
      have p1 := Real.exp_pos (l * S Z + -(l * (γ * n)))
      have p2 := Real.exp_pos (-l * S Z + -(l * (γ * n)))
      rcases lt_abs.1 h with h | h
      · have : 1 ≤ Real.exp (l * S Z + -(l * (γ * n))) := Real.one_le_exp (by nlinarith)
        linarith
      · have : 1 ≤ Real.exp (-l * S Z + -(l * (γ * n))) := Real.one_le_exp (by nlinarith)
        linarith
    · positivity
  calc _ ≤ _ := sum_le_sum fun Z _ => pt Z
    _ = (∑ Z : Fin n → A, (∏ k, μ (Z k)) * Real.exp (l * S Z) + ∑ Z : Fin n → A, (∏ k, μ (Z k)) * Real.exp (-l * S Z)) * Real.exp (-(l * (γ * n))) := by
        rw [← sum_mul, sum_add_distrib]
    _ ≤ (Real.exp (l ^ 2 * n) + Real.exp (l ^ 2 * n)) * Real.exp (-(l * (γ * n))) := by gcongr
    _ = _ := by rw [← two_mul, mul_assoc, ← Real.exp_add, hl]; congr 2; ring

/-- The independent value of a pattern frequency. -/
def freq {h : ℕ} (p : ℝ) (t : Fin h → Bool) : ℝ := ∏ l, if t l then p else 1 - p

/-- Some pattern of the list is not within γ of its independent frequency. -/
def Atyp {h n : ℕ} (γ p : ℝ) (x : Fin h → Fin n → Bool) : Prop :=
  ∃ t : Fin h → Bool, γ < |(#{k | ∀ l, x l k = t l} : ℝ) / n - freq p t|

lemma atyp_count {h n a : ℕ} {γ p : ℝ} (g0 : 0 < γ) (g1 : γ ≤ 2) (p0 : 0 < p) (p1 : p < 1) (n0 : 0 < n) (ha : (a : ℝ) = p * n) :
    (#{x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : ℝ) ≤
      2 ^ (h + 1) * Real.exp ((h * Real.binEntropy p - γ ^ 2 / 4) * n) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  let μ : (Fin h → Bool) → ℝ := bt p
  have μ0 : ∀ x, 0 ≤ μ x := fun x => bt_nonneg p0.le p1.le x
  have wt : ∀ x : Fin h → Fin n → Bool, (∀ l, #{k | x l k = true} = a) → ∏ k, μ (fun l => x l k) = Real.exp (-(h * (n * Real.binEntropy p))) := by
    intro x hx
    simp only [μ, bt]
    rw [prod_comm]
    have : ∀ l, ∏ k, (if x l k then p else 1 - p) = Real.exp (-(n * Real.binEntropy p)) := by
      intro l
      rw [row_bits p (x l), MarginPairs.ones (x l) |>.symm.trans (hx l), weight_exp p0 p1 ha]
    simp only [this, prod_const, card_univ, Fintype.card_fin]
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have big : (#{x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : ℝ) * Real.exp (-(h * (n * Real.binEntropy p))) ≤
      ∑ t : Fin h → Bool, 2 * Real.exp (-(γ ^ 2 / 4 * n)) := by
    have tails : ∀ t : Fin h → Bool, ∑ Z : Fin n → Fin h → Bool, (if γ * n < |(#{k | Z k = t} : ℝ) - μ t * n| then ∏ k, μ (Z k) else 0) ≤
        2 * Real.exp (-(γ ^ 2 / 4 * n)) := by
      intro t
      have := letter_tail μ μ0 (by rw [← bt_sum (J := Fin h) p]; exact sum_congr (by ext; simp) fun _ _ => rfl) t n g0.le g1
      refine le_trans (le_of_eq ?_) this
      exact sum_congr (by ext; simp) fun _ _ => by congr!
    refine le_trans ?_ (sum_le_sum fun t _ => tails t)
    rw [← nsmul_eq_mul, ← sum_const]
    have e : ∑ x ∈ ({x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : Finset _), Real.exp (-(h * (n * Real.binEntropy p))) =
        ∑ x ∈ ({x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : Finset _), ∏ k, μ (fun l => x l k) :=
      sum_congr rfl fun x hx => (wt x (mem_filter.1 hx).2.1).symm
    rw [e]
    let F : (Fin n → Fin h → Bool) → ℝ := fun Z => ∑ t : Fin h → Bool, if γ * n < |(#{k | Z k = t} : ℝ) - μ t * n| then ∏ k, μ (Z k) else 0
    have F0 : ∀ Z, 0 ≤ F Z := fun Z => sum_nonneg fun t _ => by
      split_ifs
      · exact prod_nonneg fun k _ => μ0 _
      · exact le_rfl
    calc _ ≤ ∑ x ∈ ({x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : Finset _), F (fun k l => x l k) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨-, -, t, ht⟩ := mem_filter.1 hx
          have ht' : γ * n < |(#{k | (fun l => x l k) = t} : ℝ) - μ t * n| := by
            have e1 : (univ.filter fun k => (fun l => x l k) = t) = univ.filter fun k => ∀ l, x l k = t l := by
              ext k; rw [mem_filter, mem_filter, funext_iff]
            rw [e1]
            have : (#{k | ∀ l, x l k = t l} : ℝ) - μ t * n = ((#{k | ∀ l, x l k = t l} : ℝ) / n - freq p t) * n := by
              rw [sub_mul, div_mul_cancel₀ _ nr.ne']; rfl
            rw [this, abs_mul, abs_of_pos nr]
            gcongr
          refine le_trans (le_of_eq (ite_eq_left ht').symm) (single_le_sum (f := fun t => if γ * n < |(#{k | (fun l => x l k) = t} : ℝ) - μ t * n| then ∏ k, μ (fun l => x l k) else 0) (fun t _ => ?_) (mem_univ t))
          split_ifs
          · exact prod_nonneg fun k _ => μ0 _
          · exact le_rfl
      _ ≤ ∑ x : Fin h → Fin n → Bool, F (fun k l => x l k) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => F0 _
      _ = ∑ Z, F Z := Fintype.sum_equiv (Equiv.piComm fun (_ : Fin h) (_ : Fin n) => Bool) _ _ fun x => rfl
      _ = _ := sum_comm
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at big
  refine big.trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  calc _ = 2 ^ (h + 1) * (Real.exp (-(γ ^ 2 / 4 * n)) * Real.exp (h * (n * Real.binEntropy p))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The centered list. -/
def cenq {h n : ℕ} (a : ℕ) (x : Fin h → Fin n → Bool) (l : Fin h) (k : Fin n) : ℚ := (if x l k then 1 else 0) - (a : ℚ) / n

lemma cenq_real {h n a : ℕ} {p : ℝ} (n0 : 0 < n) (ha : (a : ℝ) = p * n) (x : Fin h → Fin n → Bool) (l : Fin h) (k : Fin n) :
    ((cenq a x l k : ℚ) : ℝ) = (if x l k then 1 else 0) - p := by
  have : (n : ℝ) ≠ 0 := by positivity
  have hp : p = (a : ℝ) / n := by rw [ha]; field_simp
  unfold cenq; rw [hp]; push_cast; split_ifs <;> simp

lemma cenq_sum {h n a : ℕ} (n0 : 0 < n) {x : Fin h → Fin n → Bool} (hx : ∀ l, #{k | x l k = true} = a) (l : Fin h) : ∑ k, cenq a x l k = 0 := by
  have : (n : ℚ) ≠ 0 := by positivity
  unfold cenq
  rw [sum_sub_distrib]
  have e : ∑ k, (if x l k then (1 : ℚ) else 0) = a := by rw [← hx l, card_filter]; push_cast; rfl
  rw [e]; simp; field_simp; ring

/-- An atypical list of independent centered words in the row space. -/
def AtypRow (h : ℕ) {n : ℕ} (γ p : ℝ) (a : ℕ) (X : Table n n) : Prop :=
  ∃ x : Fin h → Fin n → Bool, (∀ l, #{k | x l k = true} = a) ∧ LinearIndependent ℚ (cenq a x) ∧ Atyp γ p x ∧
    ∀ l, (fun k => ((cenq a x l k : ℚ) : ℝ)) ∈ Submodule.span ℝ (Set.range fun i k => (if X i k then (1 : ℝ) else 0) - p)

theorem atypical_rows {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hγ : 0 < γ) (hγ1 : γ ≤ 2) (h : ℕ) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => Core p X ∧ AtypRow h γ p a X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₁, H⟩ := list_rows hη hη1 (show 0 < γ ^ 2 / 8 by positivity) h
  obtain ⟨n₂, h2⟩ := large (show 0 < γ ^ 2 / 8 by positivity) (2 ^ (h + 1))
  refine ⟨c, c0, max n₁ (max n₂ 1), ?_⟩
  intro n hn p p1 p2 a ha
  let L : Finset (Fin h → Fin n → ℚ) := ({x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : Finset _).image (cenq a) |>.filter fun w => LinearIndependent ℚ w
  have cL : (#L : ℝ) ≤ Real.exp ((h * Real.binEntropy p - γ ^ 2 / 8) * n) := by
    calc (#L : ℝ) ≤ (#{x : Fin h → Fin n → Bool | (∀ l, #{k | x l k = true} = a) ∧ Atyp γ p x} : ℝ) :=
          Nat.cast_le.2 ((card_filter_le _ _).trans card_image_le)
      _ ≤ _ := atyp_count hγ hγ1 (by linarith) (by linarith) (by omega) ha
      _ ≤ Real.exp (γ ^ 2 / 8 * n) * Real.exp ((h * Real.binEntropy p - γ ^ 2 / 4) * n) := by
          gcongr
          linarith [h2 n (by omega), Real.add_one_le_exp (γ ^ 2 / 8 * n)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine le_trans (MarginPairs.pr_mono fun X _ hX => ?_) (H n (by omega) p p1 p2 a ha L cL ?_)
  · obtain ⟨core, x, x1, x2, x3, x4⟩ := hX
    exact ⟨core, cenq a x, mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, x1, x3⟩), x2⟩, x4⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    exact ⟨h2, cenq_sum (by omega) (mem_filter.1 hx).2.1⟩

end SquaresCt
