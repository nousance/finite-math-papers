module

public import Review.ExpansionSingleProof.Patterns
public import Review.ExpansionSecondProof.Asym
public import Review.ExpansionLinkProof.MatchingPolynomial
public import Review.ExpansionFixed.Solution
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

/-! # Asymptotics for single blocks -/

noncomputable section
namespace FiniteMath.SingleBlock

open Finset Filter Asymptotics Topology
open scoped Classical Nat

variable {n k : ℕ}

def pr (n : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℝ := ((univ.filter E).card : ℝ) / 2^(n*n)

def RowBlock (k : ℕ) (x : Fin n → Fin n → Bool) : Prop :=
  ∃ t ≤ k, ∃ Z J : Finset (Fin n), Disjoint Z J ∧ Z.card = t ∧ J.card = k - t + 1 ∧
    (∀ i ∈ Z, ∀ j, x i j = false) ∧ ∀ i ∈ J, ∀ i' ∈ J, x i = x i'

def Block (k : ℕ) (x : Fin n → Fin n → Bool) : Prop := RowBlock k x ∨ RowBlock k fun i j => x j i

theorem rowBlock_iff (hn : k < n) (x : Fin n → Fin n → Bool) :
    RowBlock k x ↔ ∃ p ∈ pats n k, Holds p x := by
  constructor
  · rintro ⟨t, ht, Z, J, hd, hZ, hJ, hz, hj⟩
    rcases Nat.lt_or_ge t k with htk | htk
    · refine ⟨(J, Z), mem_filter.mpr ⟨mem_univ _, hd.symm, Or.inr ⟨by dsimp only; omega,
        by dsimp only; omega⟩⟩, fun j => mem_sol.mpr ⟨fun i hi => hz i hi j, fun i hi i' hi' =>
          congrFun (hj i hi i' hi') j⟩⟩
    · refine ⟨(∅, Z), mem_filter.mpr ⟨mem_univ _, disjoint_empty_left _, Or.inl ⟨rfl, by
        dsimp only; omega⟩⟩, fun j => mem_sol.mpr ⟨fun i hi => hz i hi j, by simp⟩⟩
  · rintro ⟨⟨J, Z⟩, hp, h⟩
    obtain ⟨hd, hc⟩ := (mem_filter.mp hp).2
    dsimp only at hd hc
    have hz : ∀ i ∈ Z, ∀ j, x i j = false := fun i hi j => (mem_sol.mp (h j)).1 i hi
    have hj : ∀ i ∈ J, ∀ i' ∈ J, x i = x i' := fun i hi i' hi' =>
      funext fun j => (mem_sol.mp (h j)).2 i hi i' hi'
    rcases hc with ⟨rfl, hZ⟩ | ⟨h2, hc⟩
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ Z := by
        by_contra! hex
        rw [eq_univ_of_forall hex, card_univ, Fintype.card_fin] at hZ
        omega
      exact ⟨k, le_rfl, Z, {i}, by simp [hi], hZ, by simp, hz, by simp⟩
    · exact ⟨Z.card, by omega, Z, J, hd.symm, rfl, by omega, hz, hj⟩

def patterns (k n : ℕ) : ℕ := n.choose k + n.choose (k+1) * (2^(k+1) - k - 2)

/-- The union bound and the pairs of patterns. -/
theorem block_error (hk : 2 ≤ k) (hn : k < n) :
    |pr n (Block k) - 2 * (patterns k n : ℝ) * (1/2)^(k*n)| ≤
      (2 * (patterns k n : ℝ))^2 * 2^(k*k) * (1/2)^((k+1)*n) := by
  let I : Finset (Pat n ⊕ Pat n) := (pats n k).disjSum (pats n k)
  let A : Pat n ⊕ Pat n → (Fin n → Fin n → Bool) → Prop :=
    Sum.elim Holds fun p x => Holds p (swap x)
  have hmem (p : Pat n) (hp : p ∈ pats n k) : Valid k p := (mem_filter.mp hp).2
  let M := 2^(n*n - (k+1)*n + k*k)
  have hkn : (k+1)*n ≤ n*n := Nat.mul_le_mul_right n hn
  have e₁ : (n-k)*n = n + (n*n - (k+1)*n) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h₁ : k + d + 1 - k = d + 1 := by omega
    rw [h₁, ← Nat.sub_mul, show k + d + 1 - (k+1) = d by omega]
    ring
  have e₂ : (n-k)*(n-k) + n ≤ n*n - (k+1)*n + k*k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h₁ : k + d + 1 - k = d + 1 := by omega
    rw [h₁, ← Nat.sub_mul, show k + d + 1 - (k+1) = d by omega]
    nlinarith
  have two (p q : Pat n) (hp : p ∈ pats n k) (hq : q ∈ pats n k) (h : p ≠ q) :
      (univ.filter fun x => Holds p x ∧ Holds q x).card ≤ M := by
    have h₁ := card_two_rows (hmem p hp) (hmem q hq) h
    rw [e₁, pow_add] at h₁
    refine (Nat.le_of_mul_le_mul_left h₁ (by positivity)).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have mix (p q : Pat n) (hp : p ∈ pats n k) (hq : q ∈ pats n k) :
      (univ.filter fun x => Holds p x ∧ Holds q (swap x)).card ≤ M := by
    refine (card_row_column (hmem p hp) (hmem q hq)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) e₂
  have hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (univ.filter fun x => A i x ∧ A j x).card ≤ M := by
    rintro (p | p) hp (q | q) hq hne
    · exact two p q (inl_mem_disjSum.mp hp) (inl_mem_disjSum.mp hq) fun h => hne (by rw [h])
    · exact mix p q (inl_mem_disjSum.mp hp) (inr_mem_disjSum.mp hq)
    · refine le_trans (card_le_card fun x hx => ?_)
        (mix q p (inl_mem_disjSum.mp hq) (inr_mem_disjSum.mp hp))
      have := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, this.2, this.1⟩
    · have := card_swap fun x => Holds p x ∧ Holds q x
      refine le_trans (card_le_card fun x hx => ?_) ((le_of_eq this).trans ?_)
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      exact two p q (inr_mem_disjSum.mp hp) (inr_mem_disjSum.mp hq) fun h => hne (by rw [h])
  obtain ⟨h₁, h₂⟩ := union_bounds I A hM
  have hU : (univ.filter fun x => ∃ i ∈ I, A i x) = univ.filter (Block k) := by
    ext x
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ?_
    unfold Block
    rw [rowBlock_iff hn, rowBlock_iff hn]
    constructor
    · rintro ⟨p | p, hp, h⟩
      · exact Or.inl ⟨p, inl_mem_disjSum.mp hp, h⟩
      · exact Or.inr ⟨p, inr_mem_disjSum.mp hp, h⟩
    · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact ⟨Sum.inl p, inl_mem_disjSum.mpr hp, h⟩
      · exact ⟨Sum.inr p, inr_mem_disjSum.mpr hp, h⟩
  have hI : I.card = 2 * patterns k n := by
    rw [card_disjSum, card_pats, two_mul]; rfl
  have hsum : ∑ i ∈ I, (univ.filter (A i)).card = 2 * patterns k n * 2^((n-k)*n) := by
    rw [← hI, ← smul_eq_mul]
    refine sum_const_nat ?_
    rintro (p | p) hp
    · exact card_holds (hmem p (inl_mem_disjSum.mp hp))
    · exact (card_swap (Holds p)).trans (card_holds (hmem p (inr_mem_disjSum.mp hp)))
  rw [hU, hsum] at h₁
  rw [hU, hsum, hI] at h₂
  have h₁' : ((univ.filter (Block k : (Fin n → Fin n → Bool) → Prop)).card : ℝ) ≤
      2 * patterns k n * 2^((n-k)*n) := by exact_mod_cast h₁
  have h₂' : 2 * (patterns k n : ℝ) * 2^((n-k)*n) ≤
      ((univ.filter (Block k : (Fin n → Fin n → Bool) → Prop)).card : ℝ) +
        (2 * patterns k n)^2 * (M : ℝ) := by exact_mod_cast h₂
  have hp₀ : (0:ℝ) < 2^(n*n) := by positivity
  have r₁ : (2:ℝ)^((n-k)*n) = 2^(n*n) * (1/2)^(k*n) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
    congr 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [show k + d + 1 - k = d + 1 by omega]; ring
  have r₂ : (M:ℝ) = 2^(n*n) * (2^(k*k) * (1/2)^((k+1)*n)) := by
    simp only [M]
    push_cast
    rw [pow_add, one_div, inv_pow, ← div_eq_mul_inv, mul_div_assoc', eq_div_iff (by positivity)]
    have : (2:ℝ)^(n*n) = 2^(n*n - (k+1)*n) * 2^((k+1)*n) := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [this]; ring
  rw [r₁] at h₁' h₂'
  rw [r₂] at h₂'
  unfold pr
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hp₀]
    linarith
  · have : ((univ.filter (Block k : (Fin n → Fin n → Bool) → Prop)).card : ℝ) / 2^(n*n) ≤
        2 * patterns k n * (1/2)^(k*n) := by
      rw [div_le_iff₀ hp₀]; linarith
    have h₃ : 0 ≤ (2 * (patterns k n : ℝ))^2 * 2^(k*k) * (1/2)^((k+1)*n) := by positivity
    linarith

theorem patterns_pos (hn : k ≤ n) : 0 < patterns k n :=
  Nat.add_pos_left (Nat.choose_pos hn) _

theorem patterns_le (k n : ℕ) : (patterns k n : ℝ) ≤ 2^(k+2) * ((n:ℝ)+1)^(k+1) := by
  have h₁ : (n.choose k : ℝ) ≤ ((n:ℝ)+1)^(k+1) := by
    calc (n.choose k : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
      _ ≤ ((n:ℝ)+1)^k := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
  have h₂ : (n.choose (k+1) : ℝ) ≤ ((n:ℝ)+1)^(k+1) := by
    calc (n.choose (k+1) : ℝ) ≤ (n:ℝ)^(k+1) := by exact_mod_cast Nat.choose_le_pow n (k+1)
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
  have h₃ : ((2^(k+1) - k - 2 : ℕ) : ℝ) ≤ 2^(k+1) := by
    have : 2^(k+1) - k - 2 ≤ 2^(k+1) := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    exact_mod_cast this
  have h₄ : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  unfold patterns
  push_cast
  calc _ ≤ ((n:ℝ)+1)^(k+1) + ((n:ℝ)+1)^(k+1) * 2^(k+1) := by gcongr
    _ ≤ 2^(k+1) * ((n:ℝ)+1)^(k+1) + ((n:ℝ)+1)^(k+1) * 2^(k+1) := by
        have : (0:ℝ) ≤ ((n:ℝ)+1)^(k+1) := by positivity
        nlinarith
    _ = _ := by ring

theorem block_equiv (hk : 2 ≤ k) : (fun n => pr n (Block k)) ~[atTop]
    fun n => 2 * (patterns k n : ℝ) * (1/2)^(k*n) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [FiniteMath.SecondTerm.eventually_poly_le (2^(k+3) * 2^(k*k) / c) (k+1)
    (show (0:ℝ) < Real.log 2 from Real.log_pos (by norm_num)), eventually_gt_atTop k] with n h hn
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ 2 * (patterns k n : ℝ) * (1/2)^(k*n))]
  refine (block_error hk hn).trans ?_
  have h2 : Real.exp (Real.log 2 * n) = 2^n := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ hc] at h
  have h₁ : 2 * (patterns k n : ℝ) * 2^(k*k) * (1/2)^n ≤ c := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (h.trans_eq (mul_comm _ _))
    have := patterns_le k n
    calc 2 * (patterns k n : ℝ) * 2^(k*k) ≤ 2 * (2^(k+2) * ((n:ℝ)+1)^(k+1)) * 2^(k*k) := by gcongr
      _ = _ := by rw [show k+3 = (k+2)+1 by ring, pow_succ (2:ℝ) (k+2)]; ring
  have h₂ : (1/2:ℝ)^((k+1)*n) = (1/2)^(k*n) * (1/2)^n := by rw [← pow_add]; congr 1; ring
  rw [h₂]
  have h₃ : 0 ≤ 2 * (patterns k n : ℝ) * (1/2)^(k*n) := by positivity
  calc _ = (2 * (patterns k n : ℝ) * 2^(k*k) * (1/2)^n) * (2 * (patterns k n : ℝ) * (1/2)^(k*n)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ h₃

/-! ## The corank -/

theorem stirling_pos : ∀ {n j : ℕ}, 0 < j → j ≤ n → 0 < Nat.stirlingSecond n j := by
  intro n
  induction n with
  | zero => intro j h h'; omega
  | succ n ih =>
    intro j h h'
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.stirlingSecond_succ_succ]
    rcases Nat.eq_or_lt_of_le h' with e | e
    · have : j = n := by omega
      rw [this, Nat.stirlingSecond_self]; omega
    · have := ih (j := j+1) (by omega) (by omega)
      have : 0 < (j+1) * Nat.stirlingSecond n (j+1) := by positivity
      omega


def Corank (k : ℕ) (x : Fin n → Fin n → Bool) : Prop :=
  (Matrix.of fun i j => if x i j then (1:ℝ) else 0 : Matrix (Fin n) (Fin n) ℝ).rank + k ≤ n

theorem corank_equiv (hk : 2 ≤ k) : (fun n => pr n (Corank k)) ~[atTop]
    fun n => 2 * (Nat.stirlingSecond (n+1) (n+1-k) : ℝ) * (1/2)^(k*n) := by
  obtain ⟨γ, hγ, hγ', h⟩ :=
    FiniteMath.Boundary.Verification.Fixed.uniform_coefficients k (by omega)
  apply IsLittleO.of_bound
  intro c hc
  have hlim : Tendsto (fun n : ℕ => (γ / (1/2)^k)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rwa [div_lt_one (by positivity)])
  filter_upwards [h, eventually_ge_atTop k, hlim.eventually (ge_mem_nhds hc)] with n hn hkn hcn
  have h₁ := (hn n hkn le_rfl false).2
  have h₂ : FiniteMath.Boundary.Verification.Fixed.rankMass true false n n k = pr n (Corank k) := by
    unfold FiniteMath.Boundary.Verification.Fixed.rankMass pr
    congr 3
    ext x
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ?_
    simp [Corank, FiniteMath.Boundary.Verification.Fixed.matrix]
  rw [h₂, FiniteMath.Boundary.Verification.Fixed.sides, ite_eq_left rfl] at h₁
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ 2 * (Nat.stirlingSecond (n+1) (n+1-k) : ℝ) * (1/2)^(k*n))]
  refine h₁.trans ?_
  have hS : (1:ℝ) ≤ Nat.stirlingSecond (n+1) (n+1-k) := by
    have : 0 < Nat.stirlingSecond (n+1) (n+1-k) := stirling_pos (by omega) (by omega)
    exact_mod_cast this
  rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)] at hcn
  calc γ^n ≤ c * (1/2)^(k*n) := hcn
    _ ≤ c * (2 * (Nat.stirlingSecond (n+1) (n+1-k) : ℝ) * (1/2)^(k*n)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact le_mul_of_one_le_left (by positivity) (by linarith)

/-! ## Powers of n -/

theorem stirling_equiv (k : ℕ) : (fun n : ℕ => (Nat.stirlingSecond n (n-k) : ℝ)) ~[atTop]
    fun n => (n:ℝ)^(2*k) / (2^k * k !) := by
  let P := (FiniteMath.Verification.ExpansionLinkMatching.total k).map (algebraMap ℚ ℝ)
  have hdeg : P.natDegree = 2*k := by
    rw [Polynomial.natDegree_map, FiniteMath.Verification.ExpansionLinkMatching.total_degree]
  have hlead : P.leadingCoeff = 1 / k ! := by
    rw [Polynomial.leadingCoeff_map, Polynomial.leadingCoeff,
      FiniteMath.Verification.ExpansionLinkMatching.total_degree,
      FiniteMath.Verification.ExpansionLinkMatching.total_top]
    simp
  have hP := (P.isEquivalent_atTop_lead).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [hdeg, hlead] at hP
  have heval : ∀ n : ℕ, k ≤ n → P.eval (n:ℝ) = 2^k * Nat.stirlingSecond n (n-k) := by
    intro n hn
    have h := congrArg (algebraMap ℚ ℝ)
      (FiniteMath.Verification.ExpansionLinkMatching.total_eval k n hn)
    have e : P.eval (n:ℝ) = algebraMap ℚ ℝ
        ((FiniteMath.Verification.ExpansionLinkMatching.total k).eval (n:ℚ)) := by
      have := Polynomial.eval_map_algebraMap
        (P := FiniteMath.Verification.ExpansionLinkMatching.total k) (B := ℝ) (n:ℝ)
      rw [this, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      simp
    rw [e, h]
    push_cast
    simp
  have h₁ : (fun n : ℕ => 2^k * (Nat.stirlingSecond n (n-k) : ℝ)) ~[atTop]
      ((fun x : ℝ => 1 / (k ! : ℝ) * x ^ (2*k)) ∘ Nat.cast) := hP.congr_left (by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact heval n hn)
  have h₂ := (IsEquivalent.refl (u := fun _ : ℕ => ((2:ℝ)^k)⁻¹) (l := atTop)).mul h₁
  refine (h₂.congr_left ?_).congr_right ?_
  · filter_upwards with n
    simp only [Pi.mul_apply]
    field_simp
  · filter_upwards with n
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp

theorem stirling_shift (k : ℕ) : (fun n : ℕ => (Nat.stirlingSecond (n+1) (n+1-k) : ℝ)) ~[atTop]
    fun n => (n:ℝ)^(2*k) / (2^k * k !) := by
  have h := (stirling_equiv k).comp_tendsto (tendsto_add_atTop_nat 1)
  have h₁ : (fun n : ℕ => ((n:ℝ)+1)) ~[atTop] fun n => (n:ℝ) := by
    apply IsEquivalent.add_isLittleO IsEquivalent.refl
    exact isLittleO_const_left.mpr (Or.inr (by
      simpa [Function.comp_def] using tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₂ := (h₁.pow (2*k)).div (IsEquivalent.refl (u := fun _ : ℕ => (2^k * k ! : ℝ)) (l := atTop))
  refine h.trans ?_
  refine h₂.congr_left ?_
  filter_upwards with n
  simp

theorem patterns_equiv (hk : 1 ≤ k) : (fun n : ℕ => (patterns k n : ℝ)) ~[atTop]
    fun n => (2^(k+1) - k - 2) * (n:ℝ)^(k+1) / (k+1)! := by
  have hc : ((2^(k+1) - k - 2 : ℕ) : ℝ) = 2^(k+1) - k - 2 := by
    have : k + 2 ≤ 2^(k+1) := Nat.lt_two_pow_self (n := k+1)
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  have hc₀ : (0:ℝ) < 2^(k+1) - k - 2 := by
    have : k + 2 < 2^(k+1) := by
      clear hc
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · norm_num
        · have := ih (by omega)
          rw [pow_succ]; omega
    have : ((k:ℝ) + 2) < 2^(k+1) := by exact_mod_cast this
    linarith
  have h₁ := (isEquivalent_choose (k+1)).mul
    (IsEquivalent.refl (u := fun _ : ℕ => ((2:ℝ)^(k+1) - k - 2)) (l := atTop))
  have h₂ : (fun n : ℕ => (n.choose k : ℝ)) =o[atTop]
      fun n : ℕ => (n:ℝ)^(k+1) / ((k+1)! : ℝ) * (2^(k+1) - k - 2) := by
    refine ((isTheta_choose k).trans_isLittleO ?_)
    have h₃ : (fun n : ℕ => (n:ℝ)^k) =o[atTop] fun n : ℕ => (n:ℝ)^(k+1) :=
      (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (Nat.lt_succ_self k)).comp_tendsto
        tendsto_natCast_atTop_atTop
    have h₄ : (fun n : ℕ => (n:ℝ)^(k+1) / ((k+1)! : ℝ) * (2^(k+1) - k - 2)) =
        fun n : ℕ => ((2^(k+1) - k - 2) / ((k+1)! : ℝ)) * (n:ℝ)^(k+1) := by funext n; ring
    rw [h₄]
    exact h₃.const_mul_right (div_ne_zero hc₀.ne' (by positivity))
  have h₅ := h₁.add_isLittleO h₂
  refine (h₅.congr_left ?_).congr_right ?_
  · filter_upwards with n
    simp only [Pi.add_apply, Pi.mul_apply, patterns]
    push_cast
    rw [hc]; ring
  · filter_upwards with n
    simp only [Pi.mul_apply]
    ring

/-! ## The share -/

def share (k n : ℕ) : ℝ := pr n (Block k) / pr n (Corank k)

theorem share_equiv (hk : 2 ≤ k) : share k ~[atTop]
    fun n => (patterns k n : ℝ) / Nat.stirlingSecond (n+1) (n+1-k) := by
  refine ((block_equiv hk).div (corank_equiv hk)).congr_right ?_
  filter_upwards with n
  simp only [Pi.div_apply]
  rw [mul_div_mul_right _ _ (by positivity), mul_div_mul_left _ _ two_ne_zero]

theorem count_equiv (hk : 2 ≤ k) :
    (fun n : ℕ => (patterns k n : ℝ) / Nat.stirlingSecond (n+1) (n+1-k)) ~[atTop]
      fun n => 2^k * (2^(k+1) - k - 2) / (k+1) * (n:ℝ)^(1 - (k:ℤ)) := by
  refine ((patterns_equiv (by omega : 1 ≤ k)).div (stirling_shift k)).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk! : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [zpow_sub₀ hn₀, zpow_one, zpow_natCast, Nat.factorial_succ]
  push_cast
  have hk1 : (k:ℝ) + 1 ≠ 0 := by positivity
  rw [show 2*k = k + k by ring, pow_add, pow_succ (n:ℝ) k]
  field_simp
  ring

theorem count_two (n : ℕ) (hn : 1 ≤ n) :
    Nat.stirlingSecond (n+1) (n-1) = patterns 2 n + 3 * n.choose 4 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ : ∀ n, Nat.stirlingSecond (n+1) n = (n+1).choose 2 := fun n =>
    Nat.stirlingSecond_succ_self_left n
  have h : ∀ n, Nat.stirlingSecond (n+2) n = patterns 2 (n+1) + 3 * (n+1).choose 4 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 2 = (n+2) + 1 by ring, Nat.stirlingSecond_succ_succ, ih, h₁]
      unfold patterns
      have e₂ := Nat.choose_succ_succ (n+1) 1
      have e₃ := Nat.choose_succ_succ (n+1) 2
      have e₄ := Nat.choose_succ_succ (n+1) 3
      have m₂ : (n+1).choose 2 * 2 = (n+1) * n := by
        have := Nat.choose_succ_right_eq (n+1) 1
        simpa using this
      have m₃ : (n+1).choose 3 * 3 + (n+1).choose 2 * 2 = (n+1).choose 2 * (n+1) := by
        have := Nat.choose_succ_right_eq (n+1) 2
        rcases Nat.eq_zero_or_pos n with rfl | h0
        · decide
        · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
          have hd : d + 1 + 1 - 2 = d := by omega
          rw [hd] at this
          rw [show (2+1 : ℕ) = 3 by rfl] at this
          rw [this]; ring
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right] at e₂ e₃ e₄
      have p2 : 2^(2+1) - 2 - 2 = 4 := by norm_num
      rw [p2, show n + 1 + 1 = n + 2 by ring] at *
      rw [e₂, e₃, e₄]
      nlinarith
  exact h n

end FiniteMath.SingleBlock
end
