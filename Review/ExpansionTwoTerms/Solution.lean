module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ExpansionSecondProof.TwoTerms

@[expose] public section

/-!
# Two terms of the singularity probability

Theorems "two terms" and "varying law" of The second term in the singularity probability of a
random sign matrix. In the first the entries are independent fair signs. In the second they are
independent with values 0, +1 and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionTwoTerms

open Filter Finset Matrix Topology Asymptotics
open scoped Classical

/-- The base θ found in the proof. -/
def theta : ℝ := 3/8 * Real.exp (-(5/10^12))

/-- The base θ is below 3/8. -/
theorem theta_lt : 0 < theta ∧ theta < 3/8 := by
  exact ⟨lt_trans (by norm_num) FiniteMath.SecondTerm.theta_gt, FiniteMath.SecondTerm.theta_lt⟩

/-- The rank over the real numbers. -/
def realRank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ := (A.map ((↑) : ℤ → ℝ)).rank

/-- The event D_k: the rows at k distinct indices, or the columns at k distinct indices, sum to
zero after sign changes. -/
def Signed {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ((∀ j, ∑ i ∈ S, ε i * A i j = 0) ∨ ∀ i, ∑ j ∈ S, ε j * A i j = 0)

/-! ## Fair signs -/

/-- The sign matrix of an array of coin tosses. -/
def signs {n : ℕ} (x : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if x i j then 1 else -1

/-- The probability of an event for independent fair signs. -/
def fair (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ → Prop) : ℝ :=
  ((univ.filter fun x : Fin n → Fin n → Bool => E (signs x)).card : ℝ) / 2^(n*n)

/-- The contribution of the pairs. -/
def pairTerm (n : ℕ) : ℝ := 4 * n.choose 2 * (1/2)^n

/-- The contribution of the fours. -/
def fourTerm (n : ℕ) : ℝ := 16 * n.choose 4 * (3/8)^n

/-! Auxiliary statements for the proof -/

theorem isBigO_of_window {f : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, |f n| ≤ 3 * FiniteMath.SecondTerm.theta^n) :
    f =O[atTop] fun n => theta^n := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [hf] with n hn
  have h0 : 0 ≤ theta^n := pow_nonneg theta_lt.1.le n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact hn

theorem signed_two {n : ℕ} (M : Fin n → Fin n → Fin 3) :
    FiniteMath.SecondTerm.Hits (FiniteMath.SecondTerm.Q n 2) M ↔
      Signed 2 (FiniteMath.SecondTerm.rowMat M) :=
  FiniteMath.SecondTerm.hits_iff (by norm_num) M

theorem signed_or {n : ℕ} (M : Fin n → Fin n → Fin 3) :
    FiniteMath.SecondTerm.Hits (FiniteMath.SecondTerm.Q n 2 ∪ FiniteMath.SecondTerm.Q n 4) M ↔
      Signed 2 (FiniteMath.SecondTerm.rowMat M) ∨ Signed 4 (FiniteMath.SecondTerm.rowMat M) := by
  rw [FiniteMath.SecondTerm.hits_union, FiniteMath.SecondTerm.hits_iff (by norm_num),
    FiniteMath.SecondTerm.hits_iff (by norm_num)]
  rfl

/-- The probability of an event for the entries of the library. -/
def pr (n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin n) (Fin n) ℤ → Prop) : ℝ :=
  FiniteMath.Verification.ExpansionSwitch.mass
    (FiniteMath.Verification.ExpansionSwitch.weight fun _ : Fin n =>
      FiniteMath.Verification.ExpansionSwitch.weight fun _ : Fin n =>
        FiniteMath.SecondTerm.entry3 ρ δ) fun M => E (FiniteMath.SecondTerm.rowMat M)

theorem window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
    |δ| ≤ w → (n:ℝ) * δ^2 ≤ T →
    |pr n ρ δ (fun A => realRank A < n) -
      (FiniteMath.SecondTerm.pairs ρ δ n + FiniteMath.SecondTerm.fours ρ δ n)| ≤
        3 * FiniteMath.SecondTerm.theta^n ∧
    |pr n ρ δ (fun A => realRank A + 1 = n) -
      (FiniteMath.SecondTerm.pairs ρ δ n + FiniteMath.SecondTerm.fours ρ δ n)| ≤
        3 * FiniteMath.SecondTerm.theta^n ∧
    |pr n ρ δ (fun A => realRank A < n ∧ ¬ Signed 2 A) - FiniteMath.SecondTerm.fours ρ δ n| ≤
        3 * FiniteMath.SecondTerm.theta^n ∧
    |pr n ρ δ (fun A => realRank A < n ∧ ¬ (Signed 2 A ∨ Signed 4 A))| ≤
        3 * FiniteMath.SecondTerm.theta^n := by
  obtain ⟨w, hw, h⟩ := FiniteMath.SecondTerm.two_terms_window T
  refine ⟨w, hw, ?_⟩
  filter_upwards [h] with n h ρ δ h₁ h₂ h₃ h₄
  obtain ⟨g₁, g₂, g₃, g₄⟩ := h ρ δ h₁ h₂ h₃ h₄
  refine ⟨g₁, g₂, ?_, ?_⟩
  · simp only [signed_two] at g₃
    exact g₃
  · simp only [signed_or] at g₄
    exact g₄

theorem fair_eq (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ → Prop) : fair n E = pr n 0 0 E := by
  have h₁ : pr n 0 0 E = _ := FiniteMath.SecondTerm.mass_uncurry (FiniteMath.SecondTerm.entry3 0 0)
    fun M => E (FiniteMath.SecondTerm.rowMat M)
  rw [h₁, FiniteMath.SecondTerm.fair_mass, Fintype.card_prod, Fintype.card_fin]
  unfold fair
  rw [div_eq_mul_inv, one_div, inv_pow]
  congr 2
  refine card_bij (fun x _ p => x p.1 p.2) ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hx := (mem_filter.mp hx).2
    have : FiniteMath.SecondTerm.rowMat (fun i j => FiniteMath.SecondTerm.sg (x i j)) = signs x := by
      ext i j
      exact FiniteMath.SecondTerm.letter3_sg _
    dsimp only
    rw [this]; exact hx
  · intro x _ y _ h
    funext i j
    exact congrFun h (i, j)
  · intro y hy
    refine ⟨fun i j => y (i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hy := (mem_filter.mp hy).2
    have : FiniteMath.SecondTerm.rowMat (fun i j => FiniteMath.SecondTerm.sg (y (i, j))) =
        signs fun i j => y (i, j) := by
      ext i j
      exact FiniteMath.SecondTerm.letter3_sg _
    dsimp only at hy
    rw [this] at hy; exact hy

/-- Theorem "two terms": singularity, rank n − 1, and singularity outside D₂ and outside
D₂ ∪ D₄. -/
theorem two_terms :
    ((fun n : ℕ => fair n (fun A => realRank A < n) - (pairTerm n + fourTerm n))
      =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => fair n (fun A => realRank A + 1 = n) - (pairTerm n + fourTerm n))
      =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => fair n (fun A => realRank A < n ∧ ¬ Signed 2 A) - fourTerm n)
      =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => fair n (fun A => realRank A < n ∧ ¬ (Signed 2 A ∨ Signed 4 A)))
      =O[atTop] fun n => theta^n) := by
  obtain ⟨w, hw, h⟩ := window 0
  have key : ∀ᶠ n : ℕ in atTop, _ := h.mono fun n hn =>
    hn 0 0 le_rfl hw.le (by rw [abs_zero]; exact hw.le) (by simp)
  have ht (n : ℕ) : pairTerm n + fourTerm n =
      FiniteMath.SecondTerm.pairs 0 0 n + FiniteMath.SecondTerm.fours 0 0 n := by
    rw [FiniteMath.SecondTerm.pairs_fair, FiniteMath.SecondTerm.fours_fair]; rfl
  have ht' (n : ℕ) : fourTerm n = FiniteMath.SecondTerm.fours 0 0 n := by
    rw [FiniteMath.SecondTerm.fours_fair]; rfl
  refine ⟨isBigO_of_window (key.mono fun n hn => ?_), isBigO_of_window (key.mono fun n hn => ?_),
    isBigO_of_window (key.mono fun n hn => ?_), isBigO_of_window (key.mono fun n hn => ?_)⟩
  · rw [ht, fair_eq]; exact hn.1
  · rw [ht, fair_eq]; exact hn.2.1
  · rw [ht', fair_eq]; exact hn.2.2.1
  · rw [fair_eq]; exact hn.2.2.2

/-! ## Varying laws -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The matrix with the listed rows. -/
def matrix {n : ℕ} (X : Fin n → Fin n → Fin 3) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => letter (X i j)

/-- The probability of an event for independent entries. -/
def probability (n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin n) (Fin n) ℤ → Prop) : ℝ :=
  ∑ X : Fin n → Fin n → Fin 3, if E (matrix X) then ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The probability that a signed sum of k independent copies, j of them with a minus sign,
vanishes. This is p_j for k = 2 and w_j for k = 4. -/
def vanish (ρ δ : ℝ) (k j : ℕ) : ℝ :=
  ∑ x : Fin k → Fin 3, if ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0 then
    ∏ i, entry ρ δ (x i) else 0

/-- The contribution of the pairs. -/
def pairLaw (ρ δ : ℝ) (n : ℕ) : ℝ :=
  2 * n.choose 2 * (vanish ρ δ 2 0 ^ n + vanish ρ δ 2 1 ^ n)

/-- The contribution of the fours. -/
def fourLaw (ρ δ : ℝ) (n : ℕ) : ℝ :=
  2 * n.choose 4 * (vanish ρ δ 4 0 ^ n + 4 * vanish ρ δ 4 1 ^ n + 3 * vanish ρ δ 4 2 ^ n)

theorem vanish_eq (ρ δ : ℝ) (k j : ℕ) : vanish ρ δ k j = FiniteMath.SecondTerm.vk ρ δ k j :=
  FiniteMath.SecondTerm.sum_ite_eq_mass
    (FiniteMath.Verification.ExpansionSwitch.weight fun _ : Fin k => FiniteMath.SecondTerm.entry3 ρ δ)
    fun x => ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0

theorem pairLaw_eq (ρ δ : ℝ) (n : ℕ) : pairLaw ρ δ n = FiniteMath.SecondTerm.pairs ρ δ n := by
  unfold pairLaw
  rw [vanish_eq, vanish_eq]; rfl

theorem fourLaw_eq (ρ δ : ℝ) (n : ℕ) : fourLaw ρ δ n = FiniteMath.SecondTerm.fours ρ δ n := by
  unfold fourLaw
  rw [vanish_eq, vanish_eq, vanish_eq]; rfl

/-- Theorem "varying law", with the assertions about exclusions. -/
theorem varying_law {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) :
    ((fun n : ℕ => probability n (ρ n) (δ n) (fun A => realRank A < n) -
        (pairLaw (ρ n) (δ n) n + fourLaw (ρ n) (δ n) n)) =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => probability n (ρ n) (δ n) (fun A => realRank A + 1 = n) -
        (pairLaw (ρ n) (δ n) n + fourLaw (ρ n) (δ n) n)) =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => probability n (ρ n) (δ n) (fun A => realRank A < n ∧ ¬ Signed 2 A) -
        fourLaw (ρ n) (δ n) n) =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => probability n (ρ n) (δ n)
        (fun A => realRank A < n ∧ ¬ (Signed 2 A ∨ Signed 4 A))) =O[atTop] fun n => theta^n) := by
  have _ := hρ₁
  have _ := hδ₁
  obtain ⟨w, hw, h⟩ := window T
  have key : ∀ᶠ n : ℕ in atTop, _ := (h.and (FiniteMath.SecondTerm.eventually_window hρ hδ hw)).mono
    fun n hn => hn.1 (ρ n) (δ n) (hρ₀ n) hn.2.1 hn.2.2 (hδ n)
  simp only [pairLaw_eq, fourLaw_eq]
  exact ⟨isBigO_of_window (key.mono fun n hn => hn.1),
    isBigO_of_window (key.mono fun n hn => hn.2.1),
    isBigO_of_window (key.mono fun n hn => hn.2.2.1),
    isBigO_of_window (key.mono fun n hn => hn.2.2.2)⟩

end FiniteMath.Verification.ExpansionTwoTerms
end
