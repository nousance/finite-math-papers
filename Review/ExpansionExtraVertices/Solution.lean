module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.ExpansionSecondProof.ExtraText

@[expose] public section

/-!
# Extra sign vectors in a random span

Theorem "extra vertices" and the proposition behind it in The second term in the singularity
probability of a random sign matrix. The sample has r rows of length n, uniformly in
1 ≤ r < n. The entries are independent fair signs in the theorem. In the proposition they have
values 0, +1 and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionExtraVertices

open Filter Finset Topology
open scoped Classical

variable {n r : ℕ}

/-- The base ν. -/
def nu : ℝ := 3/4 * Real.exp (-(1/10^12))

/-- The base ν is below 3/4. -/
theorem nu_lt : 0 < nu ∧ nu < 3/4 := by
  exact ⟨lt_trans (by norm_num) FiniteMath.SecondTerm.nu_gt, FiniteMath.SecondTerm.nu_lt⟩

/-! ## Extra vertices and signed triples -/

/-- A vector of signs. -/
def SignVector (v : Fin n → ℤ) : Prop := ∀ j, v j = 1 ∨ v j = -1

/-- An extra vertex: a sign vector in the real span of the rows that differs from every row and
its negative. -/
def Extra (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  SignVector v ∧ (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-- Three distinct row indices with signs. -/
def Triple (S : Finset (Fin r)) (ε : Fin r → ℤ) : Prop :=
  S.card = 3 ∧ ∀ i, ε i = 1 ∨ ε i = -1

/-- The signed sum of the three rows. The triple succeeds if it is a sign vector. -/
def tripleSum (A : Fin r → Fin n → ℤ) (S : Finset (Fin r)) (ε : Fin r → ℤ) (j : Fin n) : ℤ :=
  ∑ i ∈ S, ε i * A i j

/-- The same signed triple up to simultaneous reversal. -/
def Same (S : Finset (Fin r)) (ε : Fin r → ℤ) (S' : Finset (Fin r)) (ε' : Fin r → ℤ) : Prop :=
  S' = S ∧ ((∀ i ∈ S, ε' i = ε i) ∨ ∀ i ∈ S, ε' i = -ε i)

/-- All extra vertices are sums of successful triples, at most one triple succeeds, and both
signs of the sum of a successful triple are extra. -/
def Regular (A : Fin r → Fin n → ℤ) : Prop :=
  (∀ v, Extra A v → ∃ S ε, Triple S ε ∧ v = tripleSum A S ε) ∧
  (∀ S ε S' ε', Triple S ε → SignVector (tripleSum A S ε) → Triple S' ε' →
    SignVector (tripleSum A S' ε') → Same S ε S' ε') ∧
  ∀ S ε, Triple S ε → SignVector (tripleSum A S ε) →
    Extra A (tripleSum A S ε) ∧ Extra A (-tripleSum A S ε)

/-- The extra vertices are one opposite pair, given by a signed triple that is unique up to
simultaneous reversal. -/
def OnePair (A : Fin r → Fin n → ℤ) : Prop :=
  ∃ S ε, Triple S ε ∧ (∀ v, Extra A v ↔ v = tripleSum A S ε ∨ v = -tripleSum A S ε) ∧
    ∀ S' ε', Triple S' ε' → Extra A (tripleSum A S' ε') → Same S ε S' ε'

/-! ## The sample -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The probability of an event for r independent rows of length n. -/
def probability (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, if E (fun i j => letter (X i j)) then
    ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The probability t_j that a signed sum of three independent copies, j of them with a minus
sign, is 1 or −1. -/
def success (ρ δ : ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1 then
    ∏ i, entry ρ δ (x i) else 0

/-- The expected number T_r of successful triples. -/
def tripleMean (ρ δ : ℝ) (r n : ℕ) : ℝ :=
  r.choose 3 * (success ρ δ 0 ^ n + 3 * success ρ δ 1 ^ n)

/-! Auxiliary statements for the proof -/

theorem probability_eq (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) :
    probability r n ρ δ E = FiniteMath.Verification.ExpansionSwitch.mass
      (FiniteMath.Verification.ExpansionSwitch.weight fun _ : Fin r =>
        FiniteMath.Verification.ExpansionSwitch.weight fun _ : Fin n =>
          FiniteMath.SecondTerm.entry3 ρ δ) fun X => E (FiniteMath.SecondTerm.rows X) := rfl

theorem success_eq (ρ δ : ℝ) (j : ℕ) : success ρ δ j = FiniteMath.SecondTerm.tk ρ δ j :=
  FiniteMath.SecondTerm.sum_ite_eq_mass
    (FiniteMath.Verification.ExpansionSwitch.weight fun _ : Fin 3 => FiniteMath.SecondTerm.entry3 ρ δ)
    fun x => |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1

theorem mean_eq (ρ δ : ℝ) (r n : ℕ) :
    tripleMean ρ δ r n = FiniteMath.SecondTerm.tripleMean ρ δ r n := by
  unfold tripleMean
  rw [success_eq, success_eq]; rfl

theorem window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    (n:ℝ) * δ^2 ≤ T → ∀ r < n,
      |probability r n ρ δ (fun A => ∃ v, Extra A v) - tripleMean ρ δ r n| ≤ 6 * nu^n ∧
      probability r n ρ δ (fun A => ¬ Regular A) ≤ 6 * nu^n := by
  obtain ⟨w, hw, h⟩ := FiniteMath.SecondTerm.extra_window T
  refine ⟨min w (1/2), lt_min hw (by norm_num), ?_⟩
  filter_upwards [h] with n h ρ δ h₁ h₂ h₃ h₄ r hr
  obtain ⟨g₁, g₂⟩ := h ρ δ h₁ (h₂.trans (min_le_left _ _)) (h₃.trans (min_le_left _ _)) h₄ r hr
  have hl : FiniteMath.SecondTerm.Law (FiniteMath.SecondTerm.entry3 ρ δ) :=
    FiniteMath.SecondTerm.law3 h₁ (by linarith [h₂.trans (min_le_right _ _)])
      (h₃.trans (min_le_right _ _))
  rw [probability_eq, probability_eq, mean_eq]
  constructor
  · refine le_trans (le_of_eq ?_) g₁
    congr 2
    exact FiniteMath.SecondTerm.mass_congr fun X => FiniteMath.SecondTerm.exists_extraV_iff X
  · refine (FiniteMath.SecondTerm.mass_mono (FiniteMath.SecondTerm.Law.weight fun _ =>
      FiniteMath.SecondTerm.Law.weight fun _ => hl).nonneg fun X hX => ?_).trans g₂
    by_contra h
    exact hX (FiniteMath.SecondTerm.regular_of_not_exc h)

/-- The proposition on triples. The constant and the onset in n do not depend on r. -/
theorem triples {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r, 1 ≤ r → r < n →
      |probability r n (ρ n) (δ n) (fun A => ∃ v, Extra A v) - tripleMean (ρ n) (δ n) r n| ≤
        C * nu^n ∧
      probability r n (ρ n) (δ n) (fun A => ¬ Regular A) ≤ C * nu^n := by
  have _ := hρ₁
  have _ := hδ₁
  obtain ⟨w, hw, h⟩ := window T
  refine ⟨6, ?_⟩
  filter_upwards [h, FiniteMath.SecondTerm.eventually_window hρ hδ hw] with n h hn r _ hr
  exact h (ρ n) (δ n) (hρ₀ n) hn.1 hn.2 (hδ n) r hr

/-! ## Fair signs -/

/-- The probability of an event for r independent uniform sign vectors. -/
def fair (r n : ℕ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ((univ.filter fun x : Fin r → Fin n → Bool =>
    E fun i j => if x i j then 1 else -1).card : ℝ) / 2^(r*n)

theorem fair_eq (r n : ℕ) (E : (Fin r → Fin n → ℤ) → Prop) : fair r n E = probability r n 0 0 E := by
  rw [probability_eq]
  have h₁ := FiniteMath.SecondTerm.mass_uncurry (ι := Fin r) (κ := Fin n)
    (FiniteMath.SecondTerm.entry3 0 0) fun M => E (FiniteMath.SecondTerm.rows M)
  rw [h₁, FiniteMath.SecondTerm.fair_mass, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  unfold fair
  rw [div_eq_mul_inv, one_div, inv_pow]
  congr 2
  refine card_bij (fun x _ p => x p.1 p.2) ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hx := (mem_filter.mp hx).2
    have : FiniteMath.SecondTerm.rows (fun i j => FiniteMath.SecondTerm.sg (x i j)) =
        fun i j => if x i j then 1 else -1 := by
      funext i j
      exact FiniteMath.SecondTerm.letter3_sg _
    dsimp only
    rw [this]; exact hx
  · intro x _ y _ h
    funext i j
    exact congrFun h (i, j)
  · intro y hy
    refine ⟨fun i j => y (i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hy := (mem_filter.mp hy).2
    have : FiniteMath.SecondTerm.rows (fun i j => FiniteMath.SecondTerm.sg (y (i, j))) =
        fun i j => if y (i, j) then 1 else -1 := by
      funext i j
      exact FiniteMath.SecondTerm.letter3_sg _
    dsimp only at hy
    rw [this] at hy; exact hy

theorem fair_mono (r n : ℕ) {E F : (Fin r → Fin n → ℤ) → Prop} (h : ∀ A, E A → F A) :
    fair r n E ≤ fair r n F := by
  unfold fair
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp hx).2⟩

/-- Theorem "extra vertices". The constant and the onset in n do not depend on r. -/
theorem extra_vertices : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r, 1 ≤ r → r < n →
    |fair r n (fun A => ∃ v, Extra A v) - 4 * r.choose 3 * (3/4)^n| ≤ C * nu^n ∧
    fair r n (fun A => (∃ v, Extra A v) ∧ ¬ OnePair A) ≤ C * nu^n := by
  obtain ⟨w, hw, h⟩ := window 0
  refine ⟨6, ?_⟩
  filter_upwards [h] with n h r _ hr
  obtain ⟨g₁, g₂⟩ := h 0 0 le_rfl hw.le (by rw [abs_zero]; exact hw.le) (by simp) r hr
  constructor
  · rw [fair_eq, ← FiniteMath.SecondTerm.tripleMean_fair, ← mean_eq]; exact g₁
  · refine (fair_mono r n fun A hA hR => ?_).trans ((fair_eq r n fun A => ¬ Regular A).trans_le g₂)
    exact hA.2 (FiniteMath.SecondTerm.onePair_of_regular hR hA.1)

end FiniteMath.Verification.ExpansionExtraVertices
end
