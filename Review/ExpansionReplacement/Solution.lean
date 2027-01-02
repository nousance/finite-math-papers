module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.ExpansionSecondProof.Duality
public import Review.ExpansionSecondProof.Bridge

@[expose] public section

/-!
# The two ranges of orders and the replacement of a column

Statements of the sections "Splitting the prime factors", "Changing the columns one at a time"
and "Orders on a fixed set of primes" of The second term in the singularity probability of a
random sign matrix. Matrices have m rows and m + 1 columns.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionReplacement

open Finset Filter Matrix Topology
open scoped Classical

variable {m N : ℕ}

/-! ## Orders -/

/-- The rank over the real numbers. -/
def realRank (A : Matrix (Fin m) (Fin N) ℤ) : ℕ := (A.map ((↑) : ℤ → ℝ)).rank

/-- The least positive integer h for which every h e_i is an integer combination of the
columns of A. -/
def denominator (A : Matrix (Fin m) (Fin N) ℤ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∀ i : Fin m, ∃ u : Fin N → ℤ, A *ᵥ u = Pi.single i (h : ℤ)}

/-- A primitive row v modulo q (its coordinates generate the residues) with vA = 0 modulo q. -/
def Witness (q : ℕ) (v : Fin m → ℤ) (A : Matrix (Fin m) (Fin N) ℤ) : Prop :=
  (∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) ∧ ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j

/-- The orders q for large primes: single primes above exp(0.31m), and all integers between
exp(0.31m) and exp(0.62m) supported on primes above D. -/
def LargeOrder (D m q : ℕ) : Prop :=
  (q.Prime ∧ Real.exp (0.31 * m) < q) ∨
    (Real.exp (0.31 * m) ≤ q ∧ (q : ℝ) ≤ Real.exp (0.62 * m) ∧ ∀ p, p.Prime → p ∣ q → D < p)

open FiniteMath.SecondTerm (Arr Law matZ tr val FullRow PrimZ Large Can minorZ orig sparse newLaw
  newMass Near0 orCol)
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- The letter with a given value. -/
def code (a : ℤ) : Fin 5 :=
  if a = 1 then 1 else if a = -1 then 2 else if a = 2 then 3 else if a = -2 then 4 else 0

theorem val_code {a : ℤ} (h : |a| ≤ 2) : val (code a) = a := by
  have h := abs_le.mp h
  have : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem witness_primZ {q : ℕ} {v : Fin m → ℤ} {A : Matrix (Fin m) (Fin N) ℤ} (h : Witness q v A) :
    PrimZ q v := FiniteMath.SecondTerm.primZ_of_primitive h.1 dvd_rfl

theorem denominator_eq {A : Matrix (Fin m) (Fin N) ℤ} (hA : realRank A = m) :
    denominator A = AddMonoid.exponent (FiniteMath.Boundary.ColumnQuotient A) := by
  have hf := FiniteMath.SecondTerm.full_of_rank hA
  have hfin := hf.finite_columnQuotient
  have hpos : 0 < AddMonoid.exponent (FiniteMath.Boundary.ColumnQuotient A) :=
    Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
  have hs : {h : ℕ | 0 < h ∧ ∀ i : Fin m, ∃ u : Fin N → ℤ, A *ᵥ u = Pi.single i (h : ℤ)} =
      {h : ℕ | 0 < h ∧ AddMonoid.exponent (FiniteMath.Boundary.ColumnQuotient A) ∣ h} := by
    ext h
    exact and_congr_right fun _ => FiniteMath.Boundary.clears_iff_quotient_exponent_dvd A h
  unfold denominator
  rw [hs]
  refine le_antisymm (Nat.sInf_le ⟨hpos, dvd_rfl⟩) ?_
  refine le_csInf ⟨_, hpos, dvd_rfl⟩ fun h hh => Nat.le_of_dvd hh.1 hh.2

/-- The criterion for a divisor of the denominator at full row rank. -/
theorem primitive_criterion (A : Matrix (Fin m) (Fin N) ℤ) (hA : realRank A = m) {q : ℕ}
    (hq : 0 < q) : q ∣ denominator A ↔ ∃ v, Witness q v A := by
  rw [denominator_eq hA]
  exact ((FiniteMath.SecondTerm.full_of_rank hA).deficient_iff_dvd_exponent hq).symm

/-- Lemma "orders per matrix". Every finite set of eligible orders has at most exp(εm)
elements. -/
theorem orders_per_matrix {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    (∀ A : Matrix (Fin m) (Fin (m+1)) ℤ, (∀ i j, |A i j| ≤ 2) → realRank A = m →
      ∀ S : Finset ℕ, (∀ q ∈ S, LargeOrder D m q ∧ ∃ v, Witness q v A) →
        (S.card : ℝ) ≤ Real.exp (ε * m)) ∧
    ∀ A : Matrix (Fin m) (Fin m) ℤ, (∀ i j, |A i j| ≤ 2) → A.det ≠ 0 →
      ∀ S : Finset ℕ, (∀ q ∈ S, LargeOrder D m q ∧ ∃ v, Witness q v A) →
        (S.card : ℝ) ≤ Real.exp (ε * m) := by
  filter_upwards [FiniteMath.SecondTerm.eventually_large_orders hε,
    eventually_gt_atTop 0] with m h hm D
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  -- the lower bound on the primes plays no role in the count
  have hlarge {q : ℕ} (hq : LargeOrder D m q) : Large 0 m q := by
    have h1 : 1 < Real.exp (0.31 * m) := Real.one_lt_exp_iff.mpr (by positivity)
    rcases hq with ⟨hp, _⟩ | ⟨h₁, h₂, _⟩
    · exact ⟨hp.one_lt, fun p hp _ => hp.pos, Or.inl hp⟩
    · refine ⟨?_, fun p hp _ => hp.pos, Or.inr h₂⟩
      exact_mod_cast h1.trans_le h₁
  constructor
  · intro A hA hr S hS
    let B : Fin m → Fin (m+1) → Fin 5 := fun i j => code (A i j)
    have hB : matZ B = A := by ext i j; exact val_code (hA i j)
    have hfull : FullRow B := by
      unfold FullRow; rw [hB]; exact FiniteMath.SecondTerm.full_of_rank hr
    obtain ⟨i, hi⟩ := FiniteMath.SecondTerm.exists_minor hfull
    refine h 0 B i hi S fun q hq => ?_
    obtain ⟨h₁, v, hv⟩ := hS q hq
    refine ⟨hlarge h₁, FiniteMath.SecondTerm.dvd_minor (witness_primZ hv) fun j _ => ?_⟩
    refine (hv.2 j).trans (dvd_of_eq ?_)
    exact sum_congr rfl fun a _ => by rw [← hB]; rfl
  · intro A hA hdet S hS
    let B : Fin m → Fin (m+1) → Fin 5 := fun i j =>
      if h : (j:ℕ) < m then code (A i ⟨j, h⟩) else 0
    have hBc (i : Fin m) (j : Fin m) : val (B i ((Fin.last m).succAbove j)) = A i j := by
      simp only [B, Fin.succAbove_last, Fin.val_castSucc]
      rw [dite_eq_left j.2]
      exact val_code (hA i j)
    have hmin : minorZ B (Fin.last m) = A.det := by
      unfold minorZ
      congr 1
      ext i j
      exact hBc i j
    refine h 0 B (Fin.last m) (by rw [hmin]; exact hdet) S fun q hq => ?_
    obtain ⟨h₁, v, hv⟩ := hS q hq
    refine ⟨hlarge h₁, FiniteMath.SecondTerm.dvd_minor (witness_primZ hv) fun j hj => ?_⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
    refine (hv.2 a).trans (dvd_of_eq ?_)
    exact sum_congr rfl fun i _ => by rw [← hBc i a]; rfl

/-! ## Column laws -/

/-- The values of the five letters. An original letter uses 0, 1, −1 and a letter of a new law
0, 2, −2. -/
def value : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The masses of an original letter. -/
def original (ρ δ : ℝ) : Fin 5 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ), 0, 0]

/-- The letter law on 0, 2, −2 with mass p at zero. -/
def doubled (p : ℝ) : Fin 5 → ℝ := ![p, 0, 0, (1-p)/2, (1-p)/2]

/-- The law of m independent copies of a letter. -/
def product (l : Fin 5 → ℝ) (y : Fin m → Fin 5) : ℝ := ∏ i, l (y i)

/-- An admissible sequence of column laws: bounded pointwise by 1 + o(1) times a product of m
copies of one letter law on 0, 2, −2 with mass between 0.70 and 0.95 at zero. -/
def Admissible (ν : ∀ m : ℕ, (Fin m → Fin 5) → ℝ) : Prop :=
  (∀ m, (∀ y, 0 ≤ ν m y) ∧ ∑ y, ν m y = 1) ∧
  ∃ p c : ℕ → ℝ, (∀ m, 0.70 ≤ p m ∧ p m ≤ 0.95) ∧ Tendsto c atTop (𝓝 1) ∧
    ∀ m y, ν m y ≤ c m * product (doubled (p m)) y

/-- The probability of an event for one column. -/
def chance (w : (Fin m → Fin 5) → ℝ) (E : (Fin m → Fin 5) → Prop) : ℝ :=
  ∑ y, if E y then w y else 0

/-- The probability of an event for m + 1 independent columns with laws w j. -/
def probability (w : Fin (m+1) → (Fin m → Fin 5) → ℝ)
    (E : Matrix (Fin m) (Fin (m+1)) ℤ → Prop) : ℝ :=
  ∑ x : Fin (m+1) → Fin m → Fin 5, if E (of fun i j => value (x j i)) then ∏ j, w j (x j) else 0

/-- Every rational relation between the columns uses more than L of them. An integral multiple
of a rational relation is integral. -/
def NoShort (L : ℕ) (A : Matrix (Fin m) (Fin N) ℤ) : Prop :=
  ∀ u : Fin N → ℤ, u ≠ 0 → A *ᵥ u = 0 → L < (univ.filter fun j => u j ≠ 0).card

/-- Column j lies in the span of the others both over the rationals and modulo q. -/
def Removable (q : ℕ) (A : Matrix (Fin m) (Fin N) ℤ) (j : Fin N) : Prop :=
  (∃ u : Fin N → ℚ, u j = 0 ∧ ∀ i, ∑ k, u k * (A i k : ℚ) = A i j) ∧
  ∃ u : Fin N → ℤ, u j = 0 ∧ ∀ i, (q : ℤ) ∣ ∑ k, u k * A i k - A i j

/-- The matrix of an array of columns. -/
theorem matrix_eq (x : Arr m) : (of fun i j => value (x j i) : Matrix (Fin m) (Fin (m+1)) ℤ) =
    matZ (tr x) := rfl

theorem probability_le {w : Fin (m+1) → (Fin m → Fin 5) → ℝ} (hw : ∀ j y, 0 ≤ w j y)
    (E : Matrix (Fin m) (Fin (m+1)) ℤ → Prop) (F : Arr m → Prop)
    (h : ∀ x : Arr m, E (matZ (tr x)) → F x) : probability w E ≤ mass (weight w) F :=
  FiniteMath.SecondTerm.mass_mono (FiniteMath.SecondTerm.weight_nonneg hw) h

theorem fullRow_of {x : Arr m} (h : realRank (matZ (tr x)) = m) : FullRow (tr x) :=
  FiniteMath.SecondTerm.full_of_rank h

theorem noShort_of {L : ℕ} {x : Arr m} (h : NoShort L (matZ (tr x))) :
    FiniteMath.SecondTerm.NoShort L (tr x) := by
  intro u hu hr
  refine h u hu (funext fun i => ?_)
  rw [FiniteMath.SecondTerm.mulVec_matZ]
  exact hr i

theorem kills_of {q : ℕ} {v : Fin m → ℤ} {x : Arr m} (h : Witness q v (matZ (tr x))) :
    FiniteMath.SecondTerm.Kills q v (tr x) := h.2

theorem removable_of {q : ℕ} (hq : 0 < q) {x : Arr m} {j : Fin (m+1)} (h : Can q (tr x) j) :
    Removable q (matZ (tr x)) j := ⟨h.rational, h.span hq⟩

/-- For large m the orders of the list are those used in the proof. -/
theorem eventually_large (D : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ q, LargeOrder D m q →
    Large D m q ∧ Real.exp (0.31 * m) ≤ q := by
  filter_upwards [eventually_gt_atTop 0, FiniteMath.SecondTerm.eventually_poly_le D 0
    (show (0:ℝ) < 0.31 by norm_num)] with m hm hD q hq
  rw [pow_zero, mul_one] at hD
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : 1 < Real.exp (0.31 * m) := Real.one_lt_exp_iff.mpr (by positivity)
  rcases hq with ⟨hp, h₁⟩ | ⟨h₁, h₂, h₃⟩
  · refine ⟨⟨hp.one_lt, fun p hp' hd => ?_, Or.inl hp⟩, h₁.le⟩
    rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
    exact_mod_cast hD.trans_lt h₁
  · refine ⟨⟨?_, h₃, Or.inr h₂⟩, h₁⟩
    exact_mod_cast h1.trans_le h₁

/-- Lemma "removing a column". Each column of the mixed matrix is original (none) or has a law
of the list. The constants L and D precede the list. -/
theorem removing_a_column {ε : ℝ} (hε : 0 < ε) : ∃ L D₀ : ℕ, ∀ D ≥ D₀, ∀ (K : ℕ)
    (ν : Fin K → ∀ m : ℕ, (Fin m → Fin 5) → ℝ), (∀ k, Admissible (ν k)) →
    ∃ w > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      ∀ kind : Fin (m+1) → Option (Fin K),
        probability (m := m) (fun j => (kind j).elim (product (original ρ δ)) fun k => ν k m)
          (fun A => realRank A = m ∧ NoShort L A ∧ ∃ q, LargeOrder D m q ∧ (∃ v, Witness q v A) ∧
            ε * m < ((univ.filter fun j => ¬ Removable q A j).card : ℝ)) ≤ Real.exp (-(2*m)) := by
  obtain ⟨L, D₀, h⟩ := FiniteMath.SecondTerm.removal hε
  refine ⟨L, D₀, fun D hD K ν hν => ⟨1/10^11, by norm_num, ?_⟩⟩
  choose hlaw p c hp hc hdom using hν
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k, c k m ≤ Real.exp (1/4) :=
    eventually_all.mpr fun k => ((hc k).eventually (gt_mem_nhds
      (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1/4)))).mono fun m hm => hm.le
  filter_upwards [h D hD, hev, eventually_large D, eventually_ge_atTop 1]
    with m h hcm hq hm ρ δ hρ hρ' hδ kind
  have hN : Near0 ρ δ := ⟨hρ, hρ', hδ⟩
  let l (j : Fin (m+1)) : Fin 5 → ℝ := (kind j).elim (orig ρ δ) fun k => sparse (p k m)
  have hl (j) : Law (l j) := by
    simp only [l]
    cases kind j with
    | none => exact hN.law
    | some k =>
      have := hp k m
      exact FiniteMath.SecondTerm.law_sparse (by linarith) (by linarith)
  have hmild (j) : FiniteMath.SecondTerm.Mild (1/20) (l j) := by
    simp only [l]
    cases kind j with
    | none => exact hN.mild
    | some k =>
      have := hp k m
      exact FiniteMath.SecondTerm.mild_sparse (by norm_num at this ⊢; linarith)
        (by norm_num at this ⊢; linarith)
  set w : Fin (m+1) → (Fin m → Fin 5) → ℝ :=
    fun j => (kind j).elim (product (original ρ δ)) fun k => ν k m with hw
  have hw₀ (j y) : 0 ≤ w j y := by
    simp only [hw]
    cases kind j with
    | none => exact (hN.lawCol m).nonneg y
    | some k => exact (hlaw k m).1 y
  have h1 : (1:ℝ) ≤ Real.exp (1/4) := Real.one_le_exp (by norm_num)
  have hwd (j y) : w j y ≤ Real.exp (1/4) * weight (fun _ : Fin m => l j) y := by
    have hp₀ := (Law.weight (ι := Fin m) fun _ => hl j).nonneg y
    simp only [hw, l] at hp₀ ⊢
    cases hk : kind j with
    | none =>
      rw [hk] at hp₀
      exact le_mul_of_one_le_left hp₀ h1
    | some k =>
      rw [hk] at hp₀
      exact (hdom k m y).trans (mul_le_mul_of_nonneg_right (hcm k) hp₀)
  refine (probability_le hw₀ _ (fun x => FiniteMath.SecondTerm.Stuck D L ε (tr x))
    fun x hx => ?_).trans ?_
  · obtain ⟨hr, hs, q, hq', ⟨v, hv⟩, hcard⟩ := hx
    obtain ⟨hlg, _⟩ := hq q hq'
    refine ⟨fullRow_of hr, noShort_of hs, q, hlg, ⟨v, witness_primZ hv, kills_of hv⟩,
      hcard.trans_le ?_⟩
    have hq₀ : 0 < q := lt_trans one_pos hlg.one_lt
    refine Nat.cast_le.mpr (card_le_card fun j hj => ?_)
    exact mem_filter.mpr ⟨mem_univ _, fun hcan => (mem_filter.mp hj).2 (removable_of hq₀ hcan)⟩
  · have h₁ := FiniteMath.SecondTerm.weight_dominate (v := fun j => weight fun _ : Fin m => l j)
      hw₀ hwd
    refine (FiniteMath.SecondTerm.mass_dominate h₁ _).trans ?_
    rw [FiniteMath.SecondTerm.mass_transpose l]
    have h₂ : Real.exp (1/4) ^ Fintype.card (Fin (m+1)) = Real.exp ((m+1)/4) := by
      rw [Fintype.card_fin, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [h₂]
    refine (mul_le_mul_of_nonneg_left (h l hl hmild) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-- The constant C = log(4/3) + 10⁻¹¹. -/
def cost : ℝ := Real.log (4/3) + 1/10^11

/-- Lemma "choosing a new law", with d = 10⁻¹¹. -/
theorem choosing_a_law : ∃ (K : ℕ) (ν : Fin K → ∀ m : ℕ, (Fin m → Fin 5) → ℝ),
    (∀ k, Admissible (ν k)) ∧ ∃ w > 0, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ m : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability (m := m) (fun _ => product (original ρ δ)) (fun A => realRank A = m ∧
        ¬ ∀ q, LargeOrder D m q → ∀ v, Witness q v A → ∀ α : ℝ, 0 ≤ α → α ≤ cost →
          Real.exp (-(α*m)) ≤
            chance (product (original ρ δ)) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) →
          chance (product (original ρ δ)) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) ≤
            1.0001 * Real.exp (-(α*m)) →
          ∃ k, Real.exp (0.293 - α) *
              chance (product (original ρ δ)) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) ≤
            chance (ν k m) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) ∧
            ∀ y, ν k m y ≤ Real.exp (-(α*m)) * Real.exp (-(1/10^11 * m))) ≤
        Real.exp (-(2*m)) := by
  -- the laws of the proof, with a product law at the small sizes
  let good (m : ℕ) (k : Option (Fin 8)) : Prop := Law (newLaw m k) ∧
    ∀ y, newLaw m k y ≤ Real.exp (1/((m:ℝ)+1)) * weight (fun _ : Fin m => sparse (newMass k)) y
  let ν' (k : Option (Fin 8)) (m : ℕ) : (Fin m → Fin 5) → ℝ :=
    if good m k then newLaw m k else weight fun _ : Fin m => sparse (newMass k)
  have hsp (m : ℕ) (k) : Law (weight fun _ : Fin m => sparse (newMass k)) :=
    Law.weight fun _ => by
      have h₁ := FiniteMath.SecondTerm.newMass_ge k
      have h₂ := FiniteMath.SecondTerm.newMass_le k
      exact FiniteMath.SecondTerm.law_sparse (by linarith) (by linarith)
  have hadm (k) : Admissible (ν' k) := by
    refine ⟨fun m => ?_, fun _ => newMass k, fun m => Real.exp (1/((m:ℝ)+1)), fun _ => ⟨?_, ?_⟩,
      ?_, fun m y => ?_⟩
    · simp only [ν']
      split
      · next h => exact ⟨h.1.nonneg, h.1.sum_one⟩
      · exact ⟨(hsp m k).nonneg, (hsp m k).sum_one⟩
    · have := FiniteMath.SecondTerm.newMass_ge k; norm_num at this ⊢; linarith
    · have := FiniteMath.SecondTerm.newMass_le k; norm_num at this ⊢; linarith
    · have h : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h₂ := (Real.continuous_exp.tendsto 0).comp h
      rw [Real.exp_zero] at h₂
      exact h₂
    · simp only [ν']
      split
      · next h => exact h.2 y
      · exact le_mul_of_one_le_left ((hsp m k).nonneg y) (Real.one_le_exp (by positivity))
  obtain ⟨D₀, hD₀⟩ := FiniteMath.SecondTerm.half_event
  refine ⟨9, fun k => ν' (finSuccEquiv 8 k), fun k => hadm _, 1/10^11, by norm_num, max D₀ 2,
    fun D hD => ?_⟩
  filter_upwards [hD₀ D ((le_max_left _ _).trans hD), eventually_large D,
    FiniteMath.SecondTerm.newLaw_admissible, FiniteMath.SecondTerm.new_law]
    with m h hq hgood hnew ρ δ hρ hρ' hδ
  have hN : Near0 ρ δ := ⟨hρ, hρ', hδ⟩
  refine (probability_le (fun _ => (hN.lawCol m).nonneg) _ (fun x => FullRow (tr x) ∧
    FiniteMath.SecondTerm.Narrow D (m/2) x) fun x hx => ?_).trans (h ρ δ hN)
  refine ⟨fullRow_of hx.1, ?_⟩
  by_contra hnar
  refine hx.2 fun q hq' v hv α hα hα' h₁ _ => ?_
  obtain ⟨hlg, hge⟩ := hq q hq'
  have hq1 := hlg.one_lt
  have : NeZero q := ⟨by omega⟩
  have hwide := FiniteMath.SecondTerm.wide_witness ((le_max_right _ _).trans hD) hnar
    ⟨hlg, hge, witness_primZ hv⟩ (kills_of hv)
  have hcong (w : (Fin m → Fin 5) → ℝ) : chance w (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) =
      mass w (fun y => FiniteMath.SecondTerm.test (fun i => (v i : ZMod q)) y = 0) :=
    FiniteMath.SecondTerm.mass_congr fun y => FiniteMath.SecondTerm.hit_iff_test v y
  rw [hcong] at h₁
  obtain ⟨k, hk₁, hk₂⟩ := hnew ρ δ hρ hρ' hδ q hge (fun i => (v i : ZMod q)) hwide α hα hα' h₁
  have hν : ν' k m = newLaw m k := ite_eq_left (hgood k)
  refine ⟨(finSuccEquiv 8).symm k, ?_, fun y => ?_⟩
  · rw [Equiv.apply_symm_apply, hcong, hcong, hν]
    exact hk₁
  · rw [Equiv.apply_symm_apply, hν, ← Real.exp_add]
    refine (hk₂ y).trans (le_of_eq ?_)
    congr 1; ring

/-! ## The two ranges -/

/-- The large primes: an eligible order of the list has upper base at most exp(−C). -/
theorem large_orders : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ w > 0, ∀ η > 0, ∀ᶠ m : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability (m := m) (fun _ => product (original ρ δ)) (fun A => realRank A = m ∧
        ∃ q, LargeOrder D m q ∧ ∃ v, Witness q v A) ≤ Real.exp (-((cost - η) * m)) := by
  obtain ⟨D₀, h⟩ := FiniteMath.SecondTerm.large_primes
  refine ⟨D₀, fun D hD => ⟨1/10^11, by norm_num, fun η hη => ?_⟩⟩
  filter_upwards [h D hD η hη, eventually_large D] with m h hq ρ δ hρ hρ' hδ
  have hN : Near0 ρ δ := ⟨hρ, hρ', hδ⟩
  refine (probability_le (fun _ => (hN.lawCol m).nonneg) _ (FiniteMath.SecondTerm.LargeOrder D)
    fun x hx => ?_).trans (h ρ δ hN)
  obtain ⟨hr, q, hq', v, hv⟩ := hx
  obtain ⟨h₁, h₂⟩ := hq q hq'
  exact ⟨fullRow_of hr, q, v, ⟨h₁, h₂, witness_primZ hv⟩, kills_of hv⟩

/-- The proposition on orders on a fixed set of primes. The upper base is below exp(−C). -/
theorem fixed_primes : ∃ c > cost, ∀ D ≥ 2, ∃ w > 0, ∀ᶠ m : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability (m := m) (fun _ => product (original ρ δ)) (fun A => realRank A = m ∧
        ∃ h, h ∣ denominator A ∧ (∀ p, p.Prime → p ∣ h → p ≤ D) ∧
          Real.exp (0.31 * m) ≤ h ∧ (h : ℝ) ≤ D * Real.exp (0.31 * m)) ≤ Real.exp (-(c * m)) := by
  refine ⟨0.3, lt_trans FiniteMath.SecondTerm.cost_lt (by norm_num), fun D hD => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := FiniteMath.SecondTerm.small_primes hD
  refine ⟨min r₀ (1/10^11), lt_min hr₀ (by norm_num), ?_⟩
  filter_upwards [h] with m h ρ δ hρ hρ' hδ
  have hN : Near0 ρ δ := ⟨hρ, hρ'.trans (min_le_right _ _), hδ.trans (min_le_right _ _)⟩
  refine (probability_le (fun _ => (hN.lawCol m).nonneg) _ (FiniteMath.SecondTerm.SmallElig D)
    fun x hx => ?_).trans (h ρ δ hρ (hρ'.trans (min_le_left _ _)) (hδ.trans (min_le_left _ _)))
  obtain ⟨hr, h, hd, hp, h₁, h₂⟩ := hx
  have hpos : 0 < h := by exact_mod_cast (Real.exp_pos _).trans_le h₁
  obtain ⟨v, hv⟩ := (primitive_criterion _ hr hpos).mp hd
  have : NeZero h := ⟨hpos.ne'⟩
  obtain ⟨u, hu, hur⟩ := FiniteMath.SecondTerm.exists_box fun i => (v i : ZMod h)
  refine ⟨h, ⟨hpos.ne', hp, h₁, h₂⟩, u, hu, ?_, fun j => ?_⟩
  · rw [hur]; exact FiniteMath.SecondTerm.primV_of_primZ (witness_primZ hv)
  · rw [hur, ← FiniteMath.SecondTerm.hit_iff_test]
    exact kills_of hv j

end FiniteMath.Verification.ExpansionReplacement
end
