module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.ExpansionSecondProof.ToolConstants
public import Review.ExpansionSecondProof.Failures
public import Review.ExpansionSecondProof.Gain
public import Review.ExpansionSecondProof.SplitOrder

@[expose] public section

/-!
# Tests modulo primes, small orders and Fourier sums

The auxiliary statements of The second term in the singularity probability of a random sign
matrix: the rectangular test, the growth of a ball of frequencies, the estimates at small orders
and the moment estimate under the uniform counting measure.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionReplacementTools

open Finset Filter Matrix
open scoped Classical Pointwise

variable {m M N : ℕ}

/-! ## Letters -/

/-- The values of the five letters. An original letter uses 0, 1, −1 and a letter of a new law
0, 2, −2. -/
def value : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The masses of an original letter. -/
def original (ρ δ : ℝ) : Fin 5 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ), 0, 0]

/-- The letter law on 0, 2, −2 with mass p at zero. -/
def doubled (p : ℝ) : Fin 5 → ℝ := ![p, 0, 0, (1-p)/2, (1-p)/2]

/-- A probability vector. -/
def IsLaw (l : Fin 5 → ℝ) : Prop := (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1

/-- The distance to the nearest integer. -/
def distance (x : ℝ) : ℝ := |x - round x|

/-- The mean of exp(2πitZ) for a letter Z. -/
def transform (l : Fin 5 → ℝ) (t : ℝ) : ℂ :=
  ∑ a, (l a : ℂ) * Complex.exp (((2 * Real.pi * (t * value a) : ℝ) : ℂ) * Complex.I)

/-- The bound on the transform of one letter. -/
def Decay (a : ℝ) (l : Fin 5 → ℝ) : Prop :=
  ∀ t : ℝ, ‖transform l t‖ ≤ Real.exp (-(a * distance (2*t) ^ 2))

open FiniteMath.SecondTerm (Law Mild val matZ tr test dot fm sn red PrimV Narrow Near Modest BigAtom
  atomOf Fail highSum box res)
open FiniteMath.Verification.ExpansionSwitch (mass weight)

theorem law_of {l : Fin 5 → ℝ} (h : IsLaw l) : Law l := ⟨h.1, h.2⟩

theorem mild_of {a : ℝ} (ha : 0 < a) {l : Fin 5 → ℝ} (h : Decay a l) : Mild (a / Real.pi ^ 2) l :=
  FiniteMath.SecondTerm.mild_of_transform ha.le h

/-- Original and new letters satisfy the bound with a common constant. -/
theorem one_letter : ∃ a > 0, (∃ w > 0, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    Decay a (original ρ δ)) ∧ ∀ p, 0.70 ≤ p → p ≤ 0.95 → Decay a (doubled p) := by
  refine ⟨1/50, by norm_num, ⟨1/10, by norm_num, fun ρ δ hρ hρ' hδ t => ?_⟩, fun p hp hp' t => ?_⟩
  · refine (FiniteMath.SecondTerm.transform_orig hρ hρ' hδ t).trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ distance (2*t) ^ 2 := sq_nonneg _
    change -(1/2 * distance (2*t)^2) ≤ _
    linarith
  · exact FiniteMath.SecondTerm.transform_sparse (by norm_num at hp ⊢; linarith)
      (by norm_num at hp' ⊢; linarith) t

/-! ## Matrices with independent entries -/

/-- The integer matrix with the listed rows. -/
def matrix (B : Fin M → Fin N → Fin 5) : Matrix (Fin M) (Fin N) ℤ := of fun i j => value (B i j)

/-- The probability of an event for independent entries with laws l i j. -/
def probability (l : Fin M → Fin N → Fin 5 → ℝ) (E : (Fin M → Fin N → Fin 5) → Prop) : ℝ :=
  ∑ B, if E B then ∏ i, ∏ j, l i j (B i j) else 0

/-- Every rational relation between the columns uses more than L of them. An integral multiple
of a rational relation is integral. -/
def NoShort (L : ℕ) (A : Matrix (Fin M) (Fin N) ℤ) : Prop :=
  ∀ u : Fin N → ℤ, u ≠ 0 → A *ᵥ u = 0 → L < (univ.filter fun j => u j ≠ 0).card

/-- The columns in S are dependent over the rationals or modulo some prime above D. -/
def Dependent (D : ℕ) (A : Matrix (Fin M) (Fin N) ℤ) (S : Finset (Fin N)) : Prop :=
  (∃ u : Fin N → ℤ, u ≠ 0 ∧ (∀ j ∉ S, u j = 0) ∧ A *ᵥ u = 0) ∨
  ∃ p : ℕ, p.Prime ∧ D < p ∧ ∃ u : Fin N → ℤ, (∃ j, ¬ (p : ℤ) ∣ u j) ∧ (∀ j ∉ S, u j = 0) ∧
    ∀ i, (p : ℤ) ∣ (A *ᵥ u) i

theorem mulVec_dot (B : Fin M → Fin N → Fin 5) (u : Fin N → ℤ) (i : Fin M) :
    (matrix B *ᵥ u) i = dot u (B i) := FiniteMath.SecondTerm.mulVec_matZ B u i

theorem noShort_of {L : ℕ} {B : Fin M → Fin N → Fin 5} (h : NoShort L (matrix B)) :
    FiniteMath.SecondTerm.NoShort L B := fun u hu hr =>
  h u hu (funext fun i => (mulVec_dot B u i).trans (hr i))

theorem test_cast {q : ℕ} (u : Fin N → ℤ) (y : Fin N → Fin 5) :
    test (fun j => (u j : ZMod q)) y = ((dot u y : ℤ) : ZMod q) := by
  unfold test dot; push_cast; rfl

theorem narrow_of_mod {D K p : ℕ} {B : Fin M → Fin N → Fin 5} (hp : p.Prime) (hD : D < p)
    {S : Finset (Fin N)} (hS : S.card ≤ K) {u : Fin N → ℤ} (hu : ∃ j, ¬ (p : ℤ) ∣ u j)
    (hs : ∀ j ∉ S, u j = 0) (hr : ∀ i, (p : ℤ) ∣ (matrix B *ᵥ u) i) : Narrow D K B := by
  refine ⟨p, hp, hD, fun j => (u j : ZMod p), fun h0 => ?_, fun i => ?_, (card_le_card fun j hj => ?_).trans hS⟩
  · obtain ⟨j, hj⟩ := hu
    exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 j))
  · rw [test_cast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← mulVec_dot]
    exact hr i
  · by_contra hjS
    exact (mem_filter.mp hj).2 (by dsimp only; rw [hs j hjS, Int.cast_zero])

theorem narrow_of {D K : ℕ} {B : Fin M → Fin N → Fin 5} {S : Finset (Fin N)} (hS : S.card ≤ K)
    (h : Dependent D (matrix B) S) : Narrow D K B := by
  rcases h with ⟨u, hu, hs, hr⟩ | ⟨p, hp, hD, u, hu, hs, hr⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hj : u j ≠ 0 := hj
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (D + (u j).natAbs + 1)
    refine narrow_of_mod hp (by omega) hS ⟨j, fun hd => ?_⟩ hs fun i => ?_
    · have h₁ := Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natCast_dvd.mp hd)
      omega
    · rw [hr]; exact dvd_zero _
  · exact narrow_of_mod hp hD hS hu hs hr

/-- Lemma "rectangular test". Height and width differ from m by at most J. -/
theorem rectangular_test {a ξ A₀ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hξ' : ξ < 1) (hA : 0 < A₀) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ J : ℕ, ∀ᶠ m : ℕ in atTop, ∀ M N : ℕ,
      M ≤ m+J → m ≤ M+J → N ≤ m+J → m ≤ N+J → ∀ l : Fin M → Fin N → Fin 5 → ℝ,
        (∀ i j, IsLaw (l i j)) → (∀ i j, Decay a (l i j)) →
          probability l (fun B => NoShort L (matrix B) ∧
            ∃ S : Finset (Fin N), (S.card : ℝ) ≤ (1-ξ) * m ∧ Dependent D (matrix B) S) ≤
          Real.exp (-(A₀ * m)) := by
  obtain ⟨L₀, h⟩ := FiniteMath.SecondTerm.rect_window (a := a / Real.pi ^ 2)
    (div_pos ha (pow_pos Real.pi_pos 2)) hξ hξ' hA
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨D₀, h⟩ := h L hL
  refine ⟨D₀, fun D hD J => ?_⟩
  filter_upwards [h D hD J] with m h M N h₁ h₂ h₃ _ l hl hd
  refine le_trans ?_ (h M N h₁ h₂ h₃ l (fun i j => law_of (hl i j)) fun i j => mild_of ha (hd i j))
  refine FiniteMath.SecondTerm.mass_mono (Law.weight fun i => Law.weight fun j =>
    law_of (hl i j)).nonneg fun B hB => ⟨noShort_of hB.1, ?_⟩
  obtain ⟨S, hS, hdep⟩ := hB.2
  exact narrow_of (Nat.le_floor hS) hdep

/-! ## Small orders -/

/-- A squarefree order Q with 1 < Q ≤ X and all primes above D. -/
def SmallOrder (D : ℕ) (X : ℝ) (Q : ℕ) : Prop :=
  Squarefree Q ∧ 1 < Q ∧ (Q : ℝ) ≤ X ∧ ∀ p, p.Prime → p ∣ Q → D < p

/-- A primitive column w modulo Q (its coordinates generate the residues) with Aw = 0 modulo Q. -/
def RightRelation (Q : ℕ) (w : Fin N → ℤ) (A : Matrix (Fin M) (Fin N) ℤ) : Prop :=
  (∃ c : Fin N → ℤ, (Q : ℤ) ∣ (∑ j, w j * c j) - 1) ∧ ∀ i, (Q : ℤ) ∣ (A *ᵥ w) i

/-- The probability that one row with letter laws l passes the test w modulo Q. -/
def passes (l : Fin N → Fin 5 → ℝ) (Q : ℕ) (w : Fin N → ℤ) : ℝ :=
  ∑ y : Fin N → Fin 5, if (Q : ℤ) ∣ ∑ j, w j * value (y j) then ∏ j, l j (y j) else 0

theorem right_of {Q : ℕ} {w : Fin N → ℤ} {B : Fin M → Fin N → Fin 5}
    (h : RightRelation Q w (matrix B)) : PrimV (fun j => (w j : ZMod Q)) ∧
      ∀ i, test (fun j => (w j : ZMod Q)) (B i) = 0 := by
  refine ⟨FiniteMath.SecondTerm.primV_of_primZ
    (FiniteMath.SecondTerm.primZ_of_primitive h.1 dvd_rfl), fun i => ?_⟩
  rw [test_cast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← mulVec_dot]
  exact h.2 i

theorem passes_eq (l : Fin N → Fin 5 → ℝ) (Q : ℕ) (w : Fin N → ℤ) :
    passes l Q w = atomOf l (fun j => (w j : ZMod Q)) := by
  have h := FiniteMath.SecondTerm.mass_congr (p := weight l)
    (E := fun y => (Q : ℤ) ∣ ∑ j, w j * value (y j))
    (F := fun y => test (fun j => (w j : ZMod Q)) y = 0) fun y => by
      rw [test_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  exact (FiniteMath.SecondTerm.sum_ite_eq_mass (weight l) _).trans h

/-- The estimate at small orders and the bound 16/Q before it. The rows are independent copies
of one row whose letters satisfy the bound with constant a. The constants may be changed
afterwards: b can be decreased, L and D increased. -/
theorem small_orders {a : ℝ} (ha : 0 < a) : ∃ τ > 0, ∃ b₀ > 0, 2 * b₀ < a * τ ∧
    ∃ L₀ D₀ : ℕ, ∀ L ≥ L₀, ∀ D ≥ D₀, ∀ b, 0 < b → b ≤ b₀ → ∀ᶠ m : ℕ in atTop,
      ∀ l : Fin (m+1) → Fin 5 → ℝ, (∀ j, IsLaw (l j)) → (∀ j, Decay a (l j)) →
        probability (fun _ : Fin m => l) (fun B => NoShort L (matrix B) ∧
          ∃ Q, SmallOrder D (Real.exp (b * m)) Q ∧ ∃ w, RightRelation Q w (matrix B) ∧
            ∑ j, distance (2 * w j / Q) ^ 2 < τ * m) ≤ Real.exp (-(4 * m)) ∧
        probability (fun _ : Fin m => l) (fun B => NoShort L (matrix B) ∧
          ∃ Q, SmallOrder D (Real.exp (b * m)) Q ∧ ∃ w, RightRelation Q w (matrix B) ∧
            16 / Q < passes l Q w) ≤ Real.exp (-(6 * m)) := by
  have hpi := Real.pi_pos
  have ha' : 0 < a / Real.pi ^ 2 := div_pos ha (pow_pos hpi 2)
  obtain ⟨τ, hτ, b, hb, L₀, D₀, hD₀, h⟩ := FiniteMath.SecondTerm.small_order_window ha'
  have hτ' : 0 < τ / Real.pi ^ 2 := div_pos hτ (pow_pos hpi 2)
  refine ⟨τ / Real.pi ^ 2, hτ', min b (a * (τ / Real.pi ^ 2) / 4), lt_min hb (by positivity), ?_,
    L₀, D₀, fun L hL D hD c hc hc' => ?_⟩
  · have : min b (a * (τ / Real.pi ^ 2) / 4) ≤ a * (τ / Real.pi ^ 2) / 4 := min_le_right _ _
    have h₁ : 0 < a * (τ / Real.pi ^ 2) := by positivity
    linarith
  filter_upwards [h] with m h l hl hd
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hX : (1:ℝ) ≤ Real.exp (c*m) := Real.one_le_exp (by positivity)
  obtain ⟨h₁, h₂⟩ := h l (fun j => law_of (hl j)) (fun j => mild_of ha (hd j)) ⌊Real.exp (c*m)⌋₊
    (Nat.le_floor (by exact_mod_cast hX)) ((Nat.floor_le (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc'.trans (min_le_left _ _)) hm₀)))
  have hlaw := Law.weight (ι := Fin m) fun _ => Law.weight fun j => law_of (hl j)
  have hns {B : Fin m → Fin (m+1) → Fin 5} (h : NoShort L (matrix B)) :
      FiniteMath.SecondTerm.NoShort L₀ B := fun u hu hr => hL.trans_lt (noShort_of h u hu hr)
  have hmod {Q : ℕ} (h : SmallOrder D (Real.exp (c*m)) Q) : Modest D₀ ⌊Real.exp (c*m)⌋₊ Q :=
    ⟨h.1, h.2.1, Nat.le_floor h.2.2.1, fun p hp hd => lt_of_le_of_lt hD (h.2.2.2 p hp hd)⟩
  constructor
  · refine le_trans (FiniteMath.SecondTerm.mass_mono hlaw.nonneg fun B hB => ?_) h₁
    obtain ⟨hs, Q, hQ, w, hw, hd⟩ := hB
    obtain ⟨hp, hr⟩ := right_of hw
    have hQ₀ : NeZero Q := ⟨by have := hQ.2.1; omega⟩
    refine ⟨hns hs, Q, hmod hQ, _, hp, hr, hQ₀, ?_⟩
    have h₃ (j) : sn (2 * (w j : ZMod Q)) ≤ Real.pi ^ 2 * distance (2 * w j / Q) ^ 2 := by
      have e₁ : (2 * (w j : ZMod Q)) = ((2 * w j : ℤ) : ZMod Q) := by push_cast; ring
      have e₂ : (2 * (w j : ℝ) / Q) = ((2 * w j : ℤ) : ℝ) / Q := by push_cast; ring
      rw [e₁, e₂, FiniteMath.SecondTerm.sn_int]
      exact FiniteMath.SecondTerm.sin_sq_le_far _
    refine (sum_le_sum fun j _ => h₃ j).trans_lt ?_
    rw [← mul_sum]
    have h₄ := mul_lt_mul_of_pos_left hd (pow_pos hpi 2)
    refine h₄.trans_eq ?_
    field_simp
  · refine le_trans (FiniteMath.SecondTerm.mass_mono hlaw.nonneg fun B hB => ?_) h₂
    obtain ⟨hs, Q, hQ, w, hw, hd⟩ := hB
    obtain ⟨hp, hr⟩ := right_of hw
    rw [passes_eq] at hd
    exact ⟨hns hs, Q, hmod hQ, _, hp, hr, hd⟩

/-! ## The moment estimate -/

/-- The function f of the moment estimate. -/
def bound (t : ℝ) : ℝ := Real.sqrt (1 - 0.98 * Real.sin (Real.pi * t) ^ 2)

/-- The moment estimate, for every m and q. Vectors modulo q are given by representatives. The
order of g modulo q is q / gcd(q, g). -/
theorem moment_estimate {A₁ : ℝ} (hA : 0 < A₁) : ∃ K : ℕ, ∃ b₁ > 0, ∀ m q : ℕ, 0 < q →
    (q : ℝ) ≤ Real.exp (0.32 * m) →
      (((Fintype.piFinset fun _ : Fin m => range q).filter fun v => ¬ ∀ I : Finset (Fin m),
        0.99 * (m : ℝ) ≤ I.card → ∑ g ∈ range q with K < q / q.gcd g,
          ∏ i ∈ I, bound (g * v i / q) ≤ Real.exp (-(b₁ * m))).card : ℝ) ≤
        Real.exp (-(A₁ * m)) * (q : ℝ) ^ m := by
  obtain ⟨K₀, hK₀, b, hb, h⟩ := FiniteMath.SecondTerm.few_failures hA
  obtain ⟨m₀, h⟩ := eventually_atTop.mp h
  refine ⟨max K₀ ⌈Real.exp (0.32 * m₀)⌉₊, b, hb, fun m q hq hqm => ?_⟩
  have hq₀ : NeZero q := ⟨hq.ne'⟩
  rcases Nat.lt_or_ge m m₀ with hm | hm
  · -- small sizes: no frequency has such a large order
    have hqK : q ≤ max K₀ ⌈Real.exp (0.32 * m₀)⌉₊ := by
      refine le_trans ?_ (le_max_right _ _)
      have h₁ : (m:ℝ) ≤ m₀ := by exact_mod_cast hm.le
      have h₂ : (q:ℝ) ≤ ⌈Real.exp (0.32 * m₀)⌉₊ :=
        (hqm.trans (Real.exp_le_exp.mpr (by linarith))).trans (Nat.le_ceil _)
      exact_mod_cast h₂
    have h0 : ((Fintype.piFinset fun _ : Fin m => range q).filter fun v => ¬ ∀ I : Finset (Fin m),
        0.99 * (m : ℝ) ≤ I.card → ∑ g ∈ range q with max K₀ ⌈Real.exp (0.32 * m₀)⌉₊ < q / q.gcd g,
          ∏ i ∈ I, bound (g * v i / q) ≤ Real.exp (-(b * m))) = ∅ := by
      refine filter_eq_empty_iff.mpr fun v _ => not_not.mpr fun I _ => ?_
      have : ((range q).filter fun g => max K₀ ⌈Real.exp (0.32 * m₀)⌉₊ < q / q.gcd g) = ∅ :=
        filter_eq_empty_iff.mpr fun g _ => not_lt.mpr ((Nat.div_le_self _ _).trans hqK)
      rw [this, sum_empty]
      exact (Real.exp_pos _).le
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  refine le_trans ?_ (h m hm q hqm)
  have hfm (g x : ℕ) : fm ((g : ZMod q) * (x : ZMod q)) = bound (g * x / q) := by
    have e : ((g : ZMod q) * (x : ZMod q)) = ((g * x : ℤ) : ZMod q) := by push_cast; ring
    unfold fm bound
    rw [e, FiniteMath.SecondTerm.sn_int]
    push_cast; rfl
  have hinj : Set.InjOn (fun g : ℕ => (g : ZMod q)) (range q : Finset ℕ) := by
    intro g hg g' hg' h
    have h₁ := congrArg ZMod.val h
    dsimp only at h₁
    rwa [ZMod.val_cast_of_lt (mem_range.mp hg), ZMod.val_cast_of_lt (mem_range.mp hg')] at h₁
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun v i => ((v i : ℕ) : ZMod q)) (fun v hv => ?_) ?_)
  · obtain ⟨_, hv⟩ := mem_filter.mp hv
    push Not at hv
    obtain ⟨I, hI, hlt⟩ := hv
    refine mem_filter.mpr ⟨mem_univ _, I, hI, hlt.trans_le ?_⟩
    unfold highSum
    calc _ = ∑ g ∈ (range q).filter (fun g => max K₀ ⌈Real.exp (0.32 * m₀)⌉₊ < q / q.gcd g),
          ∏ i ∈ I, fm ((g : ZMod q) * (v i : ZMod q)) :=
          sum_congr rfl fun g _ => prod_congr rfl fun i _ => (hfm g (v i)).symm
      _ = ∑ g ∈ ((range q).filter (fun g => max K₀ ⌈Real.exp (0.32 * m₀)⌉₊ < q / q.gcd g)).image
          (fun g : ℕ => (g : ZMod q)), ∏ i ∈ I, fm (g * (v i : ZMod q)) :=
          (sum_image (f := fun g : ZMod q => ∏ i ∈ I, fm (g * (v i : ZMod q)))
            (g := fun g : ℕ => (g : ZMod q)) (hinj.mono fun g hg => (mem_filter.mp hg).1)).symm
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun _ _ _ =>
            prod_nonneg fun _ _ => FiniteMath.SecondTerm.fm_nonneg _
          obtain ⟨g', hg', rfl⟩ := mem_image.mp hg
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [ZMod.addOrderOf_coe _ hq.ne']
          exact (le_max_left _ _).trans (mem_filter.mp hg').2.le
  · intro v hv v' hv' h
    have hv := Fintype.mem_piFinset.mp (mem_filter.mp hv).1
    have hv' := Fintype.mem_piFinset.mp (mem_filter.mp hv').1
    funext i
    exact hinj (hv i) (hv' i) (congrFun h i)

/-! ## Growth of a ball of frequencies -/

/-- A sumset without a coset of a nontrivial subgroup. -/
theorem sumset {G : Type} [AddCommGroup G] (S T : Finset G) (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ H : AddSubgroup G, H ≠ ⊥ → ∀ x : G, ∃ y ∈ H, x + y ∉ S + T) :
    S.card + T.card ≤ (S + T).card + 1 := by
  refine FiniteMath.SecondTerm.card_add_ge (↑(S + T) : Set G) (fun g hg x => ?_) S T hS hT
    fun s hs t ht => mem_coe.mpr (add_mem_add hs ht)
  by_contra! hcon
  -- the multiples of g stay in a finite set, so g has finite order
  have hfin : IsOfFinAddOrder g := by
    by_contra hinf
    have hinj : Function.Injective fun k : ℕ => x + k • g := fun k k' hk =>
      (injective_nsmul_iff_not_isOfFinAddOrder.mpr hinf) (add_left_cancel hk)
    exact Set.infinite_of_injective_forall_mem hinj hcon (S + T).finite_toSet
  obtain ⟨y, hy, hxy⟩ := h (AddSubgroup.zmultiples g) (by simpa using hg) x
  obtain ⟨k, rfl⟩ := (hfin.mem_multiples_iff_mem_zmultiples).mpr hy
  exact hxy (mem_coe.mp (hcon k))

/-- The function B(h). -/
def energy (q : ℕ) (v : Fin m → ℤ) (h : ℕ) : ℝ :=
  ∑ i, Real.sin (2 * Real.pi * h * v i / q) ^ 2

/-- The sum M(s) over the ball of radius R = 10⁻⁸m, with b = 0.499. -/
def ballSum (q : ℕ) (v : Fin m → ℤ) (s : ℝ) : ℝ :=
  ∑ h ∈ range q with energy q v h ≤ 1/10^8 * m, Real.exp (-(s * 0.499 * energy q v h))

theorem sum_range_zmod {q : ℕ} [NeZero q] (P : ZMod q → Prop) (f : ZMod q → ℝ) :
    ∑ h ∈ range q with P ((h : ℕ) : ZMod q), f (h : ZMod q) = ∑ h with P h, f h := by
  refine sum_nbij' (fun h => (h : ZMod q)) ZMod.val (fun h hh => ?_) (fun h hh => ?_) (fun h hh => ?_)
    (fun h _ => ZMod.natCast_zmod_val h) fun _ _ => rfl
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hh).2⟩
  · refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt h), ?_⟩
    rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hh).2
  · exact ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp hh).1)

theorem energy_eq {q : ℕ} [NeZero q] (v : Fin m → ℤ) (h : ℕ) :
    energy q v h = FiniteMath.SecondTerm.ball (fun i => 2 * (v i : ZMod q)) (h : ZMod q) := by
  unfold energy FiniteMath.SecondTerm.ball
  refine sum_congr rfl fun i _ => ?_
  have e : (h : ZMod q) * (2 * (v i : ZMod q)) = ((h * (2 * v i) : ℤ) : ZMod q) := by push_cast; ring
  rw [e, FiniteMath.SecondTerm.sn_int]
  congr 2
  push_cast; ring

theorem ballSum_eq {q : ℕ} [NeZero q] (v : Fin m → ℤ) (s : ℝ) : ballSum q v s =
    FiniteMath.SecondTerm.ballSum (fun i => 2 * (v i : ZMod q)) (1/10^8 * m) (s * 0.499) := by
  unfold ballSum FiniteMath.SecondTerm.ballSum
  simp only [energy_eq]
  exact sum_range_zmod
    (fun h => FiniteMath.SecondTerm.ball (fun i => 2 * (v i : ZMod q)) h ≤ 1/10^8 * m)
    fun h => Real.exp (-(s * 0.499 * FiniteMath.SecondTerm.ball (fun i => 2 * (v i : ZMod q)) h))

theorem wide_of {q : ℕ} [NeZero q] {v : Fin m → ℤ} (h : ∀ p, p.Prime → p ∣ q →
    2 < p ∧ (m : ℝ)/2 < (univ.filter fun i => ¬ (p : ℤ) ∣ v i).card) :
    FiniteMath.SecondTerm.Wide ((m:ℝ)/2) (fun i => 2 * (v i : ZMod q)) := by
  have h₁ : FiniteMath.SecondTerm.Wide ((m/2 + 1 : ℕ) : ℝ) (fun i => 2 * (v i : ZMod q)) := by
    apply FiniteMath.SecondTerm.wide_of_primes
    intro p hp hd
    obtain ⟨hp2, hc⟩ := h p hp hd
    have : Fact p.Prime := ⟨hp⟩
    have hp2' : (2 : ZMod p) ≠ 0 := by
      intro h
      have h₂ : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h₂)
      omega
    have h₂ : (univ.filter fun i => ¬ (p : ℤ) ∣ v i) ⊆
        univ.filter fun i => red hd (fun i => 2 * (v i : ZMod q)) i ≠ 0 := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold red
      rw [map_mul, map_intCast, map_ofNat]
      exact mul_ne_zero hp2' fun h => (mem_filter.mp hi).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    refine le_trans ?_ (card_le_card h₂)
    have h₃ : m < 2 * (univ.filter fun i => ¬ (p : ℤ) ∣ v i).card := by
      have : (m:ℝ) < 2 * ((univ.filter fun i => ¬ (p : ℤ) ∣ v i).card : ℝ) := by linarith
      exact_mod_cast this
    omega
  intro g hg
  refine le_trans ?_ (h₁ g hg)
  have : m < 2 * (m/2 + 1) := by omega
  have h : (m : ℝ) < 2 * ((m/2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- The lemma on the growth of the ball, uniformly in q, v and z. The row v has more than m/2
nonzero coordinates modulo every prime factor of q, all primes being odd, and M(1) is at least
0.999 exp((0.31 − C)m) with C = log(4/3) + 10⁻¹¹. -/
theorem ball_growth {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ m : ℕ in atTop, ∀ (q : ℕ) (v : Fin m → ℤ), 0 < q →
    (∀ p, p.Prime → p ∣ q → 2 < p ∧ (m : ℝ)/2 < (univ.filter fun i => ¬ (p : ℤ) ∣ v i).card) →
    0.999 * Real.exp ((0.31 - (Real.log (4/3) + 1/10^11)) * m) ≤ ballSum q v 1 →
    ∀ z, 0 < z → z < 1 →
      (1 - κ) * (if z ≤ 1/4 then 2 else 2 ^ ((1-z)/3)) * ballSum q v 1 ≤ ballSum q v z := by
  let κ' := min (κ/2) 1
  have hκ' : 0 < κ' := lt_min (by linarith) one_pos
  have hκ₁ : κ' ≤ κ/2 := min_le_left _ _
  have hcost := FiniteMath.SecondTerm.cost_lt
  unfold FiniteMath.SecondTerm.cost at hcost
  filter_upwards [eventually_gt_atTop 0,
    FiniteMath.SecondTerm.eventually_poly_le (2/κ') 0 (show (0:ℝ) < 3*(0.499/4)*(1/10^8/4) by norm_num),
    FiniteMath.SecondTerm.eventually_poly_le (2/κ') 0 (show (0:ℝ) < 0.0219 by norm_num)]
    with m hm e₁ e₂ q v hq hv hM z hz hz'
  rw [pow_zero, mul_one] at e₁ e₂
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hq₀ : NeZero q := ⟨hq.ne'⟩
  rw [ballSum_eq] at hM
  rw [ballSum_eq, ballSum_eq]
  rw [one_mul] at hM ⊢
  set M := FiniteMath.SecondTerm.ballSum (fun i => 2 * (v i : ZMod q)) (1/10^8 * m) 0.499 with hMdef
  have hM₀ : 0 ≤ M := FiniteMath.SecondTerm.ballSum_nonneg _ _ _
  obtain ⟨g₁, g₂⟩ := FiniteMath.SecondTerm.ballSum_gain (κ := κ') (b := 0.499) (wide_of hv)
    (show (0:ℝ) ≤ 1/10^8 * m by positivity) (by linarith) (by norm_num) hκ'.le
    (by
      have h₁ : (3*(0.499/4)*(1/10^8/4) * m : ℝ) = 3*(0.499/4)*(1/10^8 * m/4) := by ring
      rw [h₁, div_le_iff₀ hκ'] at e₁
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith)
    (by
      have h₁ : Real.exp (0.0219*m) ≤ Real.exp ((0.31 - (Real.log (4/3) + 1/10^11)) * m) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hm₀.le)
      rw [div_le_iff₀ hκ'] at e₂
      have h₂ : 0.999 * Real.exp (0.0219*m) ≤ M := by linarith
      have h₃ := mul_le_mul_of_nonneg_left h₂ hκ'.le
      have h₄ : 1 ≤ κ' * (0.999 * Real.exp (0.0219*m)) := by linarith
      exact h₄.trans h₃)
  have hA : 0 ≤ FiniteMath.SecondTerm.ballSum (fun i => 2 * (v i : ZMod q)) (1/10^8 * m) (z*0.499) :=
    FiniteMath.SecondTerm.ballSum_nonneg _ _ _
  by_cases h4 : z ≤ 1/4
  · rw [ite_eq_left h4]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hM₀) (g₁ z h4)
    linarith
  · rw [ite_eq_right h4]
    have g₃ := g₂ z hz'
    set A := FiniteMath.SecondTerm.ballSum (fun i => 2 * (v i : ZMod q)) (1/10^8 * m) (z*0.499)
    rcases le_or_gt 1 κ with hκ1 | hκ1
    · refine le_trans ?_ hA
      have h₁ : (0:ℝ) ≤ 2 ^ ((1-z)/3) := by positivity
      have : (1-κ) * 2 ^ ((1-z)/3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h₁
      exact mul_nonpos_of_nonpos_of_nonneg this hM₀
    have h₁ : (0:ℝ) < 2 ^ ((1-z)/3) := by positivity
    have h₂ : (2:ℝ) ^ ((1-z)/3) * (1/2 + κ') ^ ((1-z)/3) ≤ 1 + 2*κ' := by
      rw [← Real.mul_rpow (by norm_num) (by linarith), show 2 * (1/2 + κ') = 1 + 2*κ' by ring]
      calc (1 + 2*κ') ^ ((1-z)/3) ≤ (1 + 2*κ') ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = _ := Real.rpow_one _
    have h₃ : 2 ^ ((1-z)/3) * M ≤ (1 + 2*κ') * A := by
      calc 2 ^ ((1-z)/3) * M ≤ 2 ^ ((1-z)/3) * ((1/2 + κ') ^ ((1-z)/3) * A) :=
            mul_le_mul_of_nonneg_left g₃ h₁.le
        _ = (2 ^ ((1-z)/3) * (1/2 + κ') ^ ((1-z)/3)) * A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hA
    have h₄ : (1-κ) * (1 + 2*κ') ≤ 1 := by nlinarith
    calc (1-κ) * 2 ^ ((1-z)/3) * M = (1-κ) * (2 ^ ((1-z)/3) * M) := by ring
      _ ≤ (1-κ) * ((1 + 2*κ') * A) := mul_le_mul_of_nonneg_left h₃ (by linarith)
      _ = ((1-κ) * (1 + 2*κ')) * A := by ring
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right h₄ hA
      _ = A := one_mul A

end FiniteMath.Verification.ExpansionReplacementTools
end
