module

public import FiniteMath.ExactWalk.Exchange
public import FiniteMath.LazyWalk.LazyRational

@[expose] public section

/-!
# The parity bound with a different probability on each column

The phase bound at p = 1/32 is the strongest one, since the lazy characteristic decreases
with p. So the bound at 1/32 can be integrated against any smaller probabilities. The
result is stated for the odds u = p/(1 − 2p) of a move against staying put.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset
open scoped Classical BigOperators
open LazyWalk LazyWalk.Exact

/-! ### Lazy sums with their own probabilities -/

section Return

variable {I A H V E F R : Type} [Fintype I] [AddCommGroup A] [AddCommGroup H] [Fintype H]
  [AddCommGroup V]

def returnv (p : I → ℝ) (a : I → A) : ℝ :=
  ∑ y : I → Step, (∏ i, weight (p i) (y i)) * (if stepSum a y = 0 then 1 else 0)

theorem expectedv (p : I → ℝ) (a : I → A) (π : A →+ H)
    (hπ : ∀ y, π ((2 : ℕ) • stepSum a y) = 0 ↔ stepSum a y = 0) :
    (𝔼 χ : AddChar H ℂ, ∏ i, kernel (p i) (χ (π (a i)))) = returnv p a := by
  have expand (χ : AddChar H ℂ) :
      ((∏ i, kernel (p i) (χ (π (a i))) : ℝ) : ℂ) =
        ∑ y : I → Step, (↑(∏ i, weight (p i) (y i)) : ℂ) * χ (π ((2 : ℕ) • stepSum a y)) := by
    rw [Complex.ofReal_prod]
    simp_rw [kernel_char]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro y _
    rw [prod_mul_distrib, Complex.ofReal_prod, stepSum, smul_sum, map_sum, char_sum]
    simp only [map_nsmul, map_zsmul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect, returnv, Complex.ofReal_sum]
  simp_rw [expand]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_expect, AddChar.expect_apply_eq_ite, hπ]
  split <;> simp

theorem kernel_anti {p r : ℝ} (h : p ≤ r) {z : ℂ} (hz : ‖z‖ = 1) : kernel r z ≤ kernel p z := by
  have hr := (Complex.abs_re_le_norm z).trans_eq hz
  have ht : 0 ≤ 1 - z.re ^ 2 := by
    nlinarith only [sq_le_sq.mpr (show |z.re| ≤ |(1 : ℝ)| by simpa using hr)]
  unfold kernel
  nlinarith only [mul_le_mul_of_nonneg_right h ht]

theorem kernel_top (z : ℂ) : 0 ≤ kernel (1/32) z :=
  kernel_nonneg (by norm_num) le_rfl z

variable [Fintype E] [Fintype F] [Fintype R]

omit [Fintype E] in
theorem quotientv (p : I → ℝ) (hle : ∀ i, p i ≤ 1/32)
    (a : I → A) (s : A) (par : A →+ V) (π : A →+ H)
    (e : E ⊕ F ⊕ R ≃ I) (U : Finset F)
    (hπ : ∀ y, π ((2 : ℕ) • stepSum (retained e U a) y) = 0 ↔
      stepSum (retained e U a) y = 0)
    (hphase : ∀ z : I → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖paritySum (par ∘ a) (par s) z‖ ≤
        ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) *
        ((∏ i ∈ U, kernel (1/32) (middle e z i)) * ∏ j, kernel (1/32) (right e z j))) :
    bitCount a s ≤ ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) *
      returnv (retained e U p) (retained e U a) := by
  refine (bitCount_le_expected_phase a s par π).trans ?_
  rw [Complex.re_expect, ← expectedv _ _ π hπ, mul_expect]
  apply expect_le_expect
  intro χ _
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, χ.norm_apply, one_mul]
  refine (hphase (fun i => χ (π (a i))) (fun _ => χ.norm_apply _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fintype.prod_sum_type]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => kernel_top _) (prod_nonneg fun _ _ => ?_)
  · rw [← prod_coe_sort U]
    exact prod_le_prod₀ (fun _ _ => kernel_top _) fun i _ =>
      kernel_anti (hle _) (χ.norm_apply _)
  · exact prod_le_prod₀ (fun _ _ => kernel_top _) fun i _ =>
      kernel_anti (hle _) (χ.norm_apply _)
  · exact (kernel_top _).trans (kernel_anti (hle _) (χ.norm_apply _))

end Return

variable {I N : Type} [Fintype I] {k r n : ℕ}

theorem countv (p : I → ℝ) (hle : ∀ i, p i ≤ 1/32)
    (a : I → Fin k → ℤ) (e : Split I k r n) (U : Finset (Fin r)) (s : Fin k → ℤ)
    (hphase : ∀ z : I → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖paritySum (residue 2 ∘ a) (residue 2 s) z‖ ≤
        ((Fintype.card (Fin r → Bit) : ℝ) * (Fintype.card (Fin n → Bit) : ℝ)) *
        ((∏ i ∈ U, kernel (1/32) (middle e z i)) * ∏ j, kernel (1/32) (right e z j))) :
    (2:ℝ)^k * (bitCount a s / 2 ^ Fintype.card I) ≤
      returnv (retained e U p) (retained e U a) := by
  obtain ⟨m, hm, _, hm'⟩ := detects_doubled (retained e U a)
  have : NeZero m := ⟨hm.ne'⟩
  have hb := quotientv p hle a s (residue 2) (residue m) e U hm'
    (by simpa only [Fintype.card_fun, Bit, ZMod.card] using hphase)
  simp only [Fintype.card_fun, Bit, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hb
  have hi : Fintype.card I = k + (r + n) := by
    rw [← Fintype.card_congr e]
    simp
  calc
    _ ≤ (2:ℝ)^k * (2^r * 2^n * returnv (retained e U p) (retained e U a) / 2 ^ Fintype.card I) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (by positivity)
    _ = returnv (retained e U p) (retained e U a) := by
      rw [hi, pow_add, pow_add]
      field_simp

/-! ### Odds -/

/-- The weight of a step after dividing by the probability of staying put. -/
def odd (u : ℝ) : Step → ℝ
  | none => 1
  | some _ => u

def oddsW {A : Type} [AddCommGroup A] (u : I → ℝ) (a : I → A) : ℝ :=
  ∑ y : I → Step, (∏ i, odd (u i) (y i)) * (if stepSum a y = 0 then 1 else 0)

/-- The probability of a move with odds u. -/
def prob (u : ℝ) : ℝ := u / (1 + 2*u)

theorem prob_le {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 1/30) : prob u ≤ 1/32 := by
  unfold prob
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem weight_prob {u : ℝ} (h0 : 0 ≤ u) (t : Step) : weight (prob u) t = odd u t / (1 + 2*u) := by
  have h : 1 + 2*u ≠ 0 := by positivity
  cases t with
  | none => simp only [weight, prob, odd]; field_simp; ring
  | some x => rfl

theorem odd_nonneg {u : ℝ} (h0 : 0 ≤ u) (t : Step) : 0 ≤ odd u t := by
  cases t
  · exact zero_le_one
  · exact h0

variable {A : Type} [AddCommGroup A]

theorem returnv_prob {u : I → ℝ} (h0 : ∀ i, 0 ≤ u i) (a : I → A) :
    returnv (fun i => prob (u i)) a * ∏ i, (1 + 2 * u i) = oddsW u a := by
  rw [returnv, oddsW, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_right_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h : 1 + 2 * u i ≠ 0 := by have := h0 i; positivity
  rw [weight_prob (h0 i), div_mul_cancel₀ _ h]

theorem oddsW_nonneg {u : I → ℝ} (h0 : ∀ i, 0 ≤ u i) (a : I → A) : 0 ≤ oddsW u a :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun i _ => odd_nonneg (h0 i) _)
    (by split <;> norm_num)

/-- Unused steps can be set to zero, at no cost. -/
theorem oddsW_inj {K : Type} [Fintype K] {u : I → ℝ} (h0 : ∀ i, 0 ≤ u i) (a : I → A)
    {ι : K → I} (hι : Function.Injective ι) : oddsW (u ∘ ι) (a ∘ ι) ≤ oddsW u a := by
  let g : (K → Step) → (I → Step) := fun y => Function.extend ι y (fun _ => none)
  have hg (y : K → Step) (i : K) : g y (ι i) = y i := hι.extend_apply _ _ _
  have ho (y : K → Step) (i : I) (hi : i ∉ Set.range ι) : g y i = none :=
    Function.extend_apply' _ _ _ hi
  have hinj : Function.Injective g := fun y z h => funext fun i => by
    rw [← hg y i, h, hg]
  let F : (I → Step) → ℝ := fun y =>
    (∏ i, odd (u i) (y i)) * (if stepSum a y = 0 then 1 else 0)
  have hF (y : I → Step) : 0 ≤ F y :=
    mul_nonneg (prod_nonneg fun i _ => odd_nonneg (h0 i) _) (by split <;> norm_num)
  calc
    _ = ∑ y : K → Step, F (g y) := by
      refine sum_congr rfl fun y _ => ?_
      have h1 : ∏ i, odd ((u ∘ ι) i) (y i) = ∏ i, odd (u i) (g y i) :=
        Fintype.prod_of_injective ι hι _ _ (fun i hi => by rw [ho y i hi]; rfl)
          fun i => by rw [hg]; rfl
      have h2 : stepSum (a ∘ ι) y = stepSum a (g y) :=
        Fintype.sum_of_injective ι hι _ _ (fun i hi => by rw [ho y i hi]; simp [jump])
          fun i => by rw [hg]; rfl
      simp only [F, h1, h2]
    _ = ∑ x ∈ univ.image g, F x := (sum_image hinj.injOn).symm
    _ ≤ ∑ x, F x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x

theorem stepSum_col (A : Matrix N I ℚ) (y : I → Step) :
    stepSum A.col y = A.mulVec (fun i => (jump (y i) : ℚ)) := by
  funext j
  simp only [stepSum, Finset.sum_apply, zsmul_eq_mul, Matrix.col, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem oddsW_rel (A : Matrix N I ℚ) (a : I → Fin k → ℤ)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (u : I → ℝ) : oddsW u a = oddsW u A.col := by
  refine sum_congr rfl fun y _ => ?_
  rw [stepSum_col, ← hrel (fun i => jump (y i))]
  rfl

/-- Original labels of the retained columns. -/
def keep (e : Split I k r n) (U : Finset (Fin r)) : ↥U ⊕ Fin n → I :=
  Sum.elim (fun i => e (.inr (.inl i.1))) (fun j => e (.inr (.inr j)))

omit [Fintype I] in
theorem keep_injective (e : Split I k r n) (U : Finset (Fin r)) :
    Function.Injective (keep e U) := by
  rintro (i | i) (j | j) h <;> have h' := e.injective h <;> simp_all

omit [Fintype I] in
theorem retained_keep {T : Type} (e : Split I k r n) (U : Finset (Fin r)) (a : I → T) :
    retained e U a = a ∘ keep e U := by
  funext i
  cases i <;> rfl

theorem pass_odds (A : Matrix N I ℚ) (b : N → ℚ) (a : I → Fin k → ℤ)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (e : Split I k r n) (U : Finset (Fin r))
    (h : ∀ p : I → ℝ, (∀ i, p i ≤ 1/32) → ∀ s,
      (2:ℝ)^k * (bitCount a s / 2 ^ Fintype.card I) ≤ returnv (retained e U p) (retained e U a))
    {u : I → ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) :
    (2:ℝ)^k * signMass A b * ∏ i ∈ univ.image (keep e U), (1 + 2 * u i) ≤ oddsW u A.col := by
  obtain ⟨s, hs⟩ := signMass_le_bitCount A a hrel b
  have hc := (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^k)).trans
    (h (fun i => prob (u i)) (fun i => prob_le (h0 i) (h1 i)) s)
  rw [retained_keep, retained_keep] at hc
  rw [prod_image (keep_injective e U).injOn, ← oddsW_rel A a hrel]
  refine le_trans ?_ (oddsW_inj h0 a (keep_injective e U))
  rw [← returnv_prob (u := u ∘ keep e U) (fun i => h0 _)]
  exact mul_le_mul_of_nonneg_right hc (prod_nonneg fun i _ => by have := h0 (keep e U i); positivity)

/-- The fair mass against the odds on the residual columns and ℓ exchanged ones. -/
theorem fair_visible (A : Matrix N I ℚ) (a : I → Fin k → ℤ) (e : Split I k r n)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (d : Fin n → Fin r → Bit)
    (hd : ∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i) :
    ∃ S : Finset I, S.card = parityRank a e + n ∧ (∀ j, rest e j ∈ S) ∧
      ∀ (b : N → ℚ) (u : I → ℝ), (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1/30) →
        (2:ℝ)^k * signMass A b * ∏ i ∈ S, (1 + 2 * u i) ≤ oddsW u A.col := by
  have hp : (0:ℝ) ≤ 1/32 := by norm_num
  obtain ⟨U, hU, hu⟩ := fourth_bound hp le_rfl d
  refine ⟨univ.image (keep e U), ?_, ?_, fun b u h0 h1 => pass_odds A b a hrel e U ?_ h0 h1⟩
  · rw [card_image_of_injective _ (keep_injective e U), card_univ, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_fin, exchange_rank_eq a e hF d hd, hU]
  · intro j
    exact mem_image.mpr ⟨.inr j, mem_univ _, rfl⟩
  · intro p hle s
    apply countv p hle a e U s
    simpa only [Fintype.card_fun, Bit, ZMod.card] using
      (exchange_phase hp le_rfl e (residue 2 ∘ a) hE d hd U hu (residue 2 s))

/-- Every fair atom is bounded by the odds on all but at most two columns per rank. -/
theorem fair_residual [Fintype N] (A : Matrix N I ℚ) :
    ∃ T : Finset I, Fintype.card I ≤ T.card + 2 * A.rank ∧
      ∀ (b : N → ℚ) (u : I → ℝ), (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1/30) →
        (2:ℝ)^A.rank * signMass A b * ∏ i ∈ T, (1 + 2 * u i) ≤ oddsW u A.col := by
  obtain ⟨a, r, n, e, d, hrel, hr, hE, hF, hd, _⟩ := relative_blocks A
  refine ⟨univ.image (keep e ∅), ?_, fun b u h0 h1 => pass_odds A b a hrel e ∅ ?_ h0 h1⟩
  · rw [card_image_of_injective _ (keep_injective e ∅), card_univ, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_fin, ← Fintype.card_congr e]
    simp only [Fintype.card_sum, Fintype.card_fin, card_empty]
    omega
  · intro p hle s
    apply countv p hle a e ∅ s
    intro z hz
    have h := parity_bound (p := 1/32) (by norm_num) le_rfl e (residue 2 ∘ a) hE d hd
      (residue 2 s) hz
    rw [prod_empty, one_mul, mul_assoc]
    simpa only [Fintype.card_fun, Bit, ZMod.card] using h

end FiniteMath.WalkNext
