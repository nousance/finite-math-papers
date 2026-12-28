module

public import Review.LawExtraProof.HistLabel

@[expose] public section

/-! The corank under prescribed letter counts: the exponential rate and the two leading terms. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset Filter Matrix JSS.Multiplicity
open scoped Classical Nat Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-! ## Bounds for the two terms -/

omit [Fintype ι] in
theorem zeroUnit_range (a : ι → F) (k : ℕ) (x : ι) :
    0 ≤ (k : ℝ) * zeroUnit a x ∧ (k : ℝ) * zeroUnit a x ≤ k := by
  unfold zeroUnit
  split_ifs <;> simp

theorem tilt_range {w : ι → ℝ} (hw : ∀ x, 0 < w x) (s : ℕ) (x : ι) :
    0 ≤ (s : ℝ) * tilt w s x ∧ (s : ℝ) * tilt w s x ≤ s := by
  have h1 : 0 ≤ tilt w s x := div_nonneg (pow_nonneg (hw x).le _) (sum_nonneg fun y _ => pow_nonneg (hw y).le _)
  have h2 : tilt w s x ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (sum_nonneg fun y _ => pow_nonneg (hw y).le _)
    exact single_le_sum (f := fun y => w y ^ s) (fun y _ => pow_nonneg (hw y).le _) (mem_univ x)
  exact ⟨mul_nonneg (by positivity) h1, mul_le_of_le_one_right (by positivity) h2⟩

def bothBound (w : ι → ℝ) (k : ℕ) (B : ℝ) : ℝ := max (expoBound w k B) (expoBound w (k + 1) B)

theorem zeroMass_nonneg (a : ι → F) {w : ι → ℝ} (hw : ∀ x, 0 < w x) : 0 ≤ zeroMass a w :=
  sum_nonneg fun x _ => by split_ifs <;> simp [(hw x).le]

theorem zeroTerm_lower (a : ι → F) {w : ι → ℝ} (hw : ∀ x, 0 < w x) (k : ℕ) {n : ℕ} {B : ℝ} {N : ι → ℕ}
    (hN : Near w B n N) :
    Real.exp (-bothBound w k B) * zeroMass a w ^ (k * n) ≤ zeroTerm a w k n N := by
  have h := (abs_le.1 (abs_expo_le hw hN.2 (zeroUnit_range a k))).1
  unfold zeroTerm
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (zeroMass_nonneg a hw) _)
  linarith [le_max_left (expoBound w k B) (expoBound w (k + 1) B),
    show bothBound w k B = max (expoBound w k B) (expoBound w (k + 1) B) from rfl]

theorem blockTerm_lower {w : ι → ℝ} (hw : ∀ x, 0 < w x) (k : ℕ) {n : ℕ} {B : ℝ} {N : ι → ℕ}
    (hN : Near w B n N) :
    Real.exp (-bothBound w k B) * (∑ x, w x ^ (k + 1)) ^ n ≤ blockTerm w k n N := by
  have h := (abs_le.1 (abs_expo_le hw hN.2 (tilt_range hw (k + 1)))).1
  unfold blockTerm
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (pow_nonneg (sum_nonneg fun x _ => pow_nonneg (hw x).le _) _)
  linarith [le_max_right (expoBound w k B) (expoBound w (k + 1) B),
    show bothBound w k B = max (expoBound w k B) (expoBound w (k + 1) B) from rfl]

/-! ## The rate -/

abbrev Tail (a : ι → F) (k : ℕ) {n : ℕ} (X : Mat n ι) : Prop := (X.map a).rank + k ≤ n
abbrev Exact (a : ι → F) (k : ℕ) {n : ℕ} (X : Mat n ι) : Prop := (X.map a).rank + k = n

omit [Field F] in
theorem total_congr (w : ι → ℝ) {n : ℕ} (E : Mat n ι → Prop) [DecidablePred E] :
    total w E = ∑ X : Mat n ι, if E X then ∏ i, ∏ j, w (X i j) else 0 := by
  unfold total JSS.Conditional.mass
  refine sum_congr rfl fun X _ => ?_
  by_cases h : E X
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]

theorem total_tail (a : ι → F) (w : ι → ℝ) (k n : ℕ) :
    total w (Tail a k : Mat n ι → Prop) = JSS.Exact.tail a w k n := total_congr w _

theorem total_exact (a : ι → F) (w : ι → ℝ) (k n : ℕ) :
    total w (Exact a k : Mat n ι → Prop) = JSS.Exact.mass a w k n := total_congr w _

/-- One zero block, or one block of equal rows, gives the lower bound. -/
theorem tail_lower [Nontrivial ι] {a : ι → F} (ha : Function.Injective a) {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N →
      1 / 2 * Real.exp (-bothBound w k B) * JSS.Exact.base a w k ^ n ≤
        prescribed N (Tail a k : Mat n ι → Prop) := by
  have hne : Nonempty ι := inferInstance
  filter_upwards [zero_label ha hw hB hk (by norm_num : (0 : ℝ) < 1 / 2) ∅,
    equal_block hw hne hB k (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (k + 1)]
    with n hz he hn N hN
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), #S = k + 1 := by
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k + 1) (by simpa using hn)
    exact ⟨S, hS⟩
  obtain ⟨r, hr⟩ : S.Nonempty := card_pos.1 (by omega)
  let Z : ZeroLabel n k := ⟨S.erase r, by rw [card_erase_of_mem hr, hS]; rfl⟩
  have h1 : 1 / 2 * zeroTerm a w k n N ≤ prescribed N (Tail a k : Mat n ι → Prop) := by
    refine le_trans ?_ (prescribed_mono hw hN.1
      (E := fun X : Mat n ι => labelEvent ((false, .inl Z) : Label ∅ n k) (X.map a)) fun X hX => ?_)
    · linarith [(abs_le.1 (hz N hN false Z)).1]
    · exact zeroRows_rank ⟨Z.val, Z.property, (JSS.Conditional.rowEvent_inl_iff Z (X.map a)).1 hX⟩
  have h2 : 1 / 2 * blockTerm w k n N ≤ prescribed N (Tail a k : Mat n ι → Prop) := by
    refine le_trans ?_ (prescribed_mono hw hN.1
      (E := fun X : Mat n ι => ∀ i ∈ S, ∀ j, X i j = X r j) fun X hX => ?_)
    · linarith [(abs_le.1 (he N hN S hS r hr)).1]
    · have h3 := JSS.rank_delete_rows (X.map a) (S.erase r) fun i hi => Or.inr
        ⟨r, by simp, funext fun j => congrArg a (hX i (mem_of_mem_erase hi) j)⟩
      rwa [card_erase_of_mem hr, hS] at h3
  have h3 := zeroTerm_lower a hw k hN
  have h4 := blockTerm_lower hw k hN
  have h5 : JSS.Exact.base a w k = max (zeroMass a w ^ k) (∑ x, w x ^ (k + 1)) := rfl
  rcases max_choice (zeroMass a w ^ k) (∑ x, w x ^ (k + 1)) with h | h
  · rw [h5, h, ← pow_mul]
    linarith
  · rw [h5, h]
    linarith

theorem prescribed_rate [Algebra ℚ F] [Nontrivial ι] {a : ι → F} (ha : Function.Injective a)
    {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) {k : ℕ} (hk : 0 < k)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N →
      (0 < prescribed N (Tail a k : Mat n ι → Prop) ∧
        |Real.log (prescribed N (Tail a k : Mat n ι → Prop)) / n - Real.log (JSS.Exact.base a w k)| < ε) ∧
      (0 < prescribed N (Exact a k : Mat n ι → Prop) ∧
        |Real.log (prescribed N (Exact a k : Mat n ι → Prop)) / n -
          Real.log (JSS.Exact.base a w k)| < ε) := by
  wlog hB : 0 ≤ B generalizing B
  · filter_upwards [this 0 le_rfl] with n h N hN
    obtain ⟨x⟩ : Nonempty ι := inferInstance
    exact absurd ((abs_nonneg _).trans (hN.2 x)) hB
  set M := JSS.Exact.base a w k with hM
  have hM0 : 0 < M := JSS.Exact.base_pos a hw k
  obtain ⟨U, hU, hUM, hnext⟩ := JSS.Exact.smaller_tail a ha w hw hs k
  -- small exponential losses
  have hη : 0 < ε / 4 := by positivity
  set θ := Real.log (M / U) / 2 with hθ
  have hθ0 : 0 < θ := half_pos (Real.log_pos ((one_lt_div hU).2 hUM))
  set c₀ := 1 / 2 * Real.exp (-bothBound w k B) with hc₀
  have hc0 : 0 < c₀ := by positivity
  have hT : ∀ᶠ n : ℕ in atTop, total w (Tail a k : Mat n ι → Prop) ≤ (M * Real.exp (ε / 4)) ^ n := by
    have h1 : M < M * Real.exp (ε / 4) := lt_mul_of_one_lt_right hM0 (Real.one_lt_exp_iff.2 hη)
    simp only [total_tail]
    exact JSS.product_upper a ha w hw hs k hk _ ((le_max_left _ _).trans_lt h1)
      ((le_max_right _ _).trans_lt h1)
  have hdrop : ∀ᶠ n : ℕ in atTop, (Real.exp (-θ)) ^ n ≤ c₀ / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_neg_of_pos hθ0))).eventually (gt_mem_nhds (half_pos hc0))).mono fun n h => h.le
  filter_upwards [tail_lower ha hw hB hk, prescribed_le_total hw hs (B := B) hη,
    prescribed_le_total hw hs (B := B) hθ0, hT, hnext, hdrop, eventually_gt_atTop 0,
    eventually_div_le (-Real.log (c₀ / 2)) (half_pos hε)]
    with n hlow hup hup' hT hnext hdrop hn hlog N hN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hMn : 0 < M ^ n := pow_pos hM0 n
  have hupper : prescribed N (Tail a k : Mat n ι → Prop) ≤ M ^ n * Real.exp (ε / 2 * n) := by
    refine ((hup N hN).2 _).trans ?_
    calc _ ≤ (M * Real.exp (ε / 4)) ^ n * Real.exp (ε / 4 * n) := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hsplit := prescribed_split hw hN.1 (E := (Tail a k : Mat n ι → Prop)) (E' := Exact a k)
    fun X (hX : _ = _) => le_of_eq hX
  have hrest : prescribed N (fun X : Mat n ι => Tail a k X ∧ ¬Exact a k X) ≤ c₀ / 2 * M ^ n := by
    have h1 : prescribed N (fun X : Mat n ι => Tail a k X ∧ ¬Exact a k X) ≤
        prescribed N (Tail a (k + 1) : Mat n ι → Prop) := prescribed_mono hw hN.1 fun X hX => by
      have h2 : (X.map a).rank + k ≤ n := hX.1
      have h3 : ¬(X.map a).rank + k = n := hX.2
      change (X.map a).rank + (k + 1) ≤ n
      omega
    refine h1.trans (((hup' N hN).2 _).trans ?_)
    have h4 : total w (Tail a (k + 1) : Mat n ι → Prop) ≤ U ^ n := by
      rw [total_tail]
      exact hnext
    calc _ ≤ U ^ n * Real.exp (θ * n) := by gcongr
      _ = (Real.exp (-θ)) ^ n * M ^ n := by
        have h5 : U = M * Real.exp (-θ) * Real.exp (-θ) := by
          rw [mul_assoc, ← Real.exp_add, show -θ + -θ = -Real.log (M / U) by rw [hθ]; ring,
            Real.exp_neg, Real.exp_log (div_pos hM0 hU)]
          field_simp
        have h6 : Real.exp (θ * n) = (Real.exp (-θ) ^ n)⁻¹ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_neg]
          congr 1
          ring
        have h7 : Real.exp (-θ) ^ n ≠ 0 := (pow_pos (Real.exp_pos _) n).ne'
        rw [h6]
        nth_rewrite 1 [h5]
        rw [mul_pow, mul_pow]
        field_simp
      _ ≤ _ := by gcongr
  have hl1 := hlow N hN
  have hrest0 : 0 ≤ prescribed N (fun X : Mat n ι => Tail a k X ∧ ¬Exact a k X) := by
    unfold prescribed; positivity
  have hexlow : c₀ / 2 * M ^ n ≤ prescribed N (Exact a k : Mat n ι → Prop) := by
    have h1 : c₀ * M ^ n ≤ prescribed N (Tail a k : Mat n ι → Prop) := hl1
    linarith
  have hexup : prescribed N (Exact a k : Mat n ι → Prop) ≤ M ^ n * Real.exp (ε / 2 * n) := by linarith
  have finish {p : ℝ} (h1 : c₀ / 2 * M ^ n ≤ p) (h2 : p ≤ M ^ n * Real.exp (ε / 2 * n)) :
      0 < p ∧ |Real.log p / n - Real.log M| < ε := by
    have hp : 0 < p := lt_of_lt_of_le (by positivity) h1
    have h3 := Real.log_le_log (by positivity) h1
    have h4 := Real.log_le_log hp h2
    rw [Real.log_mul (by positivity) hMn.ne', Real.log_pow] at h3
    rw [Real.log_mul hMn.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h4
    refine ⟨hp, ?_⟩
    have h5 : Real.log p / n - Real.log M = (Real.log p - n * Real.log M) / n := by field_simp
    rw [div_le_iff₀ hn0] at hlog
    rw [h5, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, abs_lt]
    constructor <;> nlinarith
  refine ⟨finish ?_ hupper, finish hexlow hexup⟩
  have h1 : c₀ * M ^ n ≤ prescribed N (Tail a k : Mat n ι → Prop) := hl1
  have : 0 ≤ c₀ / 2 * M ^ n := by positivity
  linarith

/-! ## The leading terms -/

/-- The part of a conditional law on a second event, compared with a mixture of labels. -/
theorem mixture_event {Ω L : Type*} [Fintype Ω] [Fintype L] {μ : Ω → ℝ}
    (A : L → Ω → Prop) (E C : Ω → Prop) (hE : 0 < JSS.Conditional.mass μ E)
    (hF : 0 < JSS.Conditional.firstMoment μ A) (hμ : ∀ x, 0 ≤ μ x) :
    |JSS.Conditional.mass μ (fun x => C x ∧ E x) -
      JSS.Conditional.mass μ E / JSS.Conditional.firstMoment μ A *
        ∑ l, JSS.Conditional.mass μ (fun x => C x ∧ A l x)| ≤
      JSS.Conditional.mass μ E * (2 * JSS.Conditional.tv (JSS.Conditional.mixture μ A) (JSS.Conditional.cond μ E)) := by
  have h1 : JSS.Conditional.mass μ (fun x => C x ∧ E x) =
      JSS.Conditional.mass μ E * ∑ x, if C x then JSS.Conditional.cond μ E x else 0 := by
    unfold JSS.Conditional.cond
    rw [mul_sum]
    change ∑ x, _ = _
    refine sum_congr rfl fun x _ => ?_
    by_cases hC : C x
    · by_cases hx : E x
      · simp only [hC, hx, and_self, ite_true]
        field_simp
      · simp [hC, hx]
    · simp [hC]
  have h2 : ∑ l, JSS.Conditional.mass μ (fun x => C x ∧ A l x) =
      JSS.Conditional.firstMoment μ A * ∑ x, if C x then JSS.Conditional.mixture μ A x else 0 := by
    unfold JSS.Conditional.mass
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hC : C x
    · simp only [hC, true_and, ite_true]
      rw [JSS.Conditional.mixture_eq hμ]
      have h3 : ∑ l, (if A l x then μ x else 0) = μ x * JSS.Conditional.count A x := by
        unfold JSS.Conditional.count
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by split_ifs <;> simp
      rw [h3]
      field_simp
    · simp [hC]
  rw [h1, h2, ← mul_assoc, div_mul_cancel₀ _ hF.ne', ← mul_sub, abs_mul, abs_of_pos hE]
  refine mul_le_mul_of_nonneg_left ?_ hE.le
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold JSS.Conditional.tv
  rw [← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hC : C x
  · simp only [hC, ite_true]
    rw [abs_sub_comm]
  · simp [hC]

def twoTerms (a : ι → F) (w : ι → ℝ) (k n : ℕ) (N : ι → ℕ) : ℝ :=
  2 * (n.choose k : ℝ) * zeroTerm a w k n N +
    2 * (symmetryCount w a : ℝ) ^ k * (n.choose (k + 1) : ℝ) * blockTerm w k n N

theorem label_sum {a : ι → F} (ha : Function.Injective a) {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (hne : Nonempty ι) {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (G : Finset F)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) (hc : symmetryCount w a = G.card) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N →
      |∑ l : Label G n k, prescribed N (fun X : Mat n ι => labelEvent l (X.map a)) - twoTerms a w k n N| ≤
        ε * twoTerms a w k n N := by
  filter_upwards [zero_label ha hw hB hk hε G, block_label ha hw hne hB k hε G hG] with n h1 h2 N hN
  have hsum (f : Label G n k → ℝ) : ∑ l, f l = ∑ b : Bool, (∑ Z : ZeroLabel n k, f (b, .inl Z) +
      ∑ P : PropLabel G n k, f (b, .inr P)) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun b _ => Fintype.sum_sum_type _
  let g : Label G n k → ℝ := fun l => match l.2 with
    | .inl _ => zeroTerm a w k n N
    | .inr _ => blockTerm w k n N
  have hg : ∑ l, g l = twoTerms a w k n N := by
    rw [hsum]
    simp only [g, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, card_zeroLabel, card_propLabel,
      twoTerms, hc]
    push_cast
    ring
  rw [← hg, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  obtain ⟨b, Z | P⟩ := l
  · exact h1 N hN b Z
  · exact h2 N hN b P

theorem twoTerms_lower (a : ι → F) {w : ι → ℝ} (hw : ∀ x, 0 < w x) (k : ℕ) {n : ℕ} {B : ℝ} {N : ι → ℕ}
    (hN : Near w B n N) :
    Real.exp (-bothBound w k B) * mainTerm n k (symmetryCount w a) (zeroMass a w) (∑ x, w x ^ (k + 1)) ≤
      twoTerms a w k n N := by
  have h1 := mul_le_mul_of_nonneg_left (zeroTerm_lower a hw k hN)
    (by positivity : (0 : ℝ) ≤ 2 * (n.choose k : ℝ))
  have h2 := mul_le_mul_of_nonneg_left (blockTerm_lower hw k hN)
    (by positivity : (0 : ℝ) ≤ 2 * (symmetryCount w a : ℝ) ^ k * (n.choose (k + 1) : ℝ))
  unfold twoTerms mainTerm
  linarith

theorem prescribed_asymptotics [Algebra ℚ F] [Nontrivial ι] {a : ι → F} (ha : Function.Injective a)
    {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hnu : ∃ x y, w x ≠ w y)
    {k : ℕ} (hk : 0 < k) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N →
      0 < twoTerms a w k n N ∧
      |prescribed N (Tail a k : Mat n ι → Prop) - twoTerms a w k n N| ≤ ε * twoTerms a w k n N ∧
      |prescribed N (Exact a k : Mat n ι → Prop) - twoTerms a w k n N| ≤ ε * twoTerms a w k n N := by
  have hne : Nonempty ι := inferInstance
  wlog hB : 0 ≤ B generalizing B
  · filter_upwards [this 0 le_rfl] with n h N hN
    obtain ⟨x⟩ : Nonempty ι := inferInstance
    exact absurd ((abs_nonneg _).trans (hN.2 x)) hB
  let hnz := injective_alphabet_has_nonzero a ha
  set G := JSS.Shannon.Counting.lawScalars w a hnz with hGdef
  have hG : ∀ t, t ∈ G ↔ JSS.Multipliers.IsLawMultiplier w a t := JSS.Shannon.Counting.mem_lawScalars hnz
  have hGc : symmetryCount w a = G.card := by
    unfold symmetryCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext t
    exact (hG t).symm
  have hG1 : 1 ≤ G.card := card_pos.mpr ⟨1, JSS.Shannon.Counting.one_mem_lawScalars hnz⟩
  obtain ⟨γ, hγ, htv⟩ := JSS.Conditional.conditional_corank_model a ha w hw hs hnu G hG k hk
  obtain ⟨γ', hγ', hasy⟩ := multiplicative_exponential_error a ha w hw hs hnu k hk
  set K := bothBound w k B with hK
  set δ := min 1 (ε / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have small {c : ℝ} (hc : 0 < c) (C : ℝ) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ n : ℕ in atTop, C * Real.exp (-c * n) ≤ t := by
    have h1 : Tendsto (fun n : ℕ => C * Real.exp (-c) ^ n) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (neg_neg_of_pos hc))).const_mul C
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds ht)] with n hn
    rw [← Real.exp_natCast_mul, mul_comm] at hn
    refine le_trans (le_of_eq ?_) hn.le
    rw [mul_comm]
    congr 2
    ring
  filter_upwards [htv, hasy, label_sum ha hw hne hB hk hδ0 G (fun t ht => (hG t).1 ht) hGc,
    prescribed_le_total hw hs (B := B) (half_pos hγ), small hγ' 1 (min 1 (ε / 8)) (by positivity),
    small (half_pos hγ) (4 * Real.exp K) (ε / 4) (by positivity), eventually_ge_atTop (k + 1)]
    with n htv hasy hlab hcnt hs1 hs2 hn N hN
  set μ := JSS.Sparse.weight w (I := Fin n) (J := Fin n) with hμdef
  have hμ : ∀ X, 0 ≤ μ X := fun X => (JSS.Sparse.weight_pos hw X).le
  set A : Label G n k → Mat n ι → Prop := fun l X => labelEvent l (X.map a) with hA
  set Φ := mainTerm n k (symmetryCount w a) (zeroMass a w) (∑ x, w x ^ (k + 1)) with hΦ
  have hF : JSS.Conditional.firstMoment μ A = Φ := by
    rw [hΦ, hGc]
    exact JSS.Shannon.Counting.label_first_moment hw hs ha fun t ht => (hG t).1 ht
  have hbase : JSS.Exact.base a w k ^ n ≤ Φ := by
    rw [hΦ, hGc]
    exact JSS.Conditional.base_pow_le_mainTerm (zeroMass_nonneg a hw)
      (sum_nonneg fun x _ => pow_nonneg (hw x).le _) hG1 hn
  have hM0 : 0 < JSS.Exact.base a w k ^ n := pow_pos (JSS.Exact.base_pos a hw k) n
  have hΦ0 : 0 < Φ := hM0.trans_le hbase
  have hlead := twoTerms_lower a hw k hN
  rw [← hΦ, ← hK] at hlead
  set T := twoTerms a w k n N with hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hlead
  have hΦT : Φ ≤ Real.exp K * T := by
    calc Φ = Real.exp K * (Real.exp (-K) * Φ) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  obtain ⟨hQ, -⟩ := hcnt N hN
  set Q := total w (fun X : Mat n ι => Counts N X) with hQdef
  have hQ0 : 0 < Q := total_counts_pos hw hN.1
  refine ⟨hT0, ?_⟩
  -- the same argument for the tail and for exact corank
  have main (E : Mat n ι → Prop)
      (h1 : |total w E - Φ| ≤ JSS.Exact.base a w k ^ n * Real.exp (-γ' * n))
      (h2 : JSS.Conditional.tv (JSS.Conditional.mixture μ A) (JSS.Conditional.cond μ E) ≤
        Real.exp (-γ * n)) : |prescribed N E - T| ≤ ε * T := by
    rw [one_mul] at hs1
    have hρ : |total w E - Φ| ≤ Real.exp (-γ' * n) * Φ := by
      refine h1.trans ?_
      rw [mul_comm]
      gcongr
    have hρ1 : |total w E - Φ| ≤ Φ := hρ.trans (mul_le_of_le_one_left hΦ0.le (hs1.trans (min_le_left _ _)))
    have hρ2 : |total w E - Φ| ≤ 1 / 2 * Φ ∨ |total w E - Φ| ≤ Φ := Or.inr hρ1
    have hE2 : total w E ≤ 2 * Φ := by linarith [(abs_le.1 hρ1).2]
    have hexp1 : Real.exp (-γ' * n) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    have hE0 : 0 < total w E := by
      have h3 : Real.exp (-γ' * n) * Φ < Φ := mul_lt_of_lt_one_left hΦ0 hexp1
      linarith [(abs_le.1 hρ).1]
    set S := ∑ l : Label G n k, prescribed N (A l) with hS
    have hlabN : |S - T| ≤ δ * T := hlab N hN
    have hS2 : S ≤ 2 * T := by
      have : δ * T ≤ T := mul_le_of_le_one_left hT0.le (min_le_left _ _)
      linarith [(abs_le.1 hlabN).2]
    have hS0 : 0 ≤ S := sum_nonneg fun l _ => by unfold prescribed; positivity
    -- from the mixture to the prescribed counts
    have hmix := mixture_event (μ := μ) A E (fun X : Mat n ι => Counts N X) hE0 (by rw [hF]; exact hΦ0) hμ
    rw [hF] at hmix
    have h4 : JSS.Conditional.mass μ (fun X : Mat n ι => Counts N X ∧ E X) = prescribed N E * Q :=
      (prescribed_mul w hN.1 E).symm
    have h5 : ∑ l, JSS.Conditional.mass μ (fun X : Mat n ι => Counts N X ∧ A l X) = S * Q := by
      rw [hS, sum_mul]
      exact sum_congr rfl fun l _ => (prescribed_mul w hN.1 (A l)).symm
    rw [h4, h5] at hmix
    have h6 : |prescribed N E - total w E / Φ * S| * Q ≤ 2 * Φ * (2 * Real.exp (-γ * n)) := by
      calc _ = |prescribed N E * Q - JSS.Conditional.mass μ E / Φ * (S * Q)| := by
            rw [← abs_of_pos hQ0, ← abs_mul, abs_of_pos hQ0]
            congr 1
            change (_ - JSS.Conditional.mass μ E / Φ * S) * Q = _
            ring
        _ ≤ _ := hmix
        _ ≤ _ := by
          have h7 : JSS.Conditional.mass μ E ≤ 2 * Φ := hE2
          have h8 : 0 ≤ JSS.Conditional.tv (JSS.Conditional.mixture μ A) (JSS.Conditional.cond μ E) := by
            unfold JSS.Conditional.tv; positivity
          gcongr
    have h9 : |prescribed N E - total w E / Φ * S| ≤ ε / 4 * T := by
      refine le_of_mul_le_mul_right (h6.trans ?_) hQ0
      have h10 : 2 * Φ * (2 * Real.exp (-γ * n)) =
          4 * Real.exp (-(γ / 2) * n) * Φ * Real.exp (-(γ / 2) * n) := by
        rw [show -γ * (n : ℝ) = -(γ / 2) * n + -(γ / 2) * n by ring, Real.exp_add]
        ring
      rw [h10]
      calc _ ≤ 4 * Real.exp (-(γ / 2) * n) * (Real.exp K * T) * Q := by gcongr
        _ = 4 * Real.exp K * Real.exp (-(γ / 2) * n) * T * Q := by ring
        _ ≤ _ := by gcongr
    have h11 : |total w E / Φ * S - S| ≤ ε / 4 * T := by
      have h12 : total w E / Φ * S - S = (total w E - Φ) / Φ * S := by field_simp
      rw [h12, abs_mul, abs_div, abs_of_pos hΦ0, abs_of_nonneg hS0]
      have h13 : |total w E - Φ| / Φ ≤ ε / 8 := by
        rw [div_le_iff₀ hΦ0]
        refine hρ.trans ?_
        have := hs1.trans (min_le_right _ _)
        gcongr
      calc _ ≤ ε / 8 * (2 * T) := by gcongr
        _ = _ := by ring
    have h14 : |S - T| ≤ ε / 4 * T := hlabN.trans (by
      have := min_le_right 1 (ε / 4)
      gcongr)
    have h15 : prescribed N E - T =
        (prescribed N E - total w E / Φ * S) + (total w E / Φ * S - S) + (S - T) := by ring
    rw [h15]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have : 0 < ε * T := by positivity
    linarith
  exact ⟨main _ (by rw [total_tail]; exact hasy.1) htv.1, main _ (by rw [total_exact]; exact hasy.2) htv.2⟩

end FiniteMath.LawHistogram
