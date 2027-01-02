module

public import Review.ExpansionSecondProof.MeanCover

@[expose] public section

/-! # The mean number of sign words in the span of n−1 rows -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

/-! ## Means -/

section Means
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem mean_mono (hp : ∀ x, 0 ≤ p x) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean p f ≤ mean p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

theorem mean_add (f g : Ω → ℝ) : mean p (fun x => f x + g x) = mean p f + mean p g := by
  unfold mean; simp only [mul_add, sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) : mean p (fun x => f x - g x) = mean p f - mean p g := by
  unfold mean; simp only [mul_sub, sum_sub_distrib]

theorem mean_sum {κ : Type} (s : Finset κ) (f : κ → Ω → ℝ) :
    mean p (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, mean p (f k) := by
  unfold mean; simp only [mul_sum]; rw [sum_comm]

theorem mean_ite (c : ℝ) (E : Ω → Prop) [DecidablePred E] :
    mean p (fun x => if E x then c else 0) = c * mass p E := by
  rw [← sum_ite_eq_mass]
  unfold mean
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x <;> simp only [h, ite_true, ite_false, mul_zero, mul_comm]

theorem abs_mean_le (hp : ∀ x, 0 ≤ p x) (f : Ω → ℝ) : |mean p f| ≤ mean p fun x => |f x| := by
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp x)]

end Means

/-! ## The leading terms -/

/-- The pairs and signed fours of columns. -/
def K (n : ℕ) : Finset (Lab n) := Q n 2 ∪ Q n 4

/-- The contribution of the column prescriptions. -/
def colPart (A : Fin m → Fin (m+1) → Fin 3) : ℝ :=
  ∑ q ∈ K (m+1), if Rel A (lv q) then 2^(m+1) * share q else 0

/-- The contribution of rows and signed triples. -/
def rowPart (A : Fin m → Fin n → Fin 3) : ℝ := ∑ q ∈ J m, if Suc (lv q) A then 2 else 0

theorem rowPart_eq (A : Fin m → Fin n → Fin 3) : rowPart A = 2 * ((good A).card : ℝ) := by
  unfold rowPart good
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem rowPart_nonneg (A : Fin m → Fin n → Fin 3) : 0 ≤ rowPart A := by
  rw [rowPart_eq]; positivity

theorem rowPart_le (A : Fin m → Fin n → Fin 3) : rowPart A ≤ 2 * ((J m).card : ℝ) := by
  rw [rowPart_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) (by norm_num)

theorem colPart_nonneg (A : Fin m → Fin (m+1) → Fin 3) : 0 ≤ colPart A :=
  sum_nonneg fun q _ => by
    split
    · exact mul_nonneg (by positivity) (share_nonneg q)
    · exact le_rfl

theorem colPart_le (A : Fin m → Fin (m+1) → Fin 3) : colPart A ≤ (K (m+1)).card * 2^(m+1) := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun q _ => ?_
  split
  · exact mul_le_of_le_one_right (by positivity) (share_le q)
  · positivity

theorem mass_rel_rect {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {k : ℕ} {q : Lab n} (hq : q ∈ Q n k) :
    mass (weight fun _ : Fin m => weight fun _ : Fin n => entry3 ρ δ) (fun M => Rel M (lv q)) =
      vk ρ δ k q.2.card ^ m := by
  have h := mass_forall (fun _ : Fin m => weight fun _ : Fin n => entry3 ρ δ)
    (fun _ y => dot3 (lv q) y = 0)
  refine Eq.trans h ?_
  unfold lv
  rw [prod_const, card_univ, Fintype.card_fin, mass_sv hl (Q_sub hq), (mem_Q.mp hq).1]

/-- The mean of the column part. -/
def colMean (ρ δ : ℝ) (m : ℕ) : ℝ :=
  2^m * (m+1).choose 2 * (vk ρ δ 2 0 ^ m + vk ρ δ 2 1 ^ m) +
  3/8 * 2^(m+1) * (m+1).choose 4 * (vk ρ δ 4 0 ^ m + 4 * vk ρ δ 4 1 ^ m + 3 * vk ρ δ 4 2 ^ m)

theorem mean_colPart {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) (m : ℕ) :
    mean (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ) colPart =
      colMean ρ δ m := by
  unfold colPart
  rw [mean_sum]
  simp only [mean_ite]
  unfold K
  rw [sum_union (Q_disjoint (m+1))]
  have h₂ (q) (hq : q ∈ Q (m+1) 2) : 2^(m+1) * share q *
      mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ) (fun M => Rel M (lv q)) =
      2^m * vk ρ δ 2 q.2.card ^ m := by
    rw [mass_rel_rect hl hq]; unfold share; rw [ite_eq_left (mem_Q.mp hq).1]; ring
  have h₄ (q) (hq : q ∈ Q (m+1) 4) : 2^(m+1) * share q *
      mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ) (fun M => Rel M (lv q)) =
      3/8 * 2^(m+1) * vk ρ δ 4 q.2.card ^ m := by
    rw [mass_rel_rect hl hq]; unfold share
    rw [ite_eq_right (by rw [(mem_Q.mp hq).1]; norm_num)]; ring
  rw [sum_congr rfl h₂, sum_congr rfl h₄, ← mul_sum, ← mul_sum,
    sum_Q (by norm_num) fun j => vk ρ δ 2 j ^ m, sum_Q (by norm_num) fun j => vk ρ δ 4 j ^ m]
  have h : vk ρ δ 4 3 = vk ρ δ 4 1 := vk_symm ρ δ (k := 4) (j := 1) (by norm_num)
  unfold colMean
  simp only [sum_range_succ, sum_range_zero, h]
  norm_num [Nat.choose]
  ring

/-! ## Single rows -/

theorem tail_singleton {q : Lab r} (hq : q ∈ Q r 1) : q.2.card = 0 := by
  obtain ⟨h₁, h₂⟩ := mem_Q.mp hq
  have h₃ := card_tail (S := q.1) (card_pos.mp (by omega))
  have := card_le_card h₂
  omega

theorem mass_suc_one {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {q : Lab r} (hq : q ∈ Q r 1) :
    mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) (Suc (lv q)) = (1-ρ)^n := by
  refine (mass_columns fun y => |dot3 (lv q) y| = 1).trans ?_
  congr 1
  unfold lv
  rw [mass_sv_pred hl (Q_sub hq) fun t => |t| = 1, (mem_Q.mp hq).1, tail_singleton hq]
  unfold mass
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp, Fin.sum_univ_three]
  simp [weight, letter3, entry3]
  ring

theorem card_Q1 (r : ℕ) : ((Q r 1).card : ℝ) = r := by
  have h := sum_Q (m := r) (k := 1) (by norm_num) fun _ => 1
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]; simp

theorem J_disjoint (r : ℕ) : Disjoint (Q r 1) (Q r 3) := by
  rw [disjoint_left]
  intro q h₁ h₂
  have := (mem_Q.mp h₁).1.symm.trans (mem_Q.mp h₂).1
  omega

theorem mean_rowPart {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) (m n : ℕ) :
    mean (weight fun _ : Fin m => weight fun _ : Fin n => entry3 ρ δ) rowPart =
      2 * m * (1-ρ)^n + 2 * tripleMean ρ δ m n := by
  unfold rowPart
  rw [mean_sum]
  simp only [mean_ite]
  rw [← mul_sum]
  unfold J
  rw [sum_union (J_disjoint m), sum_suc hl, sum_congr rfl fun q hq => mass_suc_one hl hq,
    sum_const, nsmul_eq_mul, card_Q1]
  ring

theorem card_J_le (r : ℕ) : ((J r).card : ℝ) ≤ 5 * ((r:ℝ)+1)^3 := by
  unfold J
  rw [card_union_of_disjoint (J_disjoint r)]
  push_cast
  rw [card_Q1]
  have h₁ := card_Q3_le r
  have h₀ : (0:ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [pow_nonneg h₀ 2, pow_nonneg h₀ 3]

/-! ## The pointwise comparison -/

/-- Two different column prescriptions. -/
def Two (A : Fin m → Fin n → Fin 3) : Prop :=
  ∃ p ∈ (K n).offDiag, Rel A (lv p.1) ∧ Rel A (lv p.2)

/-- Some column prescription. -/
def Hit (A : Fin m → Fin n → Fin 3) : Prop := ∃ q ∈ K n, Rel A (lv q)

/-- The sign words in the span at a rank failure. -/
def Low (A : Fin m → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  rk A < m ∧ (∀ j, y j ≠ 0) ∧ InSpan A y

/-- The remaining sign words at full row rank and without column prescriptions. -/
def High (A : Fin m → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  (¬ rk A < m ∧ ¬ Hit A) ∧ Rest A y

/-- The sum of the errors. -/
def err (A : Fin m → Fin (m+1) → Fin 3) : ℝ :=
  ((univ.filter (Low A)).card : ℝ) +
  (∑ q ∈ K (m+1), if Rel A (lv q) ∧ rk A < m then (2:ℝ)^(m+1) else 0) +
  (if rk A < m then 2 * ((J m).card : ℝ) else 0) +
  (if Hit A then 2 * ((J m).card : ℝ) else 0) +
  (if Two A then (((K (m+1)).card : ℝ) + 1) * 2^(m+1) else 0) +
  ((univ.filter (High A)).card : ℝ)

theorem ite_nonneg {P : Prop} [Decidable P] {c : ℝ} (hc : 0 ≤ c) : 0 ≤ (if P then c else 0) := by
  split
  · exact hc
  · exact le_rfl

theorem pointwise (A : Fin m → Fin (m+1) → Fin 3) :
    |((signs A).card : ℝ) - (colPart A + rowPart A)| ≤ err A := by
  have hS₀ : (0:ℝ) ≤ (signs A).card := Nat.cast_nonneg _
  have hS := card_signs_le A
  have hh₀ := colPart_nonneg A
  have hh := colPart_le A
  have hv₀ := rowPart_nonneg A
  have hv := rowPart_le A
  have hg : (0:ℝ) ≤ 2 * ((J m).card : ℝ) := by positivity
  have t₁ : (0:ℝ) ≤ ((univ.filter (Low A)).card : ℝ) := Nat.cast_nonneg _
  have t₂ : 0 ≤ ∑ q ∈ K (m+1), if Rel A (lv q) ∧ rk A < m then (2:ℝ)^(m+1) else 0 :=
    sum_nonneg fun q _ => ite_nonneg (P := Rel A (lv q) ∧ rk A < m) (pow_nonneg (by norm_num) _)
  have t₃ : 0 ≤ if rk A < m then 2 * ((J m).card : ℝ) else 0 := ite_nonneg hg
  have t₄ : 0 ≤ if Hit A then 2 * ((J m).card : ℝ) else 0 := ite_nonneg hg
  have t₅ : 0 ≤ if Two A then (((K (m+1)).card : ℝ) + 1) * 2^(m+1) else 0 :=
    ite_nonneg (by positivity)
  have t₆ : (0:ℝ) ≤ ((univ.filter (High A)).card : ℝ) := Nat.cast_nonneg _
  unfold err
  by_cases hD : rk A < m
  · have e₁ : univ.filter (Low A) = signs A := by
      ext y; simp only [Low, signs, mem_filter, mem_univ, true_and, hD]
    have e₂ : colPart A ≤ ∑ q ∈ K (m+1), if Rel A (lv q) ∧ rk A < m then (2:ℝ)^(m+1) else 0 := by
      refine sum_le_sum fun q _ => ?_
      by_cases h : Rel A (lv q)
      · rw [ite_eq_left h, ite_eq_left ⟨h, hD⟩]
        exact mul_le_of_le_one_right (by positivity) (share_le q)
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
    rw [e₁, ite_eq_left hD] at *
    rw [abs_le]
    constructor <;> linarith
  · by_cases hH : Hit A
    · by_cases hT : Two A
      · rw [ite_eq_left hT] at t₅ ⊢
        rw [ite_eq_left hH] at t₄ ⊢
        have : (((K (m+1)).card : ℝ) + 1) * 2^(m+1) = (K (m+1)).card * 2^(m+1) + 2^(m+1) := by ring
        rw [this] at t₅ ⊢
        have h2 : (0:ℝ) ≤ 2^(m+1) := by positivity
        have h3 : (0:ℝ) ≤ (K (m+1)).card * 2^(m+1) := by positivity
        rw [abs_le]
        constructor <;> linarith
      · obtain ⟨q, hq, hr⟩ := hH
        have e₁ : colPart A = (signs A).card := by
          rw [card_signs_rel hD hq hr]
          unfold colPart
          refine (sum_eq_single q (fun q' hq' hne => ite_eq_right fun h => hT ?_)
            fun h => absurd hq h).trans (ite_eq_left hr)
          exact ⟨(q', q), mem_offDiag.mpr ⟨hq', hq, hne⟩, h, hr⟩
        have hH : Hit A := ⟨q, hq, hr⟩
        rw [ite_eq_left hH] at t₄ ⊢
        rw [e₁, abs_le]
        constructor <;> linarith
    · have e₁ : colPart A = 0 := sum_eq_zero fun q hq => ite_eq_right fun h => hH ⟨q, hq, h⟩
      have e₂ : univ.filter (High A) = univ.filter (Rest A) := by
        ext y; simp only [High, mem_filter, mem_univ, true_and, hD, hH, not_false_eq_true, and_self]
      have e₃ := card_signs_full hD
      have e₄ : ((signs A).card : ℝ) = rowPart A + ((univ.filter (High A)).card : ℝ) := by
        rw [e₃, e₂, rowPart_eq]; push_cast; ring
      rw [e₁, e₄, abs_le]
      constructor <;> linarith

/-! ## Bounds on the error terms -/

/-- A crude bound for singular squares. -/
theorem singular_window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
    |δ| ≤ w → (n:ℝ) * δ^2 ≤ T →
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) (fun M => rk M < n) ≤
        23 * ((n:ℝ)+1)^4 * 0.501^n := by
  obtain ⟨w, hw, h⟩ := two_terms_window T
  refine ⟨min w (1/1000), lt_min hw (by norm_num), ?_⟩
  filter_upwards [h] with n h ρ δ hρ hρ' hδ hT
  have hW : Win (1/1000) ρ δ := ⟨hρ, hρ'.trans (min_le_right _ _), hδ.trans (min_le_right _ _)⟩
  have hl := hW.law (by norm_num)
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by norm_num) a).trans (by norm_num)
  have hrow := Law.weight (ι := Fin n) fun _ => hl
  have hlaw := Law.weight (ι := Fin n) fun _ => hrow
  have g₁ := (le_abs_self _).trans
    (h ρ δ hρ (hρ'.trans (min_le_left _ _)) (hδ.trans (min_le_left _ _)) hT).2.2.2
  have g₂ : theta^n ≤ (0.501:ℝ)^n :=
    pow_le_pow_left₀ (lt_trans (by norm_num) theta_gt).le (by linarith [theta_lt]) n
  have g₃ (q : Lab n) (hq : q ∈ Q n 2 ∪ Q n 4) :
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => Rel M (lv q)) ≤ 0.501^n := by
    refine (le_of_eq (mass_forall (fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      fun _ y => dot3 (lv q) y = 0)).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (mass_nonneg hrow.nonneg _)
      (mass_dot3_le hl hc (by norm_num) _ (lv_ne_zero' hq) 0) _
  have g₄ : mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      (Hits (Q n 2 ∪ Q n 4)) ≤ ((Q n 2 ∪ Q n 4).card : ℝ) * (2 * 0.501^n) := by
    refine mass_exists_mem_le_card hlaw.nonneg _ _ fun q hq => ?_
    refine (mass_or_le hlaw.nonneg _ _).trans ?_
    have := mass_flip3 (m := n) (n := n) (entry3 ρ δ) (fun M => Rel M (lv q))
    rw [this]
    linarith [g₃ q hq]
  rw [mass_split _ (Hits (Q n 2 ∪ Q n 4))]
  have g₅ := mass_mono hlaw.nonneg (E := fun M => rk M < n ∧ Hits (Q n 2 ∪ Q n 4) M)
    (F := Hits (Q n 2 ∪ Q n 4)) fun M hM => hM.2
  have hp : (0:ℝ) ≤ 0.501^n := by positivity
  have g₆ := mul_le_mul_of_nonneg_right (card_Q_le n) (show (0:ℝ) ≤ 2 * 0.501^n by positivity)
  have g₇ : (1:ℝ) ≤ ((n:ℝ)+1)^4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have g₈ := mul_le_mul_of_nonneg_right g₇ hp
  linarith

theorem mass_def_le {l : Fin 3 → ℝ} (hl : Law l) :
    mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => l) (fun A => rk A < m) ≤
      mass (weight fun _ : Fin m => weight fun _ : Fin m => l) (fun M => rk M < m) := by
  rw [← mass_dropCol hl (0 : Fin (m+1)) fun M => rk M < m]
  refine mass_mono (Law.weight fun _ => Law.weight fun _ => hl).nonneg fun A hA => ?_
  obtain ⟨z, hz, hr⟩ := rk_lt_rows.mp hA
  exact rk_lt_rows.mpr ⟨z, hz, fun a => hr _⟩

theorem mass_two_le {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c) :
    mass (weight fun _ : Fin m => weight fun _ : Fin n => l) Two ≤
      ((K n).card : ℝ)^2 * (c^2)^m := by
  have hlaw := Law.weight (ι := Fin m) fun _ => Law.weight (ι := Fin n) fun _ => hl
  refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := (c^2)^m) fun p hp => ?_).trans ?_
  · obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.mp hp
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (lv_ne_zero' h₁)
    have hj : lv p.1 j ≠ 0 := hj
    obtain ⟨k, hk⟩ : ∃ k, lv p.1 j * lv p.2 k ≠ lv p.2 j * lv p.1 k := by
      by_contra! h
      refine hne ?_
      rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂ <;>
        exact lv_eq (by norm_num) (by norm_num) h₁ h₂ hj h
    exact mass_same hl hc hc₀ hj hk
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [offDiag_card]
    calc (((K n).card * (K n).card - (K n).card : ℕ) : ℝ) ≤ (((K n).card * (K n).card : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
      _ = _ := by push_cast; ring

theorem mass_hit_le {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c) :
    mass (weight fun _ : Fin m => weight fun _ : Fin n => l) Hit ≤ ((K n).card : ℝ) * c^m := by
  have hrow := Law.weight (ι := Fin n) fun _ => hl
  refine mass_exists_mem_le_card (Law.weight (ι := Fin m) fun _ => hrow).nonneg _ _ fun q hq => ?_
  refine (le_of_eq (mass_forall (fun _ : Fin m => weight fun _ : Fin n => l)
    fun _ y => dot3 (lv q) y = 0)).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (mass_nonneg hrow.nonneg _) (mass_dot3_le hl hc hc₀ _ (lv_ne_zero' hq) 0) _

theorem mean_low {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) :
    (1/2 - 2*w)^(m+1) * mean (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun A => ((univ.filter (Low A)).card : ℝ)) ≤
      mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
        (fun M => rk M + 2 ≤ m+1) := by
  have hl := hW.law (by linarith)
  refine (mean_count hl Low fun A y h => weight_sign_ge hW hw h.2.1).trans
    (mass_mono (Law.weight fun _ => Law.weight fun _ => hl).nonneg fun M hM => ?_)
  have h₁ := rk_ini hM.2.2
  have h₂ := hM.1
  omega

theorem mean_high {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) :
    (1/2 - 2*w)^(m+1) * mean (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ)
      (fun A => ((univ.filter (High A)).card : ℝ)) ≤
      mass (weight fun _ : Fin (m+1) => weight fun _ : Fin (m+1) => entry3 ρ δ)
        (fun M => rk M < m+1 ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) M) := by
  have hl := hW.law (by linarith)
  exact (mean_count hl High fun A y h => weight_sign_ge hW hw h.2.1).trans
    (mass_mono (Law.weight fun _ => Law.weight fun _ => hl).nonneg fun M hM =>
      rest_square hM.1.1 hM.1.2 hM.2)

/-- The mean of the error is the sum of the means. -/
theorem mean_err {l : Fin 3 → ℝ} : mean (weight fun _ : Fin m => weight fun _ : Fin (m+1) => l) err =
    let W := weight fun _ : Fin m => weight fun _ : Fin (m+1) => l
    mean W (fun A => ((univ.filter (Low A)).card : ℝ)) +
    (∑ q ∈ K (m+1), 2^(m+1) * mass W (fun A => Rel A (lv q) ∧ rk A < m)) +
    2 * ((J m).card : ℝ) * mass W (fun A => rk A < m) +
    2 * ((J m).card : ℝ) * mass W Hit +
    (((K (m+1)).card : ℝ) + 1) * 2^(m+1) * mass W Two +
    mean W (fun A => ((univ.filter (High A)).card : ℝ)) := by
  unfold err
  simp only [mean_add, mean_sum, mean_ite]

end FiniteMath.SecondTerm
end
