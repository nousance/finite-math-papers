module

public import Review.DiagonalFixedProof.Close

@[expose] public section

/-! # The deviation on the rank events -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFixed
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open MarginLowRank.Answer (deficiency)
open MarginMatch (av av_mono av_mul av_add av_sum pr_av kinds fill lists words Mat link Matching expected Either Minor)
open MarginMatch (tr)
open MarginGain.Answer (LinkForest Sparse)
open MarginPairs (ind ind_nonneg ind_pos ind_neg DenseEnumeration)
open scoped Classical

/-- The number of matchings of k links between rows. -/
def rowCount {m n : ℕ} (p : ℝ) (k : ℕ) (X : Fin m → Fin n → Bool) : ℝ :=
  1 / ((2 ^ k * k.factorial : ℕ) : ℝ) * #{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ}

section one
variable {m n a c k : ℕ} {p : ℝ}

theorem nk_pos (k : ℕ) : (1 : ℝ) ≤ ((2 ^ k * k.factorial : ℕ) : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)

theorem rowCount_nonneg (X : Fin m → Fin n → Bool) : 0 ≤ rowCount p k X := by unfold rowCount; positivity

theorem rowCount_le (X : Fin m → Fin n → Bool) : rowCount p k X ≤ (m : ℝ) ^ (2 * k) := by
  have h1 : (#{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} : ℝ) ≤ (m : ℝ) ^ (2 * k) := by
    have : #{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} ≤ m ^ (2 * k) := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_embedding_eq]
      refine (Nat.descFactorial_le_pow _ _).trans (le_of_eq ?_)
      simp [mul_comm]
    exact_mod_cast this
  have := nk_pos k
  unfold rowCount
  refine le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ?_) h1
  rw [div_le_one (by linarith)]; exact this

theorem rowCount_eq {X : Fin m → Fin n → Bool} (hX : Regular a c X) (hc : (c : ℝ) = p * m) (room : 2 * k + 4 ≤ m)
    (h : ¬ k + 1 ≤ deficiency X) : rowCount p k X = ind (Matching p k X) := by
  have big : ¬ MarginMatch.cls (link p X) + (k + 1) ≤ Fintype.card (Fin m) := by
    intro h'
    rw [Fintype.card_fin] at h'
    exact h (MarginMatch.cls_deficit hX hc h' (by omega))
  have pos := nk_pos k
  unfold rowCount
  by_cases h2 : Matching p k X
  · have e : #{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} = 2 ^ k * k.factorial :=
      le_antisymm (MarginMatch.mat_few (link p X) big) (MarginMatch.mat_many (link p X) h2)
    rw [ind_pos h2, e]; field_simp
  · have h4 : ({ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} : Finset _) = ∅ :=
      filter_eq_empty_iff.2 fun ρ _ h3 => h2 ⟨ρ, h3⟩
    rw [h4, ind_neg h2]; simp

/-- The mean of the deviation weighted with the number of matchings. -/
theorem row_mean {ε : ℝ} (hX : ∀ ρ : Fin k × Bool ↪ Fin m, |av m n a c (fun X => dev c X a * ind (Mat (link p X) k ρ)) -
          k * ((1 - p) / p) ^ 2 / (2 * n ^ 2) * pr m n a c (fun X => Mat (link p X) k ρ)| ≤
          ε / n ^ 2 * pr m n a c (fun X => Mat (link p X) k ρ)) :
    |av m n a c (fun X => dev c X a * rowCount p k X) - kap k p / n ^ 2 * av m n a c (rowCount p k)| ≤
      ε / n ^ 2 * av m n a c (rowCount p k) := by
  set N : ℝ := ((2 ^ k * k.factorial : ℕ) : ℝ) with hN
  have N0 : 0 < N := by have := nk_pos k; linarith
  have cnt : ∀ X : Fin m → Fin n → Bool, (#{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} : ℝ) =
      ∑ ρ : Fin k × Bool ↪ Fin m, ind (Mat (link p X) k ρ) := by
    intro X; unfold ind; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have e1 : av m n a c (rowCount p k) = 1 / N * ∑ ρ : Fin k × Bool ↪ Fin m, pr m n a c (fun X => Mat (link p X) k ρ) := by
    have : ∀ F : (Fin m → Fin n → Bool) → Prop, pr m n a c F = av m n a c fun X => ind (F X) := fun F => pr_av F
    simp only [this]
    rw [← av_sum, ← av_mul]
    congr 1; funext X; rw [rowCount, cnt]
  have e2 : av m n a c (fun X => dev c X a * rowCount p k X) =
      1 / N * ∑ ρ : Fin k × Bool ↪ Fin m, av m n a c (fun X => dev c X a * ind (Mat (link p X) k ρ)) := by
    rw [← av_sum, ← av_mul]
    congr 1; funext X; rw [rowCount, cnt, ← mul_sum]; ring
  have e3 : k * ((1 - p) / p) ^ 2 / (2 * (n : ℝ) ^ 2) = kap k p / n ^ 2 := by unfold kap; field_simp
  rw [e3] at hX
  rw [e1, e2]
  have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ (_ : ρ ∈ univ) => hX ρ)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at this
  set P := ∑ ρ : Fin k × Bool ↪ Fin m, pr m n a c (fun X => Mat (link p X) k ρ)
  set Q := ∑ ρ : Fin k × Bool ↪ Fin m, av m n a c (fun X => dev c X a * ind (Mat (link p X) k ρ))
  have e4 : 1 / N * Q - kap k p / n ^ 2 * (1 / N * P) = 1 / N * (Q - kap k p / n ^ 2 * P) := by ring
  rw [e4, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 1 / N * (ε / n ^ 2 * P) := by gcongr
    _ = _ := by ring

end one

/-! ## Transposition -/

section turn
variable {n a : ℕ}

theorem inj_perm (X : Fin n → Fin n → Bool) : inj X = #{σ : Equiv.Perm (Fin n) | ∀ i, X i (σ i) = true} := by
  symm
  refine card_nbij (fun σ => ⇑σ) ?_ ?_ ?_
  · intro σ hσ; exact mem_filter.2 ⟨mem_univ _, σ.injective, (mem_filter.1 hσ).2⟩
  · intro σ _ τ _ h; exact Equiv.ext (congrFun h)
  · intro f hf
    obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 hf)).2
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 h1), mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2⟩), rfl⟩

theorem R_tr (X : Fin n → Fin n → Bool) : R a (tr X) = R a X := by
  have : inj (tr X) = inj X := by
    rw [inj_perm, inj_perm]
    refine card_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹) ?_ ?_ (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
    · intro σ hσ
      refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
      have h : X (σ (σ⁻¹ i)) (σ⁻¹ i) = true := (mem_filter.1 hσ).2 (σ⁻¹ i)
      have e : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
      rw [e] at h; exact h
    · intro σ hσ
      refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
      have h : X (σ⁻¹ i) (σ (σ⁻¹ i)) = true := (mem_filter.1 hσ).2 (σ⁻¹ i)
      have e : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
      rw [e] at h; exact h
  rw [R, R, this]

theorem av_tr (f : (Fin n → Fin n → Bool) → ℝ) : av n n a a (fun X => f (tr X)) = av n n a a f := by
  rw [av_def, av_def]
  congr 1
  refine sum_bij' (fun X _ => tr X) (fun X _ => tr X) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro X hX; exact mem_filter.2 ⟨mem_univ _, MarginMatch.tr_reg (mem_filter.1 hX).2⟩
  · intro X hX; exact mem_filter.2 ⟨mem_univ _, MarginMatch.tr_reg (mem_filter.1 hX).2⟩

end turn

/-- One of the two rank events. -/
def RankEvent {m n : ℕ} (k : ℕ) (E F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  (F = fun X => deficiency X = k ∧ E X) ∨ (F = fun X => k ≤ deficiency X ∧ E X)

theorem RankEvent.low {m n k : ℕ} {E F : (Fin m → Fin n → Bool) → Prop} (h : RankEvent k E F) {X} (hX : F X) :
    k ≤ deficiency X ∧ E X := by
  rcases h with rfl | rfl
  · exact ⟨hX.1.ge, hX.2⟩
  · exact hX

theorem RankEvent.high {m n k : ℕ} {E F : (Fin m → Fin n → Bool) → Prop} (h : RankEvent k E F) {X} (d : deficiency X = k) (e : E X) :
    F X := by
  rcases h with rfl | rfl
  · exact ⟨d, e⟩
  · exact ⟨d.ge, e⟩

theorem RankEvent.lead {m n k a c : ℕ} {E F M : (Fin m → Fin n → Bool) → Prop} (h : RankEvent k E F) {A : ℝ} (A0 : 0 < A)
    (l : MarginMatch.Leads (1 / 2) A m n a c k E M) : A / 2 ≤ pr m n a c F := by
  have key : ∀ x : ℝ, |x / A - 1| ≤ 1 / 2 → A / 2 ≤ x := by
    intro x hx
    have := (abs_le.1 hx).1
    have : 1 / 2 ≤ x / A := by linarith
    rw [le_div_iff₀ A0] at this; linarith
  rcases h with rfl | rfl
  · exact key _ l.2.1
  · exact key _ l.1

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

/-- The conclusion: the deviation on F has mean k a^2 / (2 n^2) + o(n^(-2)). -/
def Good (ε : ℝ) (m n a c k : ℕ) (p : ℝ) (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  0 < pr m n a c F ∧ |av m n a c (fun X => dev c X a * ind (F X)) - kap k p / n ^ 2 * pr m n a c F| ≤ ε / n ^ 2 * pr m n a c F

theorem exp_weaken {θ θ' : ℝ} (h : θ' ≤ θ) (n : ℕ) : Real.exp (-(θ * n)) ≤ Real.exp (-(θ' * n)) :=
  Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                        nlinarith)

theorem rectangle (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {L η ε : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m < n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ F, RankEvent k (fun _ => True) F → Good ε m n a c k p F := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun m n _ _ _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨θ₁, n₁, θ₁0, h1⟩ := tail_exp k hL hη hη1
  obtain ⟨θ₂, θ₂0, n₂, h2⟩ := MarginGain.Answer.rectangle hL hη hk
  obtain ⟨C, C0, n₃, h3⟩ := MarginMatch.overlap cgm hk hL hη
  obtain ⟨κ, κ0, low⟩ := MarginMatch.expected_low k hL
  obtain ⟨n₄, h4⟩ := MarginMatch.rectangle cgm hL hη (show (0 : ℝ) < 1 / 2 by norm_num) hk
  obtain ⟨n₅, h5⟩ := one_matching cgm gr k hL hη (show 0 < ε / 4 by positivity)
  obtain ⟨n₆, h6⟩ := close_up (θ := min θ₁ θ₂) (D := 2) (C₂ := C) (c₃ := κ / 2) hw hk hL hη hε (lt_min θ₁0 θ₂0) two_pos C0 (by positivity)
  obtain ⟨n₇, h7⟩ := MarginMatch.large hL (4 * k + 4)
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + 1, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc F hF
  have m4 : 4 * k + 4 ≤ m := by
    have := (h7 n (by omega)).trans hm; exact_mod_cast this
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have mk1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 * k) := one_le_pow₀ m1
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have A1 := low m n a p (by omega) an (by omega) hm
  have A0 : 0 < expected k m n a p := lt_of_lt_of_le (by positivity) A1
  refine h6 m n (by omega) hm hmn.le p p1 p2 a c ha hc (rowCount p k) F
    (fun X => k + 1 ≤ deficiency X ∨ (k ≤ deficiency X ∧ ¬ LinkForest p k X)) (fun X => LinkForest p k X ∧ ¬ Matching p k X)
    ?_ (row_mean fun ρ => h5 m n (by omega) hm hmn.le p p1 p2 a c ha hc ρ) ?_ ?_ ?_
  · intro X hX
    have r0 := rowCount_nonneg (p := p) (k := k) X
    have r1 := rowCount_le (p := p) (k := k) X
    have i0 := ind_nonneg (F X)
    have i1 := ind_le_one (F X)
    by_cases h : k + 1 ≤ deficiency X ∨ (k ≤ deficiency X ∧ ¬ LinkForest p k X)
    · rw [ind_pos h, mul_one, abs_le]
      have := ind_nonneg (LinkForest p k X ∧ ¬ Matching p k X)
      constructor <;> linarith
    · rw [ind_neg h, mul_zero, zero_add]
      push Not at h
      rw [rowCount_eq hX hc (by omega) (by omega)]
      by_cases mt : Matching p k X
      · have d1 := MarginMatch.matching_deficit hX hc (by omega) mt
        have d1 : k ≤ deficiency X := d1
        rw [ind_pos mt, ind_pos (hF.high (le_antisymm (by omega) d1) trivial), sub_self, abs_zero]; exact ind_nonneg _
      · rw [ind_neg mt, sub_zero, abs_of_nonneg i0]
        by_cases f : F X
        · have := hF.low f
          rw [ind_pos (show LinkForest p k X ∧ ¬ Matching p k X from ⟨h.2 this.1, mt⟩)]; exact i1
        · rw [ind_neg f]; exact ind_nonneg _
  · have a1 := h1 m n (by omega) hm hmn.le p p1 p2 a c ha hc
    have a2 := (h2 m n (by omega) hm hmn p p1 p2 a c ha hc).trans (gain_exp k hη p1 p2 ha)
    have a3 := MarginMatch.pr_or (m := m) (n := n) (a := a) (c := c)
      (E := fun X => k + 1 ≤ deficiency X ∨ (k ≤ deficiency X ∧ ¬ LinkForest p k X)) (fun X _ h => h)
    have w1 := exp_weaken (min_le_left θ₁ θ₂) n
    have w2 := exp_weaken (min_le_right θ₁ θ₂) n
    set x := Real.exp (-(min θ₁ θ₂ * n))
    have x0 : 0 < x := Real.exp_pos _
    refine a3.trans ((add_le_add a1 a2).trans ?_)
    rw [← add_div, mul_div_assoc']
    gcongr
    nlinarith
  · refine (h3 m n (by omega) (by omega) hm hmn.le p p1 p2 a c ha hc).trans (le_of_eq (by ring))
  · refine le_trans ?_ (hF.lead A0 (h4 m n (by omega) hm hmn p p1 p2 a c ha hc))
    calc _ = κ * (m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k / 2 := by ring
      _ ≤ _ := by gcongr

theorem square (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {η τ ε : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ1 : τ < η * (1 - η)) (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (E : ∀ n : ℕ, ℝ → (Fin n → Fin n → Bool) → Prop) (n₀₀ : ℕ)
    (hE : ∀ n : ℕ, n₀₀ ≤ n → ∀ (p : ℝ) (a : ℕ), (a : ℝ) = p * n → ∀ X : Fin n → Fin n → Bool, Regular a a X →
      deficiency X = k → (Either p k X → E n p X) ∧ (k = 1 → E n p X → Sparse τ p X)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ F, RankEvent k (E n p) F → Good ε n n a a k p F := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨θ₁, n₁, θ₁0, h1⟩ := tail_exp k one_pos hη hη1
  obtain ⟨θ₂, θ₂0, n₂, h2⟩ := MarginGain.Answer.square hη hτ hτ1 hτ2 hk
  obtain ⟨C, C0, n₃, h3⟩ := MarginMatch.overlap cgm hk one_pos hη
  obtain ⟨κ, κ0, low⟩ := MarginMatch.expected_low k one_pos
  obtain ⟨n₄, h4⟩ := MarginMatch.square cgm hη hτ hτ1 hτ2 (show (0 : ℝ) < 1 / 2 by norm_num) hk E n₀₀ hE
  obtain ⟨n₅, h5⟩ := one_matching cgm gr k one_pos hη (show 0 < ε / 4 by positivity)
  obtain ⟨θ₃, n₈, θ₃0, h8⟩ := both_exp cgm hk hη hη1
  set lm := Real.exp 1 + Real.exp 1 with hlm
  have lm0 : 0 < lm := by positivity
  obtain ⟨n₆, h6⟩ := close_up (θ := min θ₁ (min θ₂ θ₃)) (D := 2 + lm ^ k) (C₂ := C + C) (c₃ := κ) hw hk one_pos hη hε
    (lt_min θ₁0 (lt_min θ₂0 θ₃0)) (by positivity) (by positivity) κ0
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₈ + n₀₀ + 4 * k + 4, ?_⟩
  intro n hn p p1 p2 a ha F hF
  have m1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hm : 1 * (n : ℝ) ≤ n := by rw [one_mul]
  have mk1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * k) := one_le_pow₀ m1
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have A1 := low n n a p (by omega) an (by omega) hm
  have A0 : 0 < expected k n n a p := lt_of_lt_of_le (by positivity) A1
  have up : expected k n n a p ≤ lm ^ k * ((n : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k) := by
    unfold expected
    have l0 : 0 ≤ MarginMatch.lam p n n := by unfold MarginMatch.lam; positivity
    have l1 : MarginMatch.lam p n n ≤ lm := by
      have : (n : ℝ) / n = 1 := by field_simp
      unfold MarginMatch.lam; rw [this]
      have a1 : Real.exp (-1) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
      split_ifs
      · linarith
      · linarith [Real.exp_pos 1]
    have d1 : (n.descFactorial (2 * k) : ℝ) ≤ (n : ℝ) ^ (2 * k) := by exact_mod_cast Nat.descFactorial_le_pow _ _
    have f1 : (1 : ℝ) ≤ 2 ^ k * k.factorial := by have := nk_pos k; push_cast at this; exact this
    calc _ ≤ (n : ℝ) ^ (2 * k) / (1 * (n.choose a : ℝ) ^ k) * lm ^ k := by gcongr
      _ = _ := by ring
  have dt : ∀ X : Fin n → Fin n → Bool, dev a (tr X) a = dev a X a := fun X => by rw [dev, dev, R_tr]
  have rm := row_mean fun ρ => h5 n n (by omega) hm le_rfl p p1 p2 a a ha ha ρ
  refine h6 n n (by omega) hm le_rfl p p1 p2 a a ha ha (fun X => rowCount p k X + rowCount p k (tr X)) F
    (fun X => k + 1 ≤ deficiency X ∨ (deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) ∨
      (Matching p k X ∧ Matching p k (tr X)))
    (fun X => (LinkForest p k X ∧ ¬ Matching p k X) ∨ (LinkForest p k (tr X) ∧ ¬ Matching p k (tr X))) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    have r0 := rowCount_nonneg (p := p) (k := k) X
    have r1 := rowCount_le (p := p) (k := k) X
    have r0' := rowCount_nonneg (p := p) (k := k) (tr X)
    have r1' := rowCount_le (p := p) (k := k) (tr X)
    have i0 := ind_nonneg (F X)
    have i1 := ind_le_one (F X)
    by_cases h : k + 1 ≤ deficiency X ∨ (deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) ∨
      (Matching p k X ∧ Matching p k (tr X))
    · rw [ind_pos h, mul_one, abs_le]
      have := ind_nonneg ((LinkForest p k X ∧ ¬ Matching p k X) ∨ (LinkForest p k (tr X) ∧ ¬ Matching p k (tr X)))
      constructor <;> linarith
    · rw [ind_neg h, mul_zero, zero_add]
      push Not at h
      obtain ⟨hd, hx, hb⟩ := h
      have dtr : deficiency (tr X) = deficiency X := MarginMatch.tr_deficiency X
      rw [rowCount_eq hX ha (by omega) (by omega), rowCount_eq (MarginMatch.tr_reg hX) ha (by omega) (by rw [dtr]; omega)]
      by_cases mt : Matching p k X
      · have d1 : k ≤ deficiency X := MarginMatch.matching_deficit hX ha (by omega) mt
        have d2 : deficiency X = k := le_antisymm (by omega) d1
        rw [ind_pos mt, ind_neg (hb mt), ind_pos (hF.high d2 ((hE n (by omega) p a ha X hX d2).1 (Or.inl mt))), add_zero, sub_self, abs_zero]
        exact ind_nonneg _
      by_cases mt' : Matching p k (tr X)
      · have d1 : k ≤ deficiency (tr X) := MarginMatch.matching_deficit (MarginMatch.tr_reg hX) ha (by omega) mt'
        have d2 : deficiency X = k := le_antisymm (by omega) (by rw [← dtr]; exact d1)
        rw [ind_neg mt, ind_pos mt', ind_pos (hF.high d2 ((hE n (by omega) p a ha X hX d2).1 (Or.inr mt'))), zero_add, sub_self, abs_zero]
        exact ind_nonneg _
      · rw [ind_neg mt, ind_neg mt', add_zero, sub_zero, abs_of_nonneg i0]
        by_cases f : F X
        · obtain ⟨f1, f2⟩ := hF.low f
          have d2 : deficiency X = k := le_antisymm (by omega) f1
          have q : (LinkForest p k X ∧ ¬ Matching p k X) ∨ (LinkForest p k (tr X) ∧ ¬ Matching p k (tr X)) := by
            by_cases l1 : LinkForest p k X
            · exact Or.inl ⟨l1, mt⟩
            · exact Or.inr ⟨hx d2 (fun k1 => (hE n (by omega) p a ha X hX d2).2 k1 f2) l1, mt'⟩
          rw [ind_pos q]; exact i1
        · rw [ind_neg f]; exact ind_nonneg _
  · have e1 : av n n a a (fun X => rowCount p k X + rowCount p k (tr X)) = av n n a a (rowCount p k) + av n n a a (rowCount p k) := by
      rw [av_add, av_tr]
    have e2 : av n n a a (fun X => dev a X a * (rowCount p k X + rowCount p k (tr X))) =
        av n n a a (fun X => dev a X a * rowCount p k X) + av n n a a (fun X => dev a X a * rowCount p k X) := by
      have : (fun X : Fin n → Fin n → Bool => dev a X a * (rowCount p k X + rowCount p k (tr X))) =
          fun X => dev a X a * rowCount p k X + (fun Y => dev a Y a * rowCount p k Y) (tr X) := by
        funext X; simp only [dt]; ring
      rw [this, av_add, av_tr (fun Y => dev a Y a * rowCount p k Y)]
    rw [e1, e2]
    rw [abs_le] at rm ⊢
    constructor <;> linarith [rm.1, rm.2]
  · have a1 := h1 n n (by omega) hm le_rfl p p1 p2 a a ha ha
    have a2 : pr n n a a (fun X => deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) ≤
        Real.exp (-(θ₂ * n)) / (n.choose a : ℝ) ^ k := (h2 n (by omega) p p1 p2 a ha).trans (gain_exp k hη p1 p2 ha)
    have a4 := h8 n (by omega) p p1 p2 a ha
    have a3 := MarginMatch.pr_or (m := n) (n := n) (a := a) (c := a)
      (E := fun X => k + 1 ≤ deficiency X ∨ (deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) ∨
      (Matching p k X ∧ Matching p k (tr X))) (fun X _ h => h)
    have a5 := MarginMatch.pr_or (m := n) (n := n) (a := a) (c := a)
      (E := fun X => (deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) ∨
      (Matching p k X ∧ Matching p k (tr X))) (fun X _ h => h)
    have w1 := exp_weaken (min_le_left θ₁ (min θ₂ θ₃)) n
    have w2 := exp_weaken ((min_le_right θ₁ (min θ₂ θ₃)).trans (min_le_left θ₂ θ₃)) n
    have w3 := exp_weaken ((min_le_right θ₁ (min θ₂ θ₃)).trans (min_le_right θ₂ θ₃)) n
    set x := Real.exp (-(min θ₁ (min θ₂ θ₃) * n))
    have x0 : 0 < x := Real.exp_pos _
    set U := (n : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k with hU
    have u1 : ∀ y : ℝ, y ≤ x → y / (n.choose a : ℝ) ^ k ≤ x * U := by
      intro y hy
      calc y / (n.choose a : ℝ) ^ k ≤ x / (n.choose a : ℝ) ^ k := by gcongr
        _ ≤ x * (n : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k := by gcongr; exact le_mul_of_one_le_right x0.le mk1
        _ = _ := by rw [hU]; ring
    have b1 := a1.trans (u1 _ w1)
    have b2 := a2.trans (u1 _ w2)
    have b4 : pr n n a a (fun X => Matching p k X ∧ Matching p k (tr X)) ≤ x * (lm ^ k * U) := by
      refine le_trans a4 ?_
      gcongr
    have a3' : pr n n a a (fun X => k + 1 ≤ deficiency X ∨ (deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) ∨
      (Matching p k X ∧ Matching p k (tr X))) ≤ pr n n a a (fun X => k + 1 ≤ deficiency X) +
        (pr n n a a (fun X => deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (tr X)) +
          pr n n a a (fun X => Matching p k X ∧ Matching p k (tr X))) := a3.trans (add_le_add le_rfl a5)
    refine a3'.trans ((add_le_add b1 (add_le_add b2 b4)).trans (le_of_eq ?_))
    ring
  · have c1 := h3 n n (by omega) (by omega) hm le_rfl p p1 p2 a a ha ha
    have c2 : pr n n a a (fun X => LinkForest p k (tr X) ∧ ¬ Matching p k (tr X)) = pr n n a a (fun X => LinkForest p k X ∧ ¬ Matching p k X) :=
      MarginMatch.pr_tr fun X => LinkForest p k X ∧ ¬ Matching p k X
    have c3 := MarginMatch.pr_or (m := n) (n := n) (a := a) (c := a)
      (E := fun X => (LinkForest p k X ∧ ¬ Matching p k X) ∨ (LinkForest p k (tr X) ∧ ¬ Matching p k (tr X))) (fun X _ h => h)
    have c1' : pr n n a a (fun X => LinkForest p k X ∧ ¬ Matching p k X) ≤ C * (n : ℝ) ^ (2 * k - 1) / (n.choose a : ℝ) ^ k := c1
    have c4 := c3.trans (add_le_add c1' (le_trans (le_of_eq c2) c1'))
    refine le_trans c4 (le_of_eq ?_)
    rw [mul_div_assoc]; ring
  · refine le_trans ?_ (hF.lead (by positivity) (h4 n (by omega) p p1 p2 a ha))
    calc _ = κ * (n : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k := by ring
      _ ≤ expected k n n a p := A1
      _ = _ := by ring

end DiagonalFixed
