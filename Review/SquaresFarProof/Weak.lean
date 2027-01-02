module

public import Review.SquaresFarProof.End
public import Review.SquaresMainProof.Final

@[expose] public section

/-! # From the core to the theorem, with the error at the endpoints -/

noncomputable section
namespace SquaresFar
open Finset MarginCost MarginLowRank MarginGood MarginGain Module SquaresCt MarginMatch
open scoped Classical

lemma RR_facts (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ RR n ∧ RR n ≤ n := by
  refine ⟨max 3 ⌈K ^ 2⌉₊, fun n hn => ?_⟩
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have n0 : (0 : ℝ) < n := by linarith
  have hK : K ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have l1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]; linarith [Real.exp_one_lt_d9]
  have ln : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos n0]
  unfold RR
  constructor
  · apply Real.le_sqrt_of_sq_le
    calc _ ≤ (n : ℝ) := hK
      _ ≤ _ := le_mul_of_one_le_right n0.le l1
  · rw [Real.sqrt_le_left n0.le]
    nlinarith

lemma gain_weak {η e c : ℝ} (hη : 0 < η) (he : 0 < e) (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    Real.exp (-(n * Real.binEntropy p) - c * RR n) ≤ e * expected 1 n n a p := by
  obtain ⟨n₁, H1⟩ := RR_facts (2 * Real.exp 1 / (c * e))
  refine ⟨max n₁ 2, fun n hn p p1 p2 a ha => ?_⟩
  obtain ⟨r1, -⟩ := H1 n (by omega)
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p3.le
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have bX : Real.exp (-(n * Real.binEntropy p)) ≤ 1 / n.choose a := by
    rw [le_div_iff₀ b0, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact MarginLower.choose_le_exp p0 p3 ha
  have E : expected 1 n n a p = lead n a / 2 := by rw [lead_eq (by omega) ha]; ring
  have L : Real.exp (-1) * Real.exp (-(n * Real.binEntropy p)) ≤ lead n a := by
    unfold lead
    have e1 : (1 : ℝ) ≤ n * (n - 1) := by nlinarith
    have e2 : Real.exp (-1) ≤ Real.exp (-1) + if 2 * a = n then Real.exp 1 else 0 := by
      split_ifs
      · linarith [Real.exp_pos 1]
      · linarith
    calc _ ≤ Real.exp (-1) * (1 / n.choose a) := by gcongr
      _ = 1 / n.choose a * Real.exp (-1) := by ring
      _ ≤ _ := by gcongr
  have small : Real.exp (-(c * RR n)) ≤ e / 2 * Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)] at r1
    have a1 : 2 * Real.exp 1 / e ≤ Real.exp (c * RR n) := by
      rw [div_le_iff₀ he]
      have := Real.add_one_le_exp (c * RR n)
      nlinarith
    rw [Real.exp_neg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) a1
    field_simp
  rw [E, sub_eq_add_neg, Real.exp_add]
  calc _ ≤ Real.exp (-(n * Real.binEntropy p)) * (e / 2 * Real.exp (-1)) := by gcongr
    _ = e / 2 * (Real.exp (-1) * Real.exp (-(n * Real.binEntropy p))) := by ring
    _ ≤ e / 2 * lead n a := by gcongr
    _ = _ := by ring

/-- The bound without a link when the bound for the core is weaker. -/
theorem no_link_weak {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {c₁ : ℝ} (c1 : 0 < c₁) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c₁ * RR n) →
        prob n a (fun X => 1 ≤ defi X ∧ ¬ HasLink X) ≤ Real.exp (-(n * Real.binEntropy p) - c * RR n) := by
  obtain ⟨c₂, c2, n₂, H2⟩ := two_rare hη hη1
  obtain ⟨c₃, c3, n₃, H3⟩ := minor_rare hη hη1
  obtain ⟨c, hc⟩ : ∃ x, x = min c₁ (min c₂ c₃) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨n₄, H4⟩ := RR_facts (6 / c)
  refine ⟨c / 2, by positivity, max n₂ (max n₃ n₄), fun n hn p p1 p2 a ha hC => ?_⟩
  obtain ⟨r1, r2⟩ := H4 n (by omega)
  have b2 := H2 n (by omega) p p1 p2 a ha
  have b3 := H3 n (by omega) p p1 p2 a ha
  have un : prob n a (fun X => 1 ≤ defi X ∧ ¬ HasLink X) ≤ prob n a (Core p) + (prob n a (fun X => 2 ≤ defi X) + prob n a (fun X => defi X = 1 ∧ Minor p X ∧ ¬ HasLink X)) := by
    refine (pr_or (F := Core p) (G := fun X => 2 ≤ defi X ∨ (defi X = 1 ∧ Minor p X ∧ ¬ HasLink X)) fun X _ h => ?_).trans (add_le_add le_rfl (pr_or fun X _ h => h))
    by_cases d : 2 ≤ defi X
    · exact Or.inr (Or.inl d)
    have d1 : defi X = 1 := by have := h.1; omega
    by_cases m : Minor p X
    · exact Or.inr (Or.inr ⟨d1, m, h.2⟩)
    · exact Or.inl ⟨d1, m⟩
  obtain ⟨K, hK⟩ : ∃ x, x = -(n * Real.binEntropy p) := ⟨_, rfl⟩
  rw [← hK] at b2 b3 hC ⊢
  have w : ∀ c', c ≤ c' → Real.exp (K - c' * n) ≤ Real.exp (K - c * RR n) := by
    intro c' h
    have : c * RR n ≤ c' * n := mul_le_mul h r2 (Real.sqrt_nonneg _) (c0.le.trans h)
    apply Real.exp_le_exp.2; linarith
  have w1 : Real.exp (K - c₁ * RR n) ≤ Real.exp (K - c * RR n) := by
    have h : c ≤ c₁ := by rw [hc]; exact min_le_left _ _
    have : 0 ≤ RR n := Real.sqrt_nonneg _
    gcongr
  have w2 := w c₂ (by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _))
  have w3 := w c₃ (by rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _))
  have three : (3 : ℝ) ≤ Real.exp (c / 2 * RR n) := by
    have := r1
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * RR n)]
  calc _ ≤ 3 * Real.exp (K - c * RR n) := by linarith
    _ ≤ Real.exp (c / 2 * RR n) * Real.exp (K - c * RR n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The equivalent when the bound for the core is weaker. -/
theorem answer_weak (cgm : MarginPairs.DenseEnumeration) {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) {c₁ : ℝ} (c1 : 0 < c₁) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c₁ * RR n) →
        |prob n a (fun X => 1 ≤ defi X) / lead n a - 1| ≤ δ ∧ |prob n a (fun X => defi X = 1) / lead n a - 1| ≤ δ := by
  obtain ⟨n₁, H1⟩ := square_minor cgm hη (show 0 < δ / 2 by positivity)
  obtain ⟨c₂, c2, n₂, H2⟩ := two_rare hη hη1
  obtain ⟨n₃, H3⟩ := gain_weak hη (show 0 < δ / 4 by positivity) c1
  obtain ⟨n₄, H4⟩ := gain_small 1 one_pos hη (show 0 < δ / 4 by positivity) c2
  obtain ⟨n₅, H5⟩ := facts cgm (le_refl 1) one_pos hη hη1 one_pos
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ 1)))), fun n hn p p1 p2 a ha hC => ?_⟩
  obtain ⟨l1, l2, -, -⟩ := H1 n (by omega) p p1 p2 a ha
  have b2 := H2 n (by omega) p p1 p2 a ha
  have g3 := H3 n (by omega) p p1 p2 a ha
  have g4 := H4 n n (by omega) (by rw [one_mul]) p p1 p2 a ha
  obtain ⟨-, A0, -⟩ := H5 n n (by omega) (by rw [one_mul]) le_rfl p p1 p2 a a ha ha
  rw [Nat.cast_one, one_mul] at g4
  rw [lead_eq (by omega) ha]
  obtain ⟨A, hA⟩ : ∃ A, A = expected 1 n n a p := ⟨_, rfl⟩
  rw [← hA] at l1 l2 g3 g4 A0 ⊢
  have AA : 0 < 2 * A := by linarith
  have near : ∀ x y : ℝ, |x / (2 * A) - 1| ≤ δ / 2 → x ≤ y → y ≤ x + δ / 2 * A → |y / (2 * A) - 1| ≤ δ := by
    intro x y h h1 h2
    rw [abs_le] at h ⊢
    have e1 : x / (2 * A) ≤ y / (2 * A) := by gcongr
    have e2 : y / (2 * A) ≤ x / (2 * A) + δ / 4 := by
      rw [div_add' _ _ _ AA.ne']; gcongr; linarith
    constructor <;> linarith
  constructor
  · refine near _ _ l1 (MarginPairs.pr_mono fun X _ h => h.1) ?_
    have : prob n a (fun X => 1 ≤ defi X) ≤ prob n a (fun X => 1 ≤ defi X ∧ Minor p X) + (prob n a (Core p) + prob n a (fun X => 2 ≤ defi X)) := by
      refine (pr_or (F := fun X => 1 ≤ defi X ∧ Minor p X) (G := fun X => Core p X ∨ 2 ≤ defi X) fun X _ h => ?_).trans (add_le_add le_rfl (pr_or fun X _ h => h))
      by_cases m : Minor p X
      · exact Or.inl ⟨h, m⟩
      by_cases d : 2 ≤ defi X
      · exact Or.inr (Or.inr d)
      · exact Or.inr (Or.inl ⟨by have := h; omega, m⟩)
    have e : prob n a (fun X => 1 ≤ defi X ∧ Minor p X) = MarginLowRank.Answer.pr n n a a (fun X => 1 ≤ MarginLowRank.Answer.deficiency X ∧ Minor p X) := rfl
    linarith
  · refine near _ _ l2 (MarginPairs.pr_mono fun X _ h => h.1) ?_
    have : prob n a (fun X => defi X = 1) ≤ prob n a (fun X => defi X = 1 ∧ Minor p X) + prob n a (Core p) := by
      refine pr_or fun X _ h => ?_
      by_cases m : Minor p X
      · exact Or.inl ⟨h, m⟩
      · exact Or.inr ⟨h, m⟩
    have e : prob n a (fun X => defi X = 1 ∧ Minor p X) = MarginLowRank.Answer.pr n n a a (fun X => MarginLowRank.Answer.deficiency X = 1 ∧ Minor p X) := rfl
    have : 0 ≤ δ * A := by positivity
    linarith


/-- The range of the theorem. -/
def Window (η t : ℝ) (n : ℕ) (p : ℝ) : Prop := η ≤ p ∧ p ≤ 1 - η ∧ Real.binEntropy p - mu p ≤ t * (p * (1 - p)) * Real.log 3 * RR n / n

lemma end_core' {η t : ℝ} (hη : 0 < η) (t0 : 0 < t) (t1 : t < 2 * Real.sqrt 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, Window η t n p → ∀ a : ℕ, (a : ℝ) = p * n → prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * RR n) := by
  by_cases h : η ≤ 1 / 2
  · obtain ⟨c, c0, n₀, H⟩ := end_core hη h t0 t1
    exact ⟨c, c0, n₀, fun n hn p hp a ha => H n hn p hp.1 hp.2.1 hp.2.2 a ha⟩
  · exact ⟨1, one_pos, 0, fun n _ p hp => by obtain ⟨h1, h2, -⟩ := hp; exact absurd (by linarith : η ≤ 1 / 2) h⟩

theorem end_no_link {η t : ℝ} (hη : 0 < η) (t0 : 0 < t) (t1 : t < 2 * Real.sqrt 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, Window η t n p → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => 1 ≤ defi X ∧ ¬ HasLink X) ≤ Real.exp (-(n * Real.binEntropy p) - c * RR n) := by
  by_cases h : η ≤ 1 / 2
  · obtain ⟨c₁, c1, n₁, H1⟩ := end_core' hη t0 t1
    obtain ⟨c, c0, n₂, H2⟩ := no_link_weak hη h c1
    exact ⟨c, c0, max n₁ n₂, fun n hn p hp a ha => H2 n (by omega) p hp.1 hp.2.1 a ha (H1 n (by omega) p hp a ha)⟩
  · exact ⟨1, one_pos, 0, fun n _ p hp => by obtain ⟨h1, h2, -⟩ := hp; exact absurd (by linarith : η ≤ 1 / 2) h⟩

theorem end_answer (cgm : MarginPairs.DenseEnumeration) {η t δ : ℝ} (hη : 0 < η) (t0 : 0 < t) (t1 : t < 2 * Real.sqrt 2) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, Window η t n p → ∀ a : ℕ, (a : ℝ) = p * n →
      |prob n a (fun X => 1 ≤ defi X) / lead n a - 1| ≤ δ ∧ |prob n a (fun X => defi X = 1) / lead n a - 1| ≤ δ := by
  by_cases h : η ≤ 1 / 2
  · obtain ⟨c₁, c1, n₁, H1⟩ := end_core' hη t0 t1
    obtain ⟨n₂, H2⟩ := answer_weak cgm hη h hδ c1
    exact ⟨max n₁ n₂, fun n hn p hp a ha => H2 n (by omega) p hp.1 hp.2.1 a ha (H1 n (by omega) p hp a ha)⟩
  · exact ⟨0, fun n _ p hp => by obtain ⟨h1, h2, -⟩ := hp; exact absurd (by linarith : η ≤ 1 / 2) h⟩

end SquaresFar
