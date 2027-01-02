module

public import Review.SquaresCountProof.ListAnswer
public import Review.MarginEntropyProof.Rate

@[expose] public section

/-! # What remains when the core is negligible -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

lemma sqrt_small {κ : ℝ} (hκ : 0 < κ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Real.sqrt n ≤ κ * n := by
  refine ⟨⌈(1 / κ) ^ 2⌉₊, fun n hn => ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : ((1 / κ) ^ 2 : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have r : 1 / κ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le this
  have s := Real.mul_self_sqrt n0
  have r' : 1 ≤ κ * Real.sqrt n := by rw [div_le_iff₀ hκ] at r; linarith
  calc Real.sqrt n ≤ κ * Real.sqrt n * Real.sqrt n := le_mul_of_one_le_left (Real.sqrt_nonneg _) r'
    _ = κ * n := by rw [mul_assoc, s]

/-- Deficiency two is negligible. -/
theorem two_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => 2 ≤ defi X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c₁, c1, n₁, H⟩ := MarginLower.rate_small hη hη1 (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨n₂, h2⟩ := large c1 2
  obtain ⟨n₃, h3⟩ := MarginEntropy.central_crude hη
  obtain ⟨n₄, h4⟩ := sqrt_small (show 0 < η / 24 by positivity)
  obtain ⟨n₅, h5⟩ := large hη 12
  refine ⟨η / 4, by positivity, max n₁ (max n₂ (max n₃ (max n₄ (max n₅ 1)))), fun n hn p p1 p2 a ha => ?_⟩
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have nr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p3.le
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have h := H n n (by omega) le_rfl p p1 p2 a a ha ha 2 (by norm_num) (by exact_mod_cast h2 n (by omega))
  refine h.trans ?_
  rw [Real.rpow_def_of_pos b0]
  apply Real.exp_le_exp.2
  have c := h3 n a (by omega) (by omega) p p1 p2 ha
  rw [MarginEntropy.central_eq p0 p3 (by omega) an ha] at c
  have lb : n * Real.binEntropy p - (1 + 2 * Real.sqrt n) ≤ Real.log (n.choose a) := by
    rw [Real.le_log_iff_exp_le b0]
    calc _ = Real.exp (-(1 + 2 * Real.sqrt n)) * Real.exp (n * Real.binEntropy p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ n.choose a * Real.exp (-(n * Real.binEntropy p)) * Real.exp (n * Real.binEntropy p) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp
  have hH : η * n ≤ n * Real.binEntropy p := by
    rw [mul_comm]; gcongr; exact entropy_lower hη p1 p2
  have s := h4 n (by omega)
  have t := h5 n (by omega)
  push_cast
  linarith

/-- Equal or complementary rows. -/
def LinkOne {n : ℕ} (X : Table n n) (i i' : Fin n) : Prop := X i = X i' ∨ ∀ j, X i j = !X i' j

def HasLink {n : ℕ} (X : Table n n) : Prop := ∃ i i', i ≠ i' ∧ (LinkOne X i i' ∨ LinkOne (tr X) i i')

lemma link_iff {n a : ℕ} {p : ℝ} (n0 : 0 < n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) {i i' : Fin n} :
    LinkOne X i i' ↔ MarginGain.Answer.Linked p X i i' := by
  unfold LinkOne MarginGain.Answer.Linked
  refine or_congr Iff.rfl ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have e : #{j | X i j = true} + #{j | X i' j = true} = n := by
    have : (univ.filter fun j => X i j = true) = univ.filter fun j => ¬ X i' j = true := by
      ext j; simp only [mem_filter, mem_univ, true_and, h j]; cases X i' j <;> simp
    rw [this, add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  rw [reg.1, reg.1] at e
  have e' : (a : ℝ) + a = n := by exact_mod_cast e
  rw [ha] at e'
  have : (2 * p) * n = 1 * n := by linarith
  linarith [mul_right_cancel₀ nr.ne' this]

/-- A link forces a vanishing minor. -/
lemma has_minor {n a : ℕ} {p : ℝ} (hn : 4 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) (h : HasLink X) : Minor p X := by
  obtain ⟨i, i', ne, h | h⟩ := h
  · exact link_minor hn ne ((link_iff (by omega) ha reg).1 h)
  · exact minor_tr (link_minor hn ne ((link_iff (by omega) ha (tr_reg reg)).1 h))

lemma forest_link {n : ℕ} {p : ℝ} {X : Table n n} (h : MarginGain.Answer.LinkForest p 1 X) : ∃ i i', i ≠ i' ∧ MarginGain.Answer.Linked p X i i' := by
  obtain ⟨G, -, c, hG⟩ := h
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 c
  induction e using Sym2.ind with
  | _ x y =>
    have : G.Adj x y := by
      have : s(x, y) ∈ G.edgeSet := by rw [he]; rfl
      exact this
    exact ⟨x, y, this.ne, hG x y this⟩

/-- A vanishing minor without a link is negligible. -/
theorem minor_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => defi X = 1 ∧ Minor p X ∧ ¬ HasLink X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨τ, t0, t1, t2⟩ := MarginGain.Answer.small_tau hη hη1
  obtain ⟨c, c0, n₁, H⟩ := MarginGain.Answer.square hη t0 t1 t2 (k := 1) le_rfl
  obtain ⟨n₂, h2⟩ := large t0 2
  refine ⟨c, c0, max n₁ (max n₂ 4), fun n hn p p1 p2 a ha => ?_⟩
  have h := H n (by omega) p p1 p2 a ha
  rw [Nat.cast_one, one_mul] at h
  refine le_trans (MarginPairs.pr_mono fun X reg hX => ?_) h
  obtain ⟨d, mi, no⟩ := hX
  refine ⟨d, fun _ => minor_sparse (by omega) (h2 n (by omega)) ha reg (le_of_eq d) mi, fun f => ?_, fun f => ?_⟩
  · obtain ⟨i, i', ne, l⟩ := forest_link f
    exact no ⟨i, i', ne, Or.inl ((link_iff (by omega) ha reg).2 l)⟩
  · obtain ⟨i, i', ne, l⟩ := forest_link f
    exact no ⟨i, i', ne, Or.inr ((link_iff (by omega) ha (tr_reg reg)).2 l)⟩

/-- The leading term. -/
def lead (n a : ℕ) : ℝ := n * (n - 1) / n.choose a * (Real.exp (-1) + if 2 * a = n then Real.exp 1 else 0)

lemma lead_eq {n a : ℕ} {p : ℝ} (n1 : 1 ≤ n) (ha : (a : ℝ) = p * n) : lead n a = 2 * expected 1 n n a p := by
  have nr : (n : ℝ) ≠ 0 := by positivity
  have h : 2 * a = n ↔ p = 1 / 2 := by
    constructor
    · intro h
      have : (2 : ℝ) * a = n := by exact_mod_cast h
      rw [ha] at this
      have : (2 * p) * n = 1 * n := by linarith
      linarith [mul_right_cancel₀ nr this]
    · intro h
      have : (2 : ℝ) * a = n := by rw [ha, h]; ring
      exact_mod_cast this
  have e : ((n.descFactorial (2 * 1) : ℕ) : ℝ) = n * (n - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
    push_cast [Nat.cast_sub n1]; simp; ring
  unfold lead expected lam
  rw [e, div_self nr]
  simp only [h, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
  ring

/-- The two statements of the main theorem follow once the core is negligible. -/
theorem no_link_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {c₁ : ℝ} (c1 : 0 < c₁) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c₁ * n) →
        prob n a (fun X => 1 ≤ defi X ∧ ¬ HasLink X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c₂, c2, n₂, H2⟩ := two_rare hη hη1
  obtain ⟨c₃, c3, n₃, H3⟩ := minor_rare hη hη1
  obtain ⟨c, hc⟩ : ∃ x, x = min c₁ (min c₂ c₃) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨c / 2, by positivity, max n₂ (max n₃ ⌈6 / c⌉₊), fun n hn p p1 p2 a ha hC => ?_⟩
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
  have w : ∀ c', c ≤ c' → Real.exp (K - c' * n) ≤ Real.exp (K - c * n) := by intro c' h; gcongr
  have w1 := w c₁ (by rw [hc]; exact min_le_left _ _)
  have w2 := w c₂ (by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _))
  have w3 := w c₃ (by rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _))
  have three : (3 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈6 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈6 / c⌉₊ ≤ n)
    have := (Nat.le_ceil (6 / c)).trans this
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * n)]
  calc _ ≤ 3 * Real.exp (K - c * n) := by linarith
    _ ≤ Real.exp (c / 2 * n) * Real.exp (K - c * n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem answer_bound (cgm : MarginPairs.DenseEnumeration) {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) {c₁ : ℝ} (c1 : 0 < c₁) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c₁ * n) →
        |prob n a (fun X => 1 ≤ defi X) / lead n a - 1| ≤ δ ∧ |prob n a (fun X => defi X = 1) / lead n a - 1| ≤ δ := by
  obtain ⟨n₁, H1⟩ := square_minor cgm hη (show 0 < δ / 2 by positivity)
  obtain ⟨c₂, c2, n₂, H2⟩ := two_rare hη hη1
  obtain ⟨n₃, H3⟩ := gain_small 1 one_pos hη (show 0 < δ / 4 by positivity) c1
  obtain ⟨n₄, H4⟩ := gain_small 1 one_pos hη (show 0 < δ / 4 by positivity) c2
  obtain ⟨n₅, H5⟩ := facts cgm (le_refl 1) one_pos hη hη1 one_pos
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ 1)))), fun n hn p p1 p2 a ha hC => ?_⟩
  obtain ⟨l1, l2, -, -⟩ := H1 n (by omega) p p1 p2 a ha
  have b2 := H2 n (by omega) p p1 p2 a ha
  have g3 := H3 n n (by omega) (by rw [one_mul]) p p1 p2 a ha
  have g4 := H4 n n (by omega) (by rw [one_mul]) p p1 p2 a ha
  obtain ⟨-, A0, -⟩ := H5 n n (by omega) (by rw [one_mul]) le_rfl p p1 p2 a a ha ha
  rw [Nat.cast_one, one_mul] at g3 g4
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

end SquaresCt
