module

public import Review.DiagonalFixedProof.Answer
public import Review.SquaresMain.Solution
public import Review.MarginLoopsFull.Solution

@[expose] public section

/-! # Forbidding loops, for all singular tables -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace SquaresLoops
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog
open DiagonalFixed
open MarginLowRank.Answer (deficiency)
open MarginMatch (Minor)
open MarginPairs (DenseEnumeration)
open FiniteMath.Verification.SquaresMain (HasLink lead mu)
open scoped Classical

variable {n a : ℕ}

theorem link_minor {p : ℝ} (hn : 4 ≤ n) (ha : (a : ℝ) = p * n) {X : Fin n → Fin n → Bool} (hX : Regular a a X) (h : HasLink X) :
    Minor p X := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have one : ∀ {Y : Fin n → Fin n → Bool}, Regular a a Y → ∀ {i i' : Fin n}, i ≠ i' →
      FiniteMath.Verification.SquaresMain.Linked Y i i' → Minor p Y := by
    intro Y hY i i' ne h
    refine MarginMatch.link_minor (by omega) ne ?_
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, h⟩
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => Y i j = true)
      rw [hY.1 i, card_univ, Fintype.card_fin] at h1
      have h2 : #{j | ¬ Y i j = true} = a := by
        rw [← hY.1 i']; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]; rw [h j]; cases Y i' j <;> simp
      rw [h2] at h1
      have h3 : (a : ℝ) + a = n := by exact_mod_cast h1
      rw [ha] at h3
      have : (2 * p - 1) * n = 0 := by linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · linarith
      · exact absurd h4 n0.ne'
  obtain ⟨i, i', ne, h | h⟩ := h
  · exact one hX ne h
  · exact MarginMatch.minor_tr (one (Y := MarginMatch.tr X) (MarginMatch.tr_reg hX) ne h)

theorem minor_co {p : ℝ} (H : Fin n → Fin n → Bool) : Minor p (co H) ↔ Minor (1 - p) H := by
  have key : ∀ (r c : Fin (n - 2) ↪ Fin n), (Matrix.of fun i j => (if co H (r i) (c j) then (1 : ℝ) else 0) - p) =
      -(Matrix.of fun i j => (if H (r i) (c j) then (1 : ℝ) else 0) - (1 - p)) := by
    intro r c; ext i j
    simp only [Matrix.of_apply, Matrix.neg_apply, co]
    by_cases h : H (r i) (c j) = true <;> simp [h]
  constructor
  · rintro ⟨r, c, h⟩
    refine ⟨r, c, ?_⟩
    rw [key, Matrix.det_neg] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  · rintro ⟨r, c, h⟩
    refine ⟨r, c, ?_⟩
    rw [key, Matrix.det_neg, h, mul_zero]

theorem deficiency_co (hn : 1 ≤ n) (ha : 1 ≤ a) (han : a < n) (H : Fin n → Fin n → Bool) (h : Regular a a H) :
    deficiency (co H) = deficiency H := by
  have := rank_co hn ha han H h
  unfold deficiency
  exact congrArg (n - ·) this

/-- No loops. -/
def Loopless (X : Fin n → Fin n → Bool) : Prop := ∀ i, X i i = false

theorem ratio_co {k : ℕ} {F : (Fin n → Fin n → Bool) → Prop} {p : ℝ} (hn : 1 ≤ n) (ha : 1 ≤ a) (han : a < n) (hp : (a : ℝ) = p * n)
    (hF : RankEvent k (Minor p) F) :
    ∃ F', RankEvent k (Minor (density n (n - a))) F' ∧ pr n n a a F = pr n n (n - a) (n - a) F' ∧
      pr n n a a (fun X => F X ∧ Loopless X) / pr n n a a Loopless / pr n n a a F =
        ratio (n - a) (n - a) (Function.Embedding.refl (Fin n)) F' := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have eδ : density n (n - a) = 1 - p := by
    rw [density]; push_cast [han.le]; rw [hp]; field_simp
  obtain ⟨F', hF', rel⟩ : ∃ F', RankEvent k (Minor (density n (n - a))) F' ∧
      ∀ H : Fin n → Fin n → Bool, Regular (n - a) (n - a) H → (F (co H) ↔ F' H) := by
    rcases hF with rfl | rfl
    · refine ⟨_, Or.inl rfl, fun H hH => ?_⟩
      show deficiency (co H) = k ∧ Minor p (co H) ↔ _
      rw [eδ, deficiency_co hn (by omega) (by omega) H hH, minor_co]
    · refine ⟨_, Or.inr rfl, fun H hH => ?_⟩
      show k ≤ deficiency (co H) ∧ Minor p (co H) ↔ _
      rw [eδ, deficiency_co hn (by omega) (by omega) H hH, minor_co]
  have lo : ∀ H : Fin n → Fin n → Bool, Loopless (co H) ↔ Prescribed (Function.Embedding.refl (Fin n)) H := fun H => by
    simp [co, Prescribed, Loopless]
  have q1 : pr n n a a (fun X => F X ∧ Loopless X) =
      pr n n (n - a) (n - a) fun H => F' H ∧ Prescribed (Function.Embedding.refl (Fin n)) H := by
    rw [pr_co han.le han.le]; exact pr_congr fun H hH => and_congr (rel H hH) (lo H)
  have q2 : pr n n a a Loopless = pr n n (n - a) (n - a) (Prescribed (Function.Embedding.refl (Fin n))) := by
    rw [pr_co han.le han.le]; exact pr_congr fun H hH => lo H
  have q3 : pr n n a a F = pr n n (n - a) (n - a) F' := by
    rw [pr_co han.le han.le]; exact pr_congr fun H hH => rel H hH
  exact ⟨F', hF', q3, by rw [q1, q2, q3]; rfl⟩

theorem pr_split (E Q : (Fin n → Fin n → Bool) → Prop) :
    pr n n a a E = pr n n a a (fun X => E X ∧ Q X) + pr n n a a (fun X => E X ∧ ¬ Q X) := by
  rw [pr_ind, pr_ind, pr_ind, ← MarginMatch.av_add]
  congr 1; funext X
  unfold MarginPairs.ind
  by_cases e : E X <;> by_cases q : Q X <;> simp [e, q]

set_option maxHeartbeats 1000000 in
theorem loops (hw : HansonWrightStatement) (cgm : DenseEnumeration) (gr : GivenRows) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p : ℝ, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ F, RankEvent 1 (fun _ => True) F →
        0 < pr n n a a F ∧ |pr n n a a (fun X => F X ∧ Loopless X) / pr n n a a Loopless / pr n n a a F -
          (1 + 1 / (2 * n ^ 2) * (a / (n - a)) ^ 2)| ≤ ε / n ^ 2 := by
  set η := min (ν / 4) (1 / 2 : ℝ) with hηd
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨n₁, h1⟩ := minor_ratio hw cgm gr hη (show 0 < ε / 2 by positivity)
  obtain ⟨n₂, h2⟩ := FiniteMath.Verification.SquaresMain.main_answer cgm hν (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨c, c0, n₃, h3⟩ := FiniteMath.Verification.SquaresMain.main_no_link hν
  obtain ⟨C, C0, h4⟩ := FiniteMath.Verification.MarginLoopsFull.loopless hη hη1
  set Rb := 1 + (1 / η) ^ 2 + ε with hRb
  have Rb0 : 0 < Rb := by positivity
  set j := ⌈C⌉₊ with hj
  obtain ⟨n₅, h5⟩ := pow_exp (j + 2) c0 ((1 + Rb) * (2 * Real.exp 1) / (ε / 2))
  refine ⟨n₁ + n₂ + n₃ + n₅ + 4, ?_⟩
  intro n hn p p0 p1 hmu a ha F hF
  obtain ⟨g1, g2⟩ := SquaresCt.inside p0 p1 hmu
  have g1 : η ≤ p := g1
  have g2 : p ≤ 1 - η := g2
  have hn4 : 4 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have a1 : 1 ≤ a := by
    have : (0 : ℝ) < a := by rw [ha]; positivity
    exact_mod_cast this
  have an : a < n := by
    have : (a : ℝ) < n := by rw [ha]; nlinarith
    exact_mod_cast this
  have eδ : density n (n - a) = 1 - p := by
    rw [density]; push_cast [an.le]; rw [ha]; field_simp
  -- the event and its two parts
  have inv : Inv F := rank_inv (fun _ _ _ => trivial) hF
  set F₁ : (Fin n → Fin n → Bool) → Prop := fun X => F X ∧ Minor p X with hF₁
  set G : (Fin n → Fin n → Bool) → Prop := fun X => F X ∧ ¬ Minor p X with hG
  have r1 : RankEvent 1 (Minor p) F₁ := by
    rcases hF with rfl | rfl
    · exact Or.inl (by funext X; simp [hF₁])
    · exact Or.inr (by funext X; simp [hF₁])
  have invG : Inv G := by
    intro τ H hH
    refine ⟨inv τ H hH.1, fun h => hH.2 ?_⟩
    have := minor_inv p τ.symm _ h
    simpa using this
  obtain ⟨F', f1, f2, f3⟩ := ratio_co (by omega) a1 an ha r1
  obtain ⟨f4, f5⟩ := h1 n (by omega) (n - a) (by rw [eδ]; linarith) (by rw [eδ]; linarith) (Function.Embedding.refl (Fin n)) F' f1
  rw [← f3, eδ] at f5
  rw [← f2] at f4
  set r := pr n n a a (fun X => F₁ X ∧ Loopless X) / pr n n a a Loopless / pr n n a a F₁ with hr
  set P1 := pr n n a a F₁ with hP1
  set PG := pr n n a a G with hPG
  have PG0 : 0 ≤ PG := MarginPairs.pr_nonneg G
  have s1 : pr n n a a F = P1 + PG := pr_split F (Minor p)
  have s2 : pr n n a a (fun X => F X ∧ Loopless X) = pr n n a a (fun X => F₁ X ∧ Loopless X) + pr n n a a (fun X => G X ∧ Loopless X) := by
    rw [pr_split (fun X => F X ∧ Loopless X) (Minor p)]
    congr 1 <;> refine pr_congr fun X _ => ?_
    · simp only [hF₁]; tauto
    · simp only [hG]; tauto
  have f0 : 0 < pr n n a a F := by rw [s1]; linarith
  -- the size of F
  set X := Real.exp (-(n * Real.binEntropy p)) with hX
  have X0 : 0 < X := Real.exp_pos _
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an.le
  have bX : X ≤ 1 / n.choose a := by
    have := gain_exp 1 (C := 0) hη g1 g2 ha
    simpa [hX] using this
  have lo : 1 / (2 * Real.exp 1) * X ≤ pr n n a a F := by
    obtain ⟨l1, l2⟩ := h2 n (by omega) p p0 p1 hmu a ha
    have L1 : Real.exp (-1) * X ≤ lead n a := by
      unfold lead
      have e1 : (1 : ℝ) ≤ n * (n - 1) := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        nlinarith
      have e2 : Real.exp (-1) ≤ Real.exp (-1) + if 2 * a = n then Real.exp 1 else 0 := by
        split_ifs
        · linarith [Real.exp_pos 1]
        · linarith
      calc _ ≤ Real.exp (-1) * (1 / n.choose a) := by gcongr
        _ = 1 / n.choose a * Real.exp (-1) := by ring
        _ ≤ _ := by gcongr
    have L0 : 0 < lead n a := lt_of_lt_of_le (by positivity) L1
    have key : ∀ x : ℝ, |x / lead n a - 1| ≤ 1 / 2 → 1 / (2 * Real.exp 1) * X ≤ x := by
      intro x hx
      have := (abs_le.1 hx).1
      have : 1 / 2 ≤ x / lead n a := by linarith
      rw [le_div_iff₀ L0] at this
      calc _ = 1 / 2 * (Real.exp (-1) * X) := by rw [Real.exp_neg]; field_simp
        _ ≤ _ := by linarith
    rcases hF with rfl | rfl
    · refine key _ (le_trans (le_of_eq ?_) l2); congr 3
      exact pr_congr fun Y _ => by simp only [and_true]; exact Iff.rfl
    · refine key _ (le_trans (le_of_eq ?_) l1); congr 3
      exact pr_congr fun Y _ => by simp only [and_true]; exact Iff.rfl
  have hi : PG ≤ X * Real.exp (-(c * n)) := by
    refine le_trans ?_ (le_trans (h3 n (by omega) p p0 p1 hmu a ha) (le_of_eq ?_))
    · refine MarginPairs.pr_mono fun Y hY h => ⟨(hF.low h.1).1, fun hl => h.2 (link_minor hn4 ha hY hl)⟩
    · rw [hX, ← Real.exp_add]; congr 1
  have small : PG / pr n n a a F ≤ 2 * Real.exp 1 * Real.exp (-(c * n)) := by
    rw [div_le_iff₀ f0]
    calc PG ≤ X * Real.exp (-(c * n)) := hi
      _ = 2 * Real.exp 1 * Real.exp (-(c * n)) * (1 / (2 * Real.exp 1) * X) := by field_simp
      _ ≤ _ := by gcongr
  -- the effect of the diagonal on G
  have cG : pr n n a a (fun X => G X ∧ Loopless X) / pr n n a a Loopless ≤ (n : ℝ) ^ j * PG := by
    have := (h4 n a (by omega) p g1 g2 ha G invG false).2
    refine le_trans this ?_
    have : (n : ℝ) ^ C ≤ (n : ℝ) ^ j := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil _)
    exact mul_le_mul_of_nonneg_right this PG0
  have cG0 : 0 ≤ pr n n a a (fun X => G X ∧ Loopless X) / pr n n a a Loopless :=
    div_nonneg (MarginPairs.pr_nonneg _) (MarginPairs.pr_nonneg _)
  set z := pr n n a a (fun X => G X ∧ Loopless X) / pr n n a a Loopless with hz
  have val : ((1 : ℕ) : ℝ) * ((1 - (1 - p)) / (1 - p)) ^ 2 / (2 * n ^ 2) = 1 / (2 * n ^ 2) * (a / (n - a)) ^ 2 := by
    have q0 : 1 - p ≠ 0 := by linarith
    have : (a : ℝ) / (n - a) = p / (1 - p) := by
      rw [ha, show p * n = p * n by rfl, show (n : ℝ) - p * n = (1 - p) * n by ring]; field_simp
    rw [this]; push_cast; field_simp; try ring
  rw [val] at f5
  set q := 1 / (2 * (n : ℝ) ^ 2) * (a / (n - a)) ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  have qb : q ≤ (1 / η) ^ 2 := by
    have e1 : (a : ℝ) / (n - a) ≤ 1 / η := by
      have : (0 : ℝ) < n - a := by rw [ha]; nlinarith
      rw [div_le_div_iff₀ this hη, ha]; nlinarith
    have e0 : 0 ≤ (a : ℝ) / (n - a) := by
      have : (0 : ℝ) < n - a := by rw [ha]; nlinarith
      positivity
    have e2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    calc q ≤ 1 * (1 / η) ^ 2 := by rw [hq]; gcongr
      _ = _ := one_mul _
  have rb : |r| ≤ Rb := by
    have e1 : ε / 2 / (n : ℝ) ^ 2 ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ (n := 2) n1]
    have := abs_le.1 (f5.trans e1)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  refine ⟨f0, ?_⟩
  have main : pr n n a a (fun X => F X ∧ Loopless X) / pr n n a a Loopless / pr n n a a F - r = (z - r * PG) / pr n n a a F := by
    have t1 : pr n n a a (fun X => F X ∧ Loopless X) / pr n n a a Loopless = r * P1 + z := by
      have t2 : r * P1 = pr n n a a (fun X => F₁ X ∧ Loopless X) / pr n n a a Loopless := div_mul_cancel₀ _ f4.ne'
      rw [t2, s2, add_div]
    rw [t1, eq_div_iff f0.ne', sub_mul, div_mul_cancel₀ _ f0.ne', s1]; ring
  have err : |(z - r * PG) / pr n n a a F| ≤ ε / 2 / n ^ 2 := by
    rw [abs_div, abs_of_pos f0]
    have t1 : |z - r * PG| ≤ (n : ℝ) ^ j * (1 + Rb) * PG := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg cG0, abs_mul, abs_of_nonneg PG0]
      have : (1 : ℝ) ≤ (n : ℝ) ^ j := one_le_pow₀ n1
      calc _ ≤ (n : ℝ) ^ j * PG + Rb * PG := by gcongr
        _ ≤ (n : ℝ) ^ j * PG + (n : ℝ) ^ j * Rb * PG := by gcongr; exact le_mul_of_one_le_left Rb0.le this
        _ = _ := by ring
    calc _ ≤ (n : ℝ) ^ j * (1 + Rb) * PG / pr n n a a F := by gcongr
      _ = (n : ℝ) ^ j * (1 + Rb) * (PG / pr n n a a F) := by ring
      _ ≤ (n : ℝ) ^ j * (1 + Rb) * (2 * Real.exp 1 * Real.exp (-(c * n))) := by gcongr
      _ = ((1 + Rb) * (2 * Real.exp 1) / (ε / 2) * (n : ℝ) ^ (j + 2)) * Real.exp (-(c * n)) * (ε / 2 / n ^ 2) := by
          rw [pow_add]; field_simp
      _ ≤ Real.exp (c * n) * Real.exp (-(c * n)) * (ε / 2 / n ^ 2) := by gcongr; exact h5 n (by omega)
      _ = _ := by rw [← Real.exp_add]; simp
  have fin : pr n n a a (fun X => F X ∧ Loopless X) / pr n n a a Loopless / pr n n a a F - (1 + q) =
      (z - r * PG) / pr n n a a F + (r - (1 + q)) := by rw [← main]; ring
  rw [fin]
  refine (abs_add_le _ _).trans ((add_le_add err f5).trans (le_of_eq ?_))
  ring

end SquaresLoops
