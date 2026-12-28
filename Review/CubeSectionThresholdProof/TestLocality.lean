module

public import Review.CubeSectionThresholdProof.Constraints
public import Review.CubeSectionThresholdProof.Width

@[expose] public section

/-! # Theorem 12.3: threshold locality for systems of tests

A test with at most `w` nonzero coefficients depends only on the set `Y` of the variables with a
nonzero coefficient, and it is the constraint `(Y, C)` of width at most `w`, where `C` is the set of
the assignments of `Y` that pass it. A test with more nonzero coefficients passes alone with
probability below `α`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

variable {k : ℕ}

/-- The assignment of `Fin k` that agrees with `y` on `Y` and is zero elsewhere. -/
def extend (Y : Finset (Fin k)) (y : Y → Bool) : Fin k → Bool :=
  fun i => if h : i ∈ Y then y ⟨i, h⟩ else false

/-- The test `b + ∑ a i x i ∈ {0, 1}` as a constraint on its variables with nonzero coefficient. -/
def testCon (a : Fin k → ℝ) (b : ℝ) : Constraint (Fin k) where
  vars := univ.filter fun i => a i ≠ 0
  allowed := {y | T (b + ∑ i, a i * ((extend _ y i).toNat : ℝ))}

theorem holds_testCon (a : Fin k → ℝ) (b : ℝ) (x : Fin k → Bool) :
    (testCon a b).Holds x ↔ T (b + ∑ i, a i * ((x i).toNat : ℝ)) := by
  unfold Constraint.Holds
  change T (b + ∑ i, a i * ((extend _ (fun v : (testCon a b).vars => x v) i).toNat : ℝ)) ↔ _
  have : ∑ i, a i * ((extend (testCon a b).vars (fun v => x v) i).toNat : ℝ) =
      ∑ i, a i * ((x i).toNat : ℝ) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ (testCon a b).vars
    · simp [extend, h]
    · have : a i = 0 := by simpa [testCon] using h
      simp [this]
  rw [this]

theorem card_vars_testCon (a : Fin k → ℝ) (b : ℝ) :
    #(testCon a b).vars = #(univ.filter fun i => a i ≠ 0) := rfl

/-- The number of solutions of a subsystem is the count of its constraints. -/
theorem systemCount_eq {m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) (S : Finset (Fin m)) :
    systemCount a b S = count (S.image fun j => testCon (a j) (b j)) := by
  unfold systemCount count
  congr 1
  ext x
  simp [holds_testCon, T]

theorem systemCount_single {m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) (j : Fin m) :
    systemCount a b {j} = passCount (b j) (a j) := by
  unfold systemCount passCount
  congr 1
  ext x
  simp

theorem systemCount_anti {m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) {S S' : Finset (Fin m)}
    (h : S ⊆ S') : systemCount a b S' ≤ systemCount a b S := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact fun j hj => hx j (h hj)

/-- Theorem 12.3. -/
theorem test_locality_proof {α : ℝ} (_h₀ : 0 < α) (h₁ : α ≤ 1) {w : ℕ}
    (hw : ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), w < #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) < α * 2^r)
    {s : ℕ} (hs : 1 ≤ s) (hl : Local w α s) {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) :
    α * 2^k ≤ systemCount a b univ ↔
      ∀ T : Finset (Fin m), #T ≤ s → α * 2^k ≤ systemCount a b T := by
  constructor
  · intro h T _
    exact h.trans (by exact_mod_cast systemCount_anti a b (subset_univ T))
  · intro h
    by_contra hlt
    push Not at hlt
    by_cases hbig : ∃ j, w < #(univ.filter fun i => a j i ≠ 0)
    · obtain ⟨j, hj⟩ := hbig
      have h1 := h {j} (by simpa using hs)
      rw [systemCount_single] at h1
      exact absurd (hw k (b j) (a j) hj) (not_lt.mpr h1)
    · push Not at hbig
      set f : Fin m → Constraint (Fin k) := fun j => testCon (a j) (b j)
      have hwidth : ∀ c ∈ univ.image f, #c.vars ≤ w := by
        intro c hc
        obtain ⟨j, -, rfl⟩ := mem_image.mp hc
        exact hbig j
      have hpI : prob (univ.image f) < α := by
        rw [prob_eq, ← systemCount_eq, Fintype.card_fin, div_lt_iff₀ (by positivity)]
        exact hlt
      have hnot : ¬ ∀ J ⊆ univ.image f, #J ≤ s → α ≤ prob J := by
        rw [← hl (Fin k) (univ.image f) hwidth]
        exact not_le.mpr hpI
      push Not at hnot
      obtain ⟨J, hJ, hJs, hJp⟩ := hnot
      have hg : ∀ c ∈ J, ∃ j, f j = c := fun c hc => by
        obtain ⟨j, -, e⟩ := mem_image.mp (hJ hc)
        exact ⟨j, e⟩
      have hne : Nonempty (Fin m) := by
        rcases J.eq_empty_or_nonempty with hJe | ⟨c, hc⟩
        · rw [hJe, prob_empty] at hJp
          linarith
        · exact ⟨(hg c hc).choose⟩
      choose! g hgf using hg
      have himage : (J.image g).image f = J := by
        ext c
        simp only [mem_image]
        constructor
        · rintro ⟨j, ⟨c', hc', rfl⟩, rfl⟩
          rw [hgf c' hc']
          exact hc'
        · intro hc
          exact ⟨g c, ⟨c, hc, rfl⟩, hgf c hc⟩
      have h2 := h (J.image g) (card_image_le.trans hJs)
      rw [systemCount_eq, himage] at h2
      rw [prob_eq, Fintype.card_fin, div_lt_iff₀ (by positivity)] at hJp
      linarith

end FiniteMath.Verification.CubeSectionThresholds.Thr
