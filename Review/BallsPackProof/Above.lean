module

public import Review.BallsPackProof.Below
public import Review.BallsPackProof.Extended
public import Review.BallsBothProof.UpperBoth

@[expose] public section

/-! The converse on one interval of scores: whole fibers are assigned to the kept tables. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (Table Regular tables cnt level rate)
open scoped Classical

variable {n d h : ℕ}

/-- The event satisfied by all fillings of a kept table: the tests disjoint from the lines I, and for m = 2 the tests of the other side with a raised threshold. -/
def Ev (m h : ℕ) (p : ℝ) (I : Finset (Fin n)) (t C : ℝ) (Y : Table n) : Prop :=
  (∀ J : Finset (Fin n), #J = h → Disjoint J I → BallsGroup.W h p (flog h) Y J ≤ t) ∧
    (m = 2 → ∀ J : Finset (Fin n), #J = h → BallsGroup.W h p (flog h) (BallsRows.flip Y) J ≤ t + C)

theorem chunk {c B : ℝ} (hh : 1 ≤ h) (n0 : 0 < n) (tp : 0 < tau h (d / n))
    (fill : ∀ (X : Table n), Regular X d → ∀ I : Finset (Fin n), #I = h → c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (BallsFill.score I X) ≤ #(BallsFill.rowFiber d I X))
    (c0 : 0 ≤ c) (hB : ∀ t ≤ h, |BallsNormal.res h (d / n) (flog h) t| ≤ B) {m : ℕ} {K K' : Finset (Table n)} (hK : K ⊆ tables n d) (al : Allowed m h K) (sub : K' ⊆ K) {lo hi P : ℝ}
    (hlo : ∀ X ∈ K', ∃ s : Bool, (s = true ∨ m = 2) ∧ ∃ I : Finset (Fin n), #I = h ∧ lo ≤ BallsGroup.W h (d / n) (flog h) (view s X) I)
    (hhi : ∀ X ∈ K', ∀ s : Bool, (s = true ∨ m = 2) → ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) (flog h) (view s X) I ≤ hi)
    (P0 : 0 ≤ P) (hP : ∀ I : Finset (Fin n), #I = h → cnt (tables n d) (Ev m h (d / n) I hi (2 * h * B)) ≤ P * #(tables n d)) :
    #K' * (c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * lo)) ≤ 2 * (n : ℝ) ^ h * (P * #(tables n d)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * lo) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  rw [← ha]
  let Q : Bool × Finset (Fin n) → Table n → Prop := fun q X => (q.1 = true ∨ m = 2) ∧ lo ≤ BallsGroup.W h (d / n) (flog h) (view q.1 X) q.2
  let S : Finset (Bool × Finset (Fin n)) := univ ×ˢ powersetCard h univ
  have cov : K' ⊆ S.biUnion fun q => K'.filter (Q q) := by
    intro X hX
    obtain ⟨s, hs, I, hI, l⟩ := hlo X hX
    exact mem_biUnion.2 ⟨(s, I), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hI⟩⟩, mem_filter.2 ⟨hX, hs, l⟩⟩
  have one : ∀ q ∈ S, (#(K'.filter (Q q)) : ℝ) * a ≤ P * #(tables n d) := by
    intro q hq
    have cI := (mem_powersetCard.1 (mem_product.1 hq).2).2
    rcases (K'.filter (Q q)).eq_empty_or_nonempty with e | ⟨X₁, h₁⟩
    · rw [e]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
    have side : q.1 = true ∨ m = 2 := (mem_filter.1 h₁).2.1
    refine le_trans ?_ (hP q.2 cI)
    rw [ha]
    refine piece fill c0 q.1 ((filter_subset _ _).trans (sub.trans hK)) cI (fun X hX Y hY e => ?_) (fun X hX => ?_) _ fun X hX Y hY o => ⟨fun J hJ dj => ?_, fun m2 J hJ => ?_⟩
    · have hX := sub (mem_filter.1 hX).1
      have hY := sub (mem_filter.1 hY).1
      rcases hq1 : q.1 with _ | _
      · rw [hq1] at e side
        exact al.2 (side.resolve_left (by simp)) q.2 cI X hX Y hY fun j hj i => e j hj i
      · rw [hq1] at e
        exact al.1 q.2 cI X hX Y hY e
    · obtain ⟨x1, x2⟩ := mem_filter.1 hX
      rw [fill_score (mem_filter.1 (view_mem (s := q.1) (hK (sub x1)))).2 n0 tp.ne' cI]
      have := mul_le_mul_of_nonneg_left x2.2 tp.le
      linarith
    · rw [keep_same o dj]
      exact hhi X (mem_filter.1 hX).1 q.1 side J hJ
    · refine (keep_other hB cI hJ o).trans ?_
      have e : BallsRows.flip (view q.1 X) = view (!q.1) X := by cases q.1 <;> rfl
      rw [e]
      have := hhi X (mem_filter.1 hX).1 (!q.1) (Or.inr m2) J hJ
      linarith
  have cS : (#S : ℝ) ≤ 2 * (n : ℝ) ^ h := by
    simp only [S, card_product, card_univ, Fintype.card_bool, card_powersetCard, Fintype.card_fin]
    push_cast; gcongr; exact_mod_cast Nat.choose_le_pow n h
  calc (#K' : ℝ) * a ≤ (∑ q ∈ S, (#(K'.filter (Q q)) : ℝ)) * a := by
        gcongr; exact_mod_cast (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _q ∈ S, P * #(tables n d) := by rw [sum_mul]; exact sum_le_sum one
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr

/-- A number between the ends of a sequence lies between two consecutive members. -/
lemma cross (a : ℕ → ℝ) {t : ℝ} (h0 : a 0 ≤ t) : ∀ k, 0 < k → t ≤ a k → ∃ j < k, a j ≤ t ∧ t ≤ a (j + 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    by_cases q : a k ≤ t
    · exact ⟨k, by omega, q, hk⟩
    · have k0 : 0 < k := Nat.pos_of_ne_zero fun e => q (by rw [e]; exact h0)
      obtain ⟨j, a1, a2⟩ := ih k0 (not_le.1 q).le
      exact ⟨j, by omega, a2⟩

/-- The probabilities of the events, given the one-sided bound of Section 8.2. -/
theorem ev_small (OB : BallsRows.OneBound) {η : ℝ} (hη : 0 < η) (h2 : 2 ≤ h) (x₁ C : ℝ) (hC : 0 ≤ C) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    (tables n d).Nonempty → ∀ I : Finset (Fin n), #I = h →
      (∀ m : ℕ, ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ → cnt (tables n d) (Ev m h (d / n) I (√n * level h n x) C) ≤ Real.exp (-((1 - θ) * rate h n x)) * #(tables n d)) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ x : ℝ, |x| ≤ x₁ → cnt (tables n d) (Ev m h (d / n) I (√n * level h n x) C) ≤ Real.exp (-((m - θ) * rate h n x)) * #(tables n d) := by
  have hf := BallsTypical.nonaffine_log h2
  obtain ⟨δ, d0, U⟩ := one_sided_ext OB hη hf x₁ hθ
  have big : ∀ᶠ n : ℕ in atTop, (h : ℝ) ≤ δ * √(n / Real.log n) := by
    filter_upwards [BallsTilt.ev_log ((h / δ) ^ 2) 1 (s := 1) one_pos, log_top.eventually_ge_atTop (1 : ℝ)] with n h1 h2
    rw [pow_one, Real.rpow_one] at h1
    rw [← div_le_iff₀' d0]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]; exact h1
  filter_upwards [U, big, BallsRows.upper_both OB hη hf x₁ C hC hθ, BallsRows.x_range x₁] with n U big UB xr d d1 d2 ne I hI
  have cp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  have A : ∀ m : ℕ, ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ x₁ → cnt (tables n d) (Ev m h (d / n) I (√n * level h n x) C) ≤ Real.exp (-((1 - θ) * rate h n x)) * #(tables n d) := by
    intro m x a b
    refine card_good cp ((BallsRows.prob_mono fun X _ hX => ?_).trans (U d d1 d2 I (by rw [hI]; exact big) x a b))
    exact hX.1
  refine ⟨A, fun m m1 m2 x hx => ?_⟩
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · simpa using A 1 x (xr x hx) (abs_le.1 hx).2
  · refine card_good cp ((BallsRows.prob_mono fun X _ hX => ?_).trans (by simpa using UB d d1 d2 x hx I hI.le))
    exact ⟨hX.1, hX.2 rfl⟩

end BallsPack
