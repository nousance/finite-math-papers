module

public import Review.CubeSectionThresholdProof.WellOrder

@[expose] public section

/-! # Threshold locality (Theorem 12.2)

For width `w` and `0 < α ≤ 1` there is `s ≥ 1` such that a finite set `I` of constraints of width at
most `w` has `Pr(I) ≥ α` exactly when all its subsets of at most `s` elements have. The proof is the
paper's, by induction on `w`, with one change: the set `J` found for `I` need not contain the maximal
family `K` of disjoint constraints, since the display `average` holds for every `J` and `H`. So
`J = ⋃_β J_β`, and `s = q + 2^((w+1) q) s'` suffices. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

/-- `s` finds small witnesses for the threshold `α` and width `w`: every finite set of constraints of
width at most `w` with probability below `α` has a subset of at most `s` elements with probability
below `α`. -/
def Finds (w : ℕ) (α : ℝ) (s : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (I : Finset (Constraint Ω)), (∀ c ∈ I, #c.vars ≤ w) → prob I < α →
    ∃ J ⊆ I, #J ≤ s ∧ prob J < α

theorem Finds.mono {w : ℕ} {α : ℝ} {s s' : ℕ} (h : Finds w α s) (hs : s ≤ s') : Finds w α s' := by
  intro Ω _ I hI hp
  obtain ⟨J, hJ, hJs, hJp⟩ := h Ω I hI hp
  exact ⟨J, hJ, hJs.trans hs, hJp⟩

theorem local_of_finds {w : ℕ} {α : ℝ} {s : ℕ} (h : Finds w α s) : Local w α s := by
  intro Ω _ I hI
  constructor
  · intro hp J hJ _
    exact hp.trans (prob_anti hJ)
  · intro hJ
    by_contra hlt
    push Not at hlt
    obtain ⟨J, hJI, hJs, hJp⟩ := h Ω I hI hlt
    exact absurd (hJ J hJI hJs) (not_le.mpr hJp)

theorem prob_of_forall {Ω : Type} [Fintype Ω] {I : Finset (Constraint Ω)}
    (h : ∀ x, ∀ c ∈ I, c.Holds x) : prob I = 1 := by
  rw [prob_eq]
  have : count I = 2 ^ Fintype.card Ω := by
    rw [← card_assignments, ← card_univ]
    unfold count
    congr 1
    exact filter_true_of_mem fun x _ => h x
  rw [this]
  push_cast
  exact div_self (by positivity)

/-- Width zero: a constraint that holds nowhere is the witness, `s_0(α) = 1`. -/
theorem finds_zero {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : Finds 0 α 1 := by
  intro Ω _ I hI hp
  by_cases h : ∀ x, ∀ c ∈ I, c.Holds x
  · exfalso
    rw [prob_of_forall h] at hp
    linarith
  · push Not at h
    obtain ⟨x₀, c, hc, hx₀⟩ := h
    have hv : c.vars = ∅ := card_eq_zero.mp (Nat.le_zero.mp (hI c hc))
    refine ⟨{c}, singleton_subset_iff.mpr hc, by simp, ?_⟩
    have : count ({c} : Finset (Constraint Ω)) = 0 := by
      unfold count
      rw [card_eq_zero]
      exact filter_false_of_mem fun x _ hx =>
        hx₀ ((holds_of_vars_empty hv x x₀).mp (hx c (mem_singleton_self c)))
    rw [prob_eq, this]
    simpa using h₀

/-- For a property monotone in `s`, finitely many `j` have a common `s`. -/
theorem common_bound {P : ℕ → ℕ → Prop} (hmono : ∀ j s s', s ≤ s' → P j s → P j s') :
    ∀ M : ℕ, (∀ j ≤ M, ∃ s, P j s) → ∃ s, ∀ j ≤ M, P j s := by
  intro M
  induction M with
  | zero =>
    intro h
    obtain ⟨s, hs⟩ := h 0 le_rfl
    exact ⟨s, fun j hj => by rwa [Nat.le_zero.mp hj]⟩
  | succ M ih =>
    intro h
    obtain ⟨s₁, hs₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨s₂, hs₂⟩ := h (M + 1) le_rfl
    refine ⟨max s₁ s₂, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (M + 1) with hlt | hge
    · exact hmono j _ _ (le_max_left _ _) (hs₁ j (by omega))
    · have : j = M + 1 := by omega
      subst this
      exact hmono _ _ _ (le_max_right _ _) hs₂

/-- The step of the induction on the width. -/
theorem finds_succ (w : ℕ) (ih : ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ s, Finds w α s) {α : ℝ}
    (h₀ : 0 < α) : ∃ s, Finds (w + 1) α s := by
  have hρ : (1 - 1 / 2 ^ (w + 1) : ℝ) < 1 := by
    have : (0:ℝ) < 1 / 2 ^ (w + 1) := by positivity
    linarith
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one h₀ hρ
  obtain ⟨α', -, hα'α, hα'max⟩ := exists_max_below (w + 1) h₀
  set η := (α - α') / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  -- `s'`: one bound for all thresholds `j η ≤ 1` with `j ≥ 1`
  obtain ⟨s', hs'⟩ : ∃ s', ∀ j : ℕ, 1 ≤ j → (j:ℝ) * η ≤ 1 → Finds w (j * η) s' := by
    obtain ⟨s', hs'⟩ := common_bound (P := fun j s => 1 ≤ j → (j:ℝ) * η ≤ 1 → Finds w (j * η) s)
      (fun j s s' hss' h h1 h2 => (h h1 h2).mono hss') ⌊1 / η⌋₊ (fun j _ => by
        by_cases hj : 1 ≤ j ∧ (j:ℝ) * η ≤ 1
        · have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj.1
          obtain ⟨s, hs⟩ := ih (j * η) (by positivity) hj.2
          exact ⟨s, fun _ _ => hs⟩
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩)
    refine ⟨s', fun j hj1 hj2 => ?_⟩
    have hjM : j ≤ ⌊1 / η⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hηpos]; exact hj2)
    exact hs' j hjM hj1 hj2
  refine ⟨q + 2 ^ ((w + 1) * q) * s', ?_⟩
  intro Ω _ I hI hp
  rcases decompose w q I hI with ⟨J, hJI, hJ, hJp⟩ | ⟨I₀, hI₀, H, hpr, hH, hw⟩
  · exact ⟨J, hJI, by omega, lt_of_le_of_lt hJp hq⟩
  · -- `t β`: the least multiple of `η` above `Pr(I₀|β)`
    let p : (H → Bool) → ℝ := fun β => prob (restrSet I₀ H β)
    let t : (H → Bool) → ℝ := fun β => ((⌊p β / η⌋₊ + 1 : ℕ) : ℝ) * η
    have hpt : ∀ β, p β < t β := fun β => by
      have := Nat.lt_floor_add_one (p β / η)
      simp only [t]
      push_cast
      rwa [div_lt_iff₀ hηpos] at this
    have htp : ∀ β, t β ≤ p β + η := fun β => by
      have h1 := Nat.floor_le (div_nonneg (prob_nonneg (restrSet I₀ H β)) hηpos.le)
      have h2 : (⌊p β / η⌋₊ : ℝ) * η ≤ p β := by rwa [le_div_iff₀ hηpos] at h1
      simp only [t]
      push_cast
      linarith
    have hJβ : ∀ β : H → Bool, ∃ Jβ ⊆ I₀, #Jβ ≤ s' ∧ prob (restrSet Jβ H β) < t β := by
      intro β
      by_cases ht : t β ≤ 1
      · obtain ⟨J', hJ'I, hJ's, hJ'p⟩ := hs' (⌊p β / η⌋₊ + 1) (by omega)
          (by simpa [t] using ht) Ω (restrSet I₀ H β) (width_restrSet hw β)
          (by simpa [t] using hpt β)
        obtain ⟨Jβ, hJβI, hJβc, hJ'sub⟩ := exists_preimage hJ'I
        exact ⟨Jβ, hJβI, hJβc.trans hJ's,
          lt_of_le_of_lt (prob_anti hJ'sub) (by simpa [t] using hJ'p)⟩
      · refine ⟨∅, empty_subset _, by simp, ?_⟩
        have : restrSet (∅ : Finset (Constraint Ω)) H β = ∅ := by simp [restrSet]
        rw [this, prob_empty]
        linarith
    choose Jf hJfI hJfs hJfp using hJβ
    refine ⟨univ.biUnion Jf, (biUnion_subset.mpr fun β _ => hJfI β).trans hI₀, ?_, ?_⟩
    · calc #(univ.biUnion Jf) ≤ ∑ β, #(Jf β) := card_biUnion_le
        _ ≤ ∑ _β : H → Bool, s' := sum_le_sum fun β _ => hJfs β
        _ = 2 ^ #H * s' := by simp
        _ ≤ 2 ^ ((w + 1) * q) * s' :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hH)
        _ ≤ q + 2 ^ ((w + 1) * q) * s' := Nat.le_add_left _ _
    · have hIα : prob I ≤ α' := hα'max _ (mem_probs hI) hp
      have hlt : prob I + η < α := by rw [hη]; linarith
      have h2 : (0:ℝ) < 2 ^ #H := by positivity
      have hcard : (Fintype.card (H → Bool) : ℝ) = 2 ^ #H := by
        simp
      have hI₀ : prob I₀ * 2 ^ #H = ∑ β, p β := by
        rw [prob_average I₀ H]
        field_simp
        rfl
      rw [prob_average _ H, div_lt_iff₀ h2]
      calc ∑ β, prob (restrSet (univ.biUnion Jf) H β) ≤ ∑ β, prob (restrSet (Jf β) H β) :=
            sum_le_sum fun β _ =>
              prob_anti (restrSet_mono (subset_biUnion_of_mem Jf (mem_univ β)) H β)
        _ < ∑ β, t β := sum_lt_sum_of_nonempty univ_nonempty fun β _ => hJfp β
        _ ≤ ∑ β, (p β + η) := sum_le_sum fun β _ => htp β
        _ = (∑ β, p β) + 2 ^ #H * η := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
        _ = (prob I + η) * 2 ^ #H := by rw [← hI₀, hpr]; ring
        _ < α * 2 ^ #H := mul_lt_mul_of_pos_right hlt h2

theorem finds_exists (w : ℕ) : ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ s, Finds w α s := by
  induction w with
  | zero => exact fun α h₀ h₁ => ⟨1, finds_zero h₀ h₁⟩
  | succ w ih => exact fun α h₀ _ => finds_succ w ih h₀

/-- Theorem 12.2. -/
theorem locality_proof (w : ℕ) {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : ∃ s, 1 ≤ s ∧ Local w α s := by
  obtain ⟨s, hs⟩ := finds_exists w α h₀ h₁
  exact ⟨max s 1, le_max_right _ _, local_of_finds (hs.mono (le_max_left _ _))⟩

end FiniteMath.Verification.CubeSectionThresholds.Thr
