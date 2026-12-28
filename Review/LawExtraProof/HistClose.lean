module

public import Review.LawExtraProof.HistFinal

@[expose] public section

/-! The leading terms in the paper's notation, and the existence of admissible letter counts. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

def factor (w z b : ι → ℝ) : ℝ := Real.exp ((normSq w z - normSq w fun x => z x - b x) / 2)

def common (w : ι → ℝ) (k : ℕ) (x : ι) : ℝ := w x ^ (k + 1) / ∑ y, w y ^ (k + 1)

def lawMultiplier (a : ι → F) (w : ι → ℝ) (t : F) : Prop :=
  t ≠ 0 ∧ ∃ σ : ι ≃ ι, (∀ x, w (σ x) = w x) ∧ ∀ x, a (σ x) = t * a x

def leading (a : ι → F) (w : ι → ℝ) (k n : ℕ) (z : ι → ℝ) : ℝ :=
  2 * (n.choose k : ℝ) * zeroMass a w ^ (n * k) * factor w z (fun x => k * (zeroUnit a x - w x)) +
    2 * (Set.ncard {t | lawMultiplier a w t} : ℝ) ^ k * (n.choose (k + 1) : ℝ) *
      (∑ x, w x ^ (k + 1)) ^ n * factor w z (fun x => (k + 1) * (common w k x - w x))

theorem leading_eq {a : ι → F} (ha : Function.Injective a) {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (hs : ∑ x, w x = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2) :
    leading a w k n (dev w n N) = twoTerms a w k n N := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs
  have hz := sum_dev hs hN
  have h1 : zeroMass a w ^ (n * k) * factor w (dev w n N) (fun x => k * (zeroUnit a x - w x)) =
      zeroTerm a w k n N := by
    unfold zeroTerm
    rw [Nat.mul_comm n k]
    by_cases h0 : ∃ i₀, a i₀ = 0
    · obtain ⟨i₀, h0⟩ := h0
      have hu : ∑ x, (k : ℝ) * zeroUnit a x = (k : ℕ) := by
        rw [← mul_sum, sum_eq_single i₀]
        · simp [zeroUnit, h0]
        · intro x _ hx
          exact ite_eq_right fun h => hx (ha (h.trans h0.symm))
        · simp
      rw [expo_eq hw hs hz hu, factor]
      simp only [mul_sub]
    · push Not at h0
      have : zeroMass a w = 0 := sum_eq_zero fun x _ => ite_eq_right (h0 x)
      rw [this, zero_pow (by positivity), zero_mul, zero_mul]
  have h2 : (∑ x, w x ^ (k + 1)) ^ n * factor w (dev w n N) (fun x => (k + 1) * (common w k x - w x)) =
      blockTerm w k n N := by
    have hu : ∑ x, ((k + 1 : ℕ) : ℝ) * tilt w (k + 1) x = ((k + 1 : ℕ) : ℝ) := by
      have hc : 0 < ∑ x, w x ^ (k + 1) := sum_pos (fun x _ => pow_pos (hw x) _) univ_nonempty
      rw [← mul_sum]
      unfold tilt
      rw [← sum_div, div_self hc.ne', mul_one]
    unfold blockTerm
    rw [expo_eq hw hs hz hu, factor]
    simp only [mul_sub, common, tilt, Nat.cast_add, Nat.cast_one]
  unfold leading twoTerms
  rw [← h1, ← h2]
  unfold JSS.Multiplicity.symmetryCount JSS.Multipliers.IsLawMultiplier lawMultiplier
  ring

theorem near_exists {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) :
    ∀ᶠ n : ℕ in atTop, ∃ N, Near w 1 n N := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs
  obtain ⟨x₀⟩ := hne
  filter_upwards [eventually_ge_atTop (Fintype.card ι), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcard : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
  let f : ι → ℕ := fun x => ⌊(n : ℝ) ^ 2 * w x⌋₊
  have hy (x : ι) : 0 ≤ (n : ℝ) ^ 2 * w x := mul_nonneg (by positivity) (hw x).le
  have hf (x : ι) : (f x : ℝ) ≤ (n : ℝ) ^ 2 * w x ∧ (n : ℝ) ^ 2 * w x - 1 ≤ f x :=
    ⟨Nat.floor_le (hy x), (Nat.sub_one_lt_floor _).le⟩
  have htot : ∑ x, (n : ℝ) ^ 2 * w x = (n : ℝ) ^ 2 := by rw [← mul_sum, hs, mul_one]
  have htot' : (n : ℝ) ^ 2 * w x₀ + ∑ x ∈ univ.erase x₀, (n : ℝ) ^ 2 * w x = (n : ℝ) ^ 2 := by
    rw [add_sum_erase univ (fun x => (n : ℝ) ^ 2 * w x) (mem_univ x₀), htot]
  have hle : ∑ x ∈ univ.erase x₀, (f x : ℝ) ≤ ∑ x ∈ univ.erase x₀, (n : ℝ) ^ 2 * w x :=
    sum_le_sum fun x _ => (hf x).1
  have hge : ∑ x ∈ univ.erase x₀, (n : ℝ) ^ 2 * w x - Fintype.card ι ≤ ∑ x ∈ univ.erase x₀, (f x : ℝ) := by
    have h1 : ∑ x ∈ univ.erase x₀, ((n : ℝ) ^ 2 * w x - 1) ≤ ∑ x ∈ univ.erase x₀, (f x : ℝ) :=
      sum_le_sum fun x _ => (hf x).2
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : (#(univ.erase x₀) : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (card_erase_le).trans card_univ.le
    linarith
  have hsub : ∑ x ∈ univ.erase x₀, f x ≤ n ^ 2 := by
    have : ∑ x ∈ univ.erase x₀, (f x : ℝ) ≤ (n : ℝ) ^ 2 := by linarith [hy x₀]
    exact_mod_cast this
  refine ⟨Function.update f x₀ (n ^ 2 - ∑ x ∈ univ.erase x₀, f x), ?_, fun x => ?_⟩
  · rw [← add_sum_erase univ _ (mem_univ x₀), Function.update_self]
    have : ∑ x ∈ univ.erase x₀, Function.update f x₀ (n ^ 2 - ∑ x ∈ univ.erase x₀, f x) x =
        ∑ x ∈ univ.erase x₀, f x :=
      sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
    rw [this]
    omega
  · unfold dev
    rw [abs_div, abs_of_pos hn', div_le_one hn', abs_le]
    by_cases hx : x = x₀
    · subst hx
      rw [Function.update_self, Nat.cast_sub hsub]
      push_cast
      constructor <;> linarith
    · rw [Function.update_of_ne hx]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      constructor <;> linarith [(hf x).1, (hf x).2]

theorem leading_asymptotics [Algebra ℚ F] {a : ι → F} (ha : Function.Injective a)
    {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hnu : ∃ x y, w x ≠ w y)
    {k : ℕ} (hk : 0 < k) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N →
      0 < leading a w k n (dev w n N) ∧
      |prescribed N (Tail a k : Mat n ι → Prop) - leading a w k n (dev w n N)| ≤
        ε * leading a w k n (dev w n N) ∧
      |prescribed N (Exact a k : Mat n ι → Prop) - leading a w k n (dev w n N)| ≤
        ε * leading a w k n (dev w n N) := by
  obtain ⟨x, y, hxy⟩ := hnu
  have : Nontrivial ι := ⟨x, y, fun h => hxy (congrArg w h)⟩
  filter_upwards [prescribed_asymptotics ha hw hs ⟨x, y, hxy⟩ hk B hε, eventually_gt_atTop 0]
    with n h hn N hN
  rw [leading_eq ha hw hs hk hn hN.1]
  exact h N hN

end FiniteMath.LawHistogram
