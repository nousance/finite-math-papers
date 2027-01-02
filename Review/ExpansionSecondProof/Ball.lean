module

public import Review.ExpansionSecondProof.Char
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section

/-! # Sumsets without a translate of a cyclic group, and balls of frequencies -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Pointwise Classical

/-- If no translate of the multiples of a nonzero element stays in U, sums of sets that stay
in U grow as over the integers. -/
theorem card_add_ge {G : Type*} [AddCommGroup G] [DecidableEq G] (U : Set G)
    (hU : ∀ g : G, g ≠ 0 → ∀ x, ∃ k : ℕ, x + k • g ∉ U) (S T : Finset G)
    (hS : S.Nonempty) (hT : T.Nonempty) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) :
    S.card + T.card ≤ (S + T).card + 1 := by
  induction hn : T.card using Nat.strong_induction_on generalizing S T with
  | _ n ih =>
  subst hn
  by_cases h1 : T.card = 1
  · obtain ⟨t, rfl⟩ := card_eq_one.mp h1
    rw [card_add_singleton, card_singleton]
  have h2 : 1 < T.card := lt_of_le_of_ne (card_pos.mpr hT) (Ne.symm h1)
  by_cases hstab : ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s - t₁ + t₂ ∈ S
  · exfalso
    obtain ⟨t₁, h₁, t₂, h₂, hne⟩ := one_lt_card.mp h2
    obtain ⟨s, hs⟩ := hS
    have hall (k : ℕ) : s + k • (t₂ - t₁) ∈ S := by
      induction k with
      | zero => simpa using hs
      | succ k hk =>
        have := hstab _ hk t₁ h₁ t₂ h₂
        convert this using 1
        rw [succ_nsmul]
        abel
    obtain ⟨k, hk⟩ := hU (t₂ - t₁) (sub_ne_zero.mpr hne.symm) (s + t₁)
    apply hk
    rw [add_right_comm]
    exact h _ (hall k) t₁ h₁
  · push Not at hstab
    obtain ⟨s, hs, t₁, h₁, t₂, h₂, hout⟩ := hstab
    let x := s - t₁
    let S' := S ∪ T.image (x + ·)
    let T' := T.filter fun t => x + t ∈ S
    have hT' : T'.Nonempty := ⟨t₁, mem_filter.mpr ⟨h₁, by simpa [x] using hs⟩⟩
    have hlt : T'.card < T.card := card_lt_card (filter_ssubset.mpr ⟨t₂, h₂, hout⟩)
    have hcard : S'.card + T'.card = S.card + T.card := by
      have hi : S ∩ T.image (x + ·) = T'.image (x + ·) := by
        ext y
        simp only [mem_inter, mem_image, T', mem_filter]
        constructor
        · rintro ⟨hy, t, ht, rfl⟩
          exact ⟨t, ⟨ht, hy⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hy⟩, rfl⟩
          exact ⟨hy, t, ht, rfl⟩
      have := card_union_add_card_inter S (T.image (x + ·))
      rw [hi, card_image_of_injective _ (add_right_injective x),
        card_image_of_injective _ (add_right_injective x)] at this
      exact this
    have hsub : S' + T' ⊆ S + T := by
      intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
      obtain ⟨hb, hb'⟩ := mem_filter.mp hb
      rcases mem_union.mp ha with ha | ha
      · exact add_mem_add ha hb
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
        rw [mem_add]
        exact ⟨x + b, hb', t, ht, by abel⟩
    have := ih _ hlt S' T' (hS.mono subset_union_left) hT' (by
      intro a ha b hb
      obtain ⟨c, hc, d, hd, e⟩ := mem_add.mp (hsub (add_mem_add ha hb))
      rw [← e]
      exact h c hc d hd) rfl
    have := card_le_card hsub
    omega

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]

/-- The squared length of a frequency h tested against the vector v. -/
def ball (v : ι → ZMod q) (h : ZMod q) : ℝ := ∑ i, sn (h * v i)

/-- Every nonzero frequency moves at least L coordinates of v. -/
def Wide (L : ℝ) (v : ι → ZMod q) : Prop :=
  ∀ g : ZMod q, g ≠ 0 → L ≤ ((univ.filter fun i => g * v i ≠ 0).card : ℝ)

theorem ball_nonneg (v : ι → ZMod q) (h : ZMod q) : 0 ≤ ball v h :=
  sum_nonneg fun _ _ => sn_nonneg _

@[simp] theorem ball_zero (v : ι → ZMod q) : ball v 0 = 0 := by simp [ball]

theorem ball_add_le (v : ι → ZMod q) (g h : ZMod q) :
    Real.sqrt (ball v (g + h)) ≤ Real.sqrt (ball v g) + Real.sqrt (ball v h) := by
  unfold ball
  simp only [add_mul]
  exact sqrt_sum_sn_add_le univ _ _

theorem ball_add_le_of {v : ι → ZMod q} {g h : ZMod q} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ball v g ≤ a ^ 2) (hh : ball v h ≤ b ^ 2) : ball v (g + h) ≤ (a + b) ^ 2 := by
  have h₁ := ball_add_le v g h
  have h₂ : Real.sqrt (ball v g) ≤ a := (Real.sqrt_le_sqrt hg).trans_eq (Real.sqrt_sq ha)
  have h₃ : Real.sqrt (ball v h) ≤ b := (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq hb)
  rw [← Real.sqrt_le_left (by positivity)]
  linarith

/-- A ball of small radius contains no translate of the multiples of a nonzero element. -/
theorem ball_escape {L R : ℝ} {v : ι → ZMod q} (hv : Wide L v) (hR : R < L / 2)
    (g : ZMod q) (hg : g ≠ 0) (x : ZMod q) : ∃ k : ℕ, x + k • g ∉ {h | ball v h ≤ R} := by
  by_contra! hall
  let n := addOrderOf g
  have hn : 0 < n := addOrderOf_pos g
  have hng : n • g = 0 := addOrderOf_nsmul_eq_zero g
  have h₁ : ∑ k ∈ range n, ball v (x + k • g) ≤ n * R := by
    refine (sum_le_sum fun k _ => hall k).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h₂ : (n : ℝ) / 2 * L ≤ ∑ k ∈ range n, ball v (x + k • g) := by
    unfold ball
    rw [sum_comm]
    calc (n : ℝ) / 2 * L ≤ n / 2 * ((univ.filter fun i => g * v i ≠ 0).card : ℝ) :=
          mul_le_mul_of_nonneg_left (hv g hg) (by positivity)
      _ = ∑ i ∈ univ.filter (fun i => g * v i ≠ 0),
            ∑ k ∈ range n, sn ((x + k • g) * v i) := by
          rw [sum_congr rfl fun i hi => ?_, sum_const, nsmul_eq_mul, mul_comm]
          have := sum_sn_multiples (a := x * v i) hng (mem_filter.mp hi).2
          simpa only [add_mul, nsmul_eq_mul] using this
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => sum_nonneg fun _ _ => sn_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := h₂.trans h₁
  nlinarith

/-- The iterated sums of a ball. -/
theorem ball_iterate {L R : ℝ} {v : ι → ZMod q} (hv : Wide L v) (hR₀ : 0 ≤ R) {k : ℕ}
    (hk : 1 ≤ k) (hR : ((k : ℝ) * R) ^ 2 < L / 2) :
    k * ((univ.filter fun h => ball v h ≤ R ^ 2).card - 1) + 1 ≤
      (univ.filter fun h => ball v h ≤ ((k : ℝ) * R) ^ 2).card := by
  set H := univ.filter fun h => ball v h ≤ R ^ 2
  have h0 : (0 : ZMod q) ∈ H := mem_filter.mpr ⟨mem_univ _, by simp; positivity⟩
  have hHpos : 1 ≤ H.card := card_pos.mpr ⟨0, h0⟩
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ S : Finset (ZMod q), S.Nonempty ∧
      (∀ h ∈ S, ball v h ≤ ((j : ℝ) * R) ^ 2) ∧ j * (H.card - 1) + 1 ≤ S.card := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨H, ⟨0, h0⟩, fun h hh => ?_, by omega⟩
      simpa using (mem_filter.mp hh).2
    | succ j hj ih =>
      intro hjk
      obtain ⟨S, hS, hb, hc⟩ := ih (by omega)
      have hsum : ∀ s ∈ S, ∀ t ∈ H, ball v (s + t) ≤ (((j + 1 : ℕ) : ℝ) * R) ^ 2 := by
        intro s hs t ht
        have := ball_add_le_of (by positivity) hR₀ (hb s hs) (mem_filter.mp ht).2
        convert this using 2
        push_cast; ring
      have hle : (((j + 1 : ℕ) : ℝ) * R) ^ 2 ≤ ((k : ℝ) * R) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hR₀) 2
      have := card_add_ge {h | ball v h ≤ (((j + 1 : ℕ) : ℝ) * R) ^ 2}
        (ball_escape hv (hle.trans_lt hR)) S H hS ⟨0, h0⟩ hsum
      refine ⟨S + H, hS.add ⟨0, h0⟩, ?_, ?_⟩
      · intro h hh
        obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.mp hh
        exact hsum s hs t ht
      · have e : (j + 1) * (H.card - 1) = j * (H.card - 1) + (H.card - 1) := by ring
        omega
  obtain ⟨S, _, hb, hc⟩ := key k hk le_rfl
  exact hc.trans (card_le_card fun h hh => mem_filter.mpr ⟨mem_univ _, hb h hh⟩)

/-- Doubling: the ball of radius t is almost twice as large as the ball of radius t/4. -/
theorem ball_double {L t : ℝ} {v : ι → ZMod q} (hv : Wide L v) (ht₀ : 0 ≤ t) (ht : t < L / 2) :
    2 * ((univ.filter fun h => ball v h ≤ t / 4).card : ℝ) - 1 ≤
      ((univ.filter fun h => ball v h ≤ t).card : ℝ) := by
  have e : ((2 : ℕ) * (Real.sqrt t / 2)) ^ 2 = t := by
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sq_sqrt ht₀]
  have e' : (Real.sqrt t / 2) ^ 2 = t / 4 := by
    rw [div_pow, Real.sq_sqrt ht₀]; norm_num
  have := ball_iterate hv (R := Real.sqrt t / 2) (by positivity) (k := 2) (by norm_num)
    (by rw [e]; exact ht)
  rw [e, e'] at this
  have hpos : 1 ≤ (univ.filter fun h => ball v h ≤ t / 4).card :=
    card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp; positivity⟩⟩
  have h2 : 2 * (univ.filter fun h => ball v h ≤ t / 4).card ≤
      (univ.filter fun h => ball v h ≤ t).card + 1 := by omega
  have h3 : (2 : ℝ) * (univ.filter fun h => ball v h ≤ t / 4).card ≤
      (univ.filter fun h => ball v h ≤ t).card + 1 := by exact_mod_cast h2
  linarith

end FiniteMath.SecondTerm
end
