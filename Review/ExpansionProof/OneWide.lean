module

public import Review.ExpansionProof.OneWideLocal
public import Review.ExpansionProof.OneWideLong
public import Review.ExpansionProof.OneSupport

@[expose] public section

/-! # One tail at a fixed row defect and all larger column defects -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Filter Expansion
open scoped Classical

variable {D : Bool} {θ T r p q : ℝ} {m n a b t s : ℕ}

/-- Signed error for row deficiency at least k, also when k exceeds the height. -/
def rowGap (D : Bool) (θ : ℝ) (m n k : ℕ) (ρ δ : ℝ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank + k ≤ m) -
    Z D θ m k n ρ (pos ρ δ) (neg ρ δ)

theorem rowGap_zero (D : Bool) (θ : ℝ) (n : ℕ) (ρ δ : ℝ) (h : m < a) :
    rowGap D θ m n a ρ δ = 0 := by
  have hZ : Z D θ m a n ρ (pos ρ δ) (neg ρ δ) = 0 := by
    apply sum_eq_zero
    intro i _
    have := (space_listed i).2.1
    omega
  have hf : (fun x : Sample m n => (realMat x).rank + a ≤ m) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (by omega))
  rw [rowGap, hf, prob_false, hZ, sub_self]

theorem rowGap_add (D : Bool) (θ : ℝ) (t a n : ℕ) (ρ δ : ℝ) :
    rowGap D θ (t+a) n a ρ δ =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample (t+a) n => (realMat x).rank ≤ t) -
        Z D θ (t+a) a n ρ (pos ρ δ) (neg ρ δ) := by
  simp only [rowGap, Nat.add_le_add_iff_right]

theorem double_cost {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hcθ : c < θ) (hdθ : d < θ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < θ ∧ ∀ᶠ n : ℕ in atTop, c^n + d^n ≤ γ^n := by
  obtain ⟨γ, hγ, hγθ⟩ := exists_between (max_lt hcθ hdθ)
  have hpos : 0 < max c d := hc.trans_le (le_max_left _ _)
  refine ⟨γ, hpos.trans hγ, hγθ, ?_⟩
  filter_upwards [Square.eventually_poly_mul_pow hpos.le hγ 2 0] with n hn
  rw [pow_zero, mul_one, two_mul] at hn
  exact (add_le_add (pow_le_pow_left₀ hc.le (le_max_left _ _) _)
    (pow_le_pow_left₀ hd.le (le_max_right _ _) _)).trans hn.le

private theorem local_and_long (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) {u : ℕ}
    (hu : u ≤ s) (z : ℝ) :
    |prob r p q (fun x : Sample (t+a) n => (realMat x).rank ≤ t) - z| ≤
      |prob r p q (fun x : Sample (t+a) n => (realMat x).rank ≤ t ∧ rowLocal a s x) - z| +
        prob r p q (longEvent (m := t+a) (l := n) t u) := by
  let R := fun x : Sample (t+a) n => (realMat x).rank ≤ t
  let W := fun x : Sample (t+a) n => R x ∧ rowLocal a s x
  let L := longEvent (m := t+a) (l := n) t u
  have hl : prob r p q W ≤ prob r p q R := prob_mono hr hp hq fun _ h => h.1
  have hr' : prob r p q R ≤ prob r p q W + prob r p q L := by
    refine le_trans (prob_mono hr hp hq ?_) (prob_or_le hr hp hq W L)
    intro x hx
    by_cases h : rowLocal a s x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (long_of_no_witness hx (mt (rowLocal_mono hu) h))
  have ht := abs_sub_le (prob r p q R) (prob r p q W) z
  rw [abs_of_nonneg (sub_nonneg.mpr hl), add_comm (prob r p q R - prob r p q W)] at ht
  exact ht.trans (add_le_add le_rfl (sub_le_iff_le_add'.mpr hr'))

/-- The rank target can be bounded or grow. The law window and rate
do not depend on it or on how many columns exceed the minimum. -/
theorem wide_tail (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (D : Bool)
    (hθ : (1/2:ℝ)^b < θ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T →
      (D = true ∨ ρ = 0) → ∀ m : ℕ, m+b ≤ n+a →
        |rowGap D θ m n a ρ δ| ≤ γ^n := by
  obtain ⟨u, c, w, _, hc, hcθ, hw, hlong⟩ := wide_long a b ha hb T hθ
  obtain ⟨S, hS⟩ := wide_local a ha T D (lt_trans (by positivity) hθ)
  obtain ⟨d, v, hd, hdθ, hv, hlocal⟩ := hS (max u S) (le_max_right _ _)
  obtain ⟨γ, hγ, hγθ, he⟩ := double_cost hd hc hdθ hcθ
  refine ⟨γ, min (min v w) 1, hγ, hγθ, lt_min (lt_min hv hw) zero_lt_one,
    min_le_right _ _, ?_⟩
  filter_upwards [hlong, hlocal, he, Square.eventually_bias_small T]
    with n hl hn hm hs ρ δ hρ hρε hδ hD m hmn
  rcases lt_or_ge m a with h | h
  · rw [rowGap_zero D θ n ρ δ h, abs_zero]
    exact pow_nonneg hγ.le _
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨hρ', hρ₁⟩ := le_min_iff.mp hρε
  obtain ⟨hρv, hρw⟩ := le_min_iff.mp hρ'
  rw [rowGap_add]
  refine (local_and_long hρ (pos_nonneg hρ₁ (hs δ hδ))
    (neg_nonneg hρ₁ (hs δ hδ)) (le_max_left u S) _).trans ?_
  exact (add_le_add (hn t (by omega) ρ δ hρ hρv hδ hD)
    (hl t (by omega) ρ δ hρ hρw hδ)).trans hm

end FiniteMath.Boundary.OneSide
end
