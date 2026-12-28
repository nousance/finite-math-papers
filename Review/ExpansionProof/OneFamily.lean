module

public import Review.ExpansionProof.OneWide

@[expose] public section

/-! # Uniformity over all positive row defects -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter Expansion
open scoped Classical

/-- One law window, exponential rate and dimension threshold for a
family of estimates. The last argument bounds their absolute errors. -/
def Uniform (D : Bool) (θ T : ℝ) (P : ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ γ ε : ℝ, 0 < γ ∧ γ < θ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T →
      (D = true ∨ ρ = 0) → ∀ z : ℝ, γ^n ≤ z → P n ρ δ z

variable {D : Bool} {θ T : ℝ} {m n a b : ℕ}

/-- Take a maximum over a bounded family before quantifying over n. -/
theorem Uniform.finite (hθ : 0 < θ) {P : ℕ → ℕ → ℝ → ℝ → ℝ → Prop} (b : ℕ)
    (h : ∀ a, 0 < a → a ≤ b → Uniform D θ T (P a)) :
    Uniform D θ T (fun n ρ δ z => ∀ a, 0 < a → a ≤ b → P a n ρ δ z) := by
  induction b with
  | zero =>
    obtain ⟨γ, hγ, hγθ⟩ := exists_between hθ
    exact ⟨γ, 1, hγ, hγθ, zero_lt_one, le_rfl,
      Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ ha hb => (ha.not_ge hb).elim⟩
  | succ b ih =>
    obtain ⟨c,v,hc,hcθ,hv,hv',hprev⟩ := ih (fun a ha hb => h a ha (by omega))
    obtain ⟨d,w,hd,hdθ,hw,_,hlast⟩ := h (b+1) (by omega) le_rfl
    refine ⟨max c d, min v w, hc.trans_le (le_max_left _ _), max_lt hcθ hdθ,
      lt_min hv hw, (min_le_left _ _).trans hv', ?_⟩
    filter_upwards [hprev, hlast] with n hn ht ρ δ hρ hρε hδ hD z hz a ha hb
    obtain ⟨hρv,hρw⟩ := le_min_iff.mp hρε
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact ht ρ δ hρ hρw hδ hD z ((pow_le_pow_left₀ hd.le (le_max_right _ _) _).trans hz)
    · exact hn ρ δ hρ hρv hδ hD z ((pow_le_pow_left₀ hc.le (le_max_left _ _) _).trans hz)
        a ha (by omega)

/-- For defects at least b there is no admissible term. Restricting to
t+b rows then reduces all those ranks to the same empty-list estimate. -/
theorem reduce_large {t : ℕ} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hp : 0 ≤ pos ρ δ) (hn : 0 ≤ neg ρ δ)
    (hθ : (1/2:ℝ)^b < θ) (hba : b ≤ a) :
    |rowGap D θ (t+a) n a ρ δ| ≤ |rowGap D θ (t+b) n b ρ δ| := by
  have hθ' := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hba) hθ
  rw [rowGap_add, rowGap_add, Z_above_pivot hθ', Z_above_pivot hθ, sub_zero, sub_zero,
    abs_of_nonneg (prob_nonneg hρ hp hn _), abs_of_nonneg (prob_nonneg hρ hp hn _)]
  exact trim_rows hρ hp hn (pos_neg_sum _ _) (Nat.add_le_add_left hba t)

/-- A single strict error for all heights and row defects. Even when
a exceeds the height the bound holds, since both sides then vanish. -/
theorem all_tails (b : ℕ) (hb : 0 < b) (T : ℝ) (D : Bool) (hθ : (1/2:ℝ)^b < θ) :
    Uniform D θ T (fun n ρ δ z => ∀ m a : ℕ, 0 < a → m+b ≤ n+a →
      |rowGap D θ m n a ρ δ| ≤ z) := by
  let P := fun a n ρ δ z => ∀ m : ℕ, m+b ≤ n+a → |rowGap D θ m n a ρ δ| ≤ z
  have h (a : ℕ) (ha : 0 < a) (_ : a ≤ b) : Uniform D θ T (P a) := by
    obtain ⟨γ, ε, hγ, hγθ, hε, hε', h⟩ := wide_tail a b ha hb T D hθ
    refine ⟨γ, ε, hγ, hγθ, hε, hε', ?_⟩
    filter_upwards [h] with n ht ρ δ hρ hρε hδ hD z hz m hm
    exact (ht ρ δ hρ hρε hδ hD m hm).trans hz
  obtain ⟨γ, ε, hγ, hγθ, hε, hε', hw⟩ := Uniform.finite (P := P)
    (lt_trans (by positivity) hθ) b h
  refine ⟨γ, ε, hγ, hγθ, hε, hε', ?_⟩
  filter_upwards [hw, Square.eventually_bias_small T]
    with n ht hs ρ δ hρ hρε hδ hD z hz m a ha hm
  have hall := ht ρ δ hρ hρε hδ hD z hz
  rcases le_or_gt a b with h | h
  · exact hall a ha h m hm
  rcases lt_or_ge m a with h' | h'
  · rw [rowGap_zero D θ n ρ δ h', abs_zero]
    exact (pow_nonneg hγ.le _).trans hz
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' h'
  have hρ₁ := hρε.trans hε'
  refine (reduce_large hρ (pos_nonneg hρ₁ (hs δ hδ))
    (neg_nonneg hρ₁ (hs δ hδ)) hθ h.le).trans ?_
  exact hall b hb le_rfl (t+b) (by omega)

end FiniteMath.Boundary.OneSide
end
