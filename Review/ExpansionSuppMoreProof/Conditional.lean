module

public import Review.ExpansionSuppMoreProof.Compare

@[expose] public section

/-! # A placed witness forces the exact rank and excludes the listed witnesses -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℝ}

section Union

theorem pr_union_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {A B C : Set (Supp.S.Draw m n)}
    (h : ∀ x ∈ A, x ∈ B ∨ x ∈ C) : Supp.S.pr ρ δ A ≤ Supp.S.pr ρ δ B + Supp.S.pr ρ δ C := by
  unfold Supp.S.pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hl := Supp.S.law_nonneg h0 h1 hδ x
  by_cases ha : x ∈ A
  · rcases h x ha with hb | hc
    · rw [ite_eq_left ha, ite_eq_left hb]
      split <;> linarith
    · rw [ite_eq_left ha, ite_eq_left hc]
      split <;> linarith
  · rw [ite_eq_right ha]
    split <;> split <;> linarith

theorem pr_sum_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {ι : Type} (F : Finset ι)
    {A : Set (Supp.S.Draw m n)} (E : ι → Set (Supp.S.Draw m n)) (h : ∀ x ∈ A, ∃ i ∈ F, x ∈ E i) :
    Supp.S.pr ρ δ A ≤ ∑ i ∈ F, Supp.S.pr ρ δ (E i) := by
  unfold Supp.S.pr
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hl := Supp.S.law_nonneg h0 h1 hδ x
  have hp : ∀ i ∈ F, 0 ≤ if x ∈ E i then Supp.S.law ρ δ x else 0 := fun i _ => by split <;> linarith
  by_cases ha : x ∈ A
  · obtain ⟨i, hi, hx⟩ := h x ha
    rw [ite_eq_left ha]
    refine le_trans ?_ (single_le_sum hp hi)
    rw [ite_eq_left hx]
  · rw [ite_eq_right ha]
    exact sum_nonneg hp

end Union

/-- The right sides which can hold together with a placed witness. -/
def rights (n d : ℕ) : Finset (Core.Space n) := strict n d ∪ strict n (d+1)

/-- A matrix which satisfies the plane H at the cutoff is good, or has a smaller rank or a
listed witness on the other side. -/
theorem cover {H : V.Plane m} (hd : finrank ℝ H = d) (hm : fair (Supp.perp H) = cutoff d)
    {x : Supp.S.Draw m n} (hx : occurs (Supp.perp H) (Supp.S.flip x)) :
    x ∈ {x | Supp.S.leftKernel x = H} ∩ (Supp.S.union (Supp.S.full d m n))ᶜ ∨
    x ∈ Supp.S.target false (d+1) m n ∩ (Supp.S.union (Supp.S.full (d+1) m n))ᶜ ∨
    (∃ W ∈ strict m (d+1), occurs W (Supp.S.flip x)) ∨
    (m = n ∧ ∃ K ∈ rights n d, occurs K (transpose (Supp.S.flip x))) := by
  have hf : finrank ℝ (Supp.perp H) + d = m := Supp.finrank_perp_iff.mpr hd
  have hr : (Supp.S.real x).rank ≤ finrank ℝ (Supp.perp H) := by
    rw [← Supp.S.real_flip]
    exact rank_le_of_occurs hx
  by_cases he : (Supp.S.real x).rank + d = m
  · have hU := Supp.S.column_unique he hf.le hx
    by_cases hu : x ∈ Supp.S.union (Supp.S.full d m n)
    · obtain ⟨w, hw, hh⟩ := hu
      cases w with
      | inl K =>
        have hs := mem_strict.mp (Supp.S.mem_listed.mp hw)
        have := Supp.S.column_unique he hs.2.1.le (Supp.S.holds_inl.mp hh)
        rw [this, ← hU, hm] at hs
        exact absurd hs.2.2 (lt_irrefl _)
      | inr K =>
        obtain ⟨hmn, hw⟩ : m = n ∧ K ∈ Supp.S.listed n d := hw
        exact Or.inr (Or.inr (Or.inr ⟨hmn, _, mem_union_left _ (Supp.S.mem_listed.mp hw),
          Supp.S.holds_inr.mp hh⟩))
    · refine Or.inl ⟨?_, hu⟩
      exact Supp.perp_injective hU.symm
  · have ht : x ∈ Supp.S.target false (d+1) m n := by
      change (Supp.S.real x).rank + (d+1) ≤ m
      omega
    by_cases hu : x ∈ Supp.S.union (Supp.S.full (d+1) m n)
    · obtain ⟨w, hw, hh⟩ := hu
      cases w with
      | inl K => exact Or.inr (Or.inr (Or.inl ⟨_, Supp.S.mem_listed.mp hw, Supp.S.holds_inl.mp hh⟩))
      | inr K =>
        obtain ⟨hmn, hw⟩ : m = n ∧ K ∈ Supp.S.listed n (d+1) := hw
        exact Or.inr (Or.inr (Or.inr ⟨hmn, _, mem_union_right _ (Supp.S.mem_listed.mp hw),
          Supp.S.holds_inr.mp hh⟩))
    · exact Or.inr (Or.inl ⟨ht, hu⟩)

/-- The union bound for the bad part. -/
theorem bad_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) {H : V.Plane m} (hd : finrank ℝ H = d)
    (hm : fair (Supp.perp H) = cutoff d) :
    power n ρ δ (Supp.perp H) ≤
      Supp.S.pr ρ δ ({x : Supp.S.Draw m n | Supp.S.leftKernel x = H} ∩
        (Supp.S.union (Supp.S.full d m n))ᶜ) +
      (Supp.S.pr ρ δ (Supp.S.target false (d+1) m n ∩ (Supp.S.union (Supp.S.full (d+1) m n))ᶜ) +
      (∑ W ∈ strict m (d+1), power n ρ δ (Supp.perp H ⊓ W) +
        if m = n then ∑ K ∈ rights n d, prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample m n => occurs (Supp.perp H) x ∧ occurs K (transpose x)) else 0)) := by
  have e : power n ρ δ (Supp.perp H) =
      Supp.S.pr ρ δ {x : Supp.S.Draw m n | occurs (Supp.perp H) (Supp.S.flip x)} := by
    rw [Supp.S.pr_eq ρ δ _ (occurs (Supp.perp H)) fun x => Iff.rfl, prob_occurs, power]
  rw [e]
  let A : Set (Supp.S.Draw m n) := {x | occurs (Supp.perp H) (Supp.S.flip x)}
  let L : Set (Supp.S.Draw m n) := {x | x ∈ A ∧ ∃ W ∈ strict m (d+1), occurs W (Supp.S.flip x)}
  let Q : Set (Supp.S.Draw m n) :=
    {x | x ∈ A ∧ m = n ∧ ∃ K ∈ rights n d, occurs K (transpose (Supp.S.flip x))}
  refine (pr_union_le h0 h1 hδ (C := (Supp.S.target false (d+1) m n ∩
    (Supp.S.union (Supp.S.full (d+1) m n))ᶜ) ∪ (L ∪ Q)) fun x hx => ?_).trans (add_le_add le_rfl
    ((pr_union_le h0 h1 hδ fun x hx => hx).trans (add_le_add le_rfl
      ((pr_union_le h0 h1 hδ fun x hx => hx).trans (add_le_add ?_ ?_)))))
  · rcases cover hd hm hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, h⟩))
  · refine (pr_sum_le h0 h1 hδ (strict m (d+1))
      (fun W => {x | occurs (Supp.perp H ⊓ W) (Supp.S.flip x)}) ?_).trans (sum_le_sum fun W _ => ?_)
    · rintro x ⟨hx, W, hW, ho⟩
      exact ⟨W, hW, fun i => ⟨hx i, ho i⟩⟩
    · rw [Supp.S.pr_eq ρ δ _ (occurs (Supp.perp H ⊓ W)) fun x => Iff.rfl, prob_occurs, power]
  · by_cases hmn : m = n
    · rw [ite_eq_left hmn]
      refine (pr_sum_le h0 h1 hδ (rights n d)
        (fun K => {x | occurs (Supp.perp H) (Supp.S.flip x) ∧ occurs K (transpose (Supp.S.flip x))})
        ?_).trans (sum_le_sum fun K _ => ?_)
      · rintro x ⟨hx, -, K, hK, ho⟩
        exact ⟨K, hK, hx, ho⟩
      · rw [Supp.S.pr_eq ρ δ _ (fun x => occurs (Supp.perp H) x ∧ occurs K (transpose x)) fun x => Iff.rfl]
    · rw [ite_eq_right hmn]
      refine le_of_eq (sum_eq_zero fun x _ => ite_eq_right fun h => hmn h.2.1)

/-- A family of bounded support in which every member has a small probability. -/
theorem sum_small (S : ℕ) {γ θ : ℝ} (hγ : 0 < γ) (h : γ < θ) : ∀ᶠ n : ℕ in atTop,
    ∀ {m : ℕ}, m ≤ n → ∀ (F : Finset (Core.Space m)) (f : Core.Space m → ℝ),
      (∀ W ∈ F, closed true W ∧ (active W).card ≤ S ∧ 0 ≤ f W ∧ f W ≤ γ^n) → ∑ W ∈ F, f W ≤ θ^n := by
  filter_upwards [Square.eventually_poly_mul_pow hγ.le h
    (((S+1:ℕ):ℝ) * UpperBounds.countFactor S) S, eventually_gt_atTop 0] with n hn hn0 m hm F f hF
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  refine (le_abs_self _).trans ((UpperBounds.support_sum (S := S) hn0 hm
    (by positivity : 0 ≤ (n:ℝ)^S * γ^n) F _ fun W hW => ?_).trans (le_of_eq_of_le ?_ hn.le))
  · obtain ⟨h1, h2, h3, h4⟩ := hF W hW
    refine ⟨h1, h2, ?_⟩
    rw [abs_of_nonneg h3]
    exact mul_le_mul (pow_le_pow_right₀ hn1 h2) h4 h3 (by positivity)
  · ring

/-- Matrices of smaller rank without a listed witness at that rank. -/
theorem missed_next (hj : 2 ≤ d+j) (T : ℝ) : ∃ θ w : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      Supp.S.missed false (d+1) j n ρ δ ≤ 3 * θ^n := by
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  have hcc : cutoff (d+1) = cutoff d / 2 := by
    unfold cutoff
    rw [pow_succ _ (d+1)]
    ring
  obtain ⟨K, w₁, hK, hw₁, h₁⟩ := relative (d+1) j (Nat.succ_pos d) (by omega) T
  obtain ⟨w₂, hw₂, h₂⟩ := Supp.main_upper (d+1) j (ε := cutoff d / 4) (by positivity) T
  obtain ⟨K', w₃, hK', hw₃, hw₃', h₃⟩ := Supp.overlap_small (d := d+1) (j := j) (Nat.succ_pos d) (by omega) T
  refine ⟨3/4 * cutoff d, min w₁ (min w₂ w₃), by positivity, by linarith, by positivity, ?_⟩
  have hsmall : ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^(-rate (d+1)) ≤ 1 := by
    intro K
    have ht := ((tendsto_rpow_neg_atTop (rate_pos (d+1))).comp tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds one_pos)
  filter_upwards [h₁, h₂, h₃, hsmall K, hsmall K', Square.eventually_bias_small T, eventually_ge_atTop 1]
    with n g₁ g₂ g₃ g₄ g₅ g₆ hn ρ δ h0 hw hδ
  simp only [le_min_iff] at hw
  obtain ⟨k1, k2, k3⟩ := hw
  have hδ' := g₆ δ hδ
  have k0 := k3.trans hw₃'
  obtain ⟨hM, htail, -⟩ := g₁ ρ δ h0 k1 hδ
  have ho := (g₃ ρ δ h0 k3 hδ).2
  have he := (Supp.S.excess (d := d+1) (j := j) hn h0 k0 hδ' false).2
  have hle := Supp.S.overlap_le (d := d+1) (j := j) hn h0 k0 hδ'
  rw [Supp.S.remainder_eq] at he
  change Supp.S.missed false (d+1) j n ρ δ - tailR (d+1) j n ρ δ ≤ _ at he
  have ht : tailR (d+1) j n ρ δ ≤ 2 * main (d+1) j n ρ δ := by
    have h := (le_abs_self _).trans (htail.trans g₄)
    have : tailR (d+1) j n ρ δ / main (d+1) j n ρ δ ≤ 2 := by linarith
    rwa [div_le_iff₀ hM] at this
  have ho' := ho.trans (mul_le_of_le_one_left hM.le g₅)
  have hmu := (g₂ ρ δ h0 k2 hδ).trans (pow_le_pow_left₀ (by rw [hcc]; positivity)
    (show cutoff (d+1) + cutoff d / 4 ≤ 3/4 * cutoff d by rw [hcc]; linarith) n)
  linarith

/-- A space of the next deficiency with full mass on the solutions of H is the copy system
spanned by the sign solutions. -/
theorem heavy {U W : Core.Space m} (hU : fair U = cutoff d) (hW : W ∈ strict m (d+1))
    (h : ¬ fair (U ⊓ W) < cutoff d) : W ∈ copies m d ∧ W = Core.signSpan U ∧ active U ⊆ active W := by
  have h := not_lt.mp h
  have hle : fair (U ⊓ W) ≤ fair W := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (Core.accepted_mono inf_le_right))) (by positivity)
  have hc : W ∈ copies m d := copies_iff.mpr ⟨(mem_strict.mp hW).2.1, h.trans hle⟩
  have hs : Core.signSpan W = W := (mem_strict.mp hW).1
  have key : ∀ A : Core.Space m, fair A = cutoff d → U ⊓ W ≤ A → Core.accepted (U ⊓ W) = Core.accepted A := by
    intro A hA hl
    refine eq_of_subset_of_card_le (Core.accepted_mono hl) ?_
    rw [← hA, fair, fair, div_le_div_iff_of_pos_right (by positivity)] at h
    exact_mod_cast h
  have e1 := key U hU inf_le_left
  have e2 := key W (fair_copies hc) inf_le_right
  have he : W = Core.signSpan U := by
    rw [← hs, Core.signSpan, Core.signSpan, ← e1, ← e2]
  exact ⟨hc, he, active_anti (he.le.trans (Core.signSpan_le U))⟩

end FiniteMath.Boundary.Expansion.SuppMore.B
end
