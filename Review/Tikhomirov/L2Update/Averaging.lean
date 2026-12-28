module

public import Review.Tikhomirov.L2Update.Basic

@[expose] public section

/-!
# The averaging lemma (TeX 1051)

Lemma `l: aux averaging` of Tikhomirov, "Singularity of random Bernoulli
matrices". Let `I` be an integer interval covered by three sets `I₁`, `I₂`, `I₃`
with `δ |I| / 2 ≤ |I₃| ≤ δ |I|`, `|I₂| ≤ δ |I|` and `f ≥ κ + f` on `I₁ × I₃`. Then,
for an integer interval `J` with `|J| ≥ |I|`, the shifts `x ∈ J` for which fewer
than `δ |I| / 4` points `t ∈ I` satisfy `|f t - g (t + x)| ≥ κ / 2` number at most
`64 δ |J|`.

* `farSet f g κ I x`: the points `t ∈ I` with `|f t - g (t + x)| ≥ κ / 2`.
* `card_bad_window_le`: at most `32 δ |I|` bad shifts in any window of `|I|`
  consecutive shifts (the paper's conditional estimate, TeX 1062-1111).
* `card_bad_shift_le`: the lemma.

Neither disjointness of `I₁`, `I₂`, `I₃` nor any summability of `f`, `g` is used,
and no case distinction on `δ` is needed: the window estimate holds for every
`δ > 0`, and `J` is covered by at most `2 |J| / |I|` windows.
-/

namespace Tikhomirov.L2Update

/-- Points `t ∈ I` at which `f` and the shift of `g` by `x` differ by at least `κ / 2`. -/
noncomputable def farSet (f g : ℤ → ℝ) (κ : ℝ) (I : Finset ℤ) (x : ℤ) : Finset ℤ :=
  I.filter (fun t => κ / 2 ≤ |f t - g (t + x)|)

/-- Points `t ∈ I` at which the shift of `g` by `x` is at most `θ`. -/
noncomputable def lowSet (g : ℤ → ℝ) (θ : ℝ) (I : Finset ℤ) (x : ℤ) : Finset ℤ :=
  I.filter (fun t => g (t + x) ≤ θ)

theorem mem_farSet {f g : ℤ → ℝ} {κ : ℝ} {I : Finset ℤ} {x t : ℤ} :
    t ∈ farSet f g κ I x ↔ t ∈ I ∧ κ / 2 ≤ |f t - g (t + x)| :=
  Finset.mem_filter

theorem mem_lowSet {g : ℤ → ℝ} {θ : ℝ} {I : Finset ℤ} {x t : ℤ} :
    t ∈ lowSet g θ I x ↔ t ∈ I ∧ g (t + x) ≤ θ :=
  Finset.mem_filter

theorem farSet_subset (f g : ℤ → ℝ) (κ : ℝ) (I : Finset ℤ) (x : ℤ) : farSet f g κ I x ⊆ I :=
  Finset.filter_subset _ _

/-- If the shift of `g` is low at many points of `I`, it is far from `f` at many
points of `I₁` (TeX 1073-1076). -/
theorem card_lowSet_le (f g : ℤ → ℝ) {κ θ : ℝ} {I I₁ I₂ I₃ : Finset ℤ}
    (hU : I ⊆ I₁ ∪ I₂ ∪ I₃) (hθ1 : ∀ t ∈ I₁, θ + κ / 2 ≤ f t) (x : ℤ) :
    (lowSet g θ I x).card ≤ (farSet f g κ I x).card + I₂.card + I₃.card := by
  have hsub : lowSet g θ I x ⊆ farSet f g κ I x ∪ I₂ ∪ I₃ := by
    intro t ht
    rw [mem_lowSet] at ht
    have hmem := hU ht.1
    simp only [Finset.mem_union] at hmem ⊢
    rcases hmem with (h1 | h2) | h3
    · left
      left
      rw [mem_farSet]
      refine ⟨ht.1, ?_⟩
      have := hθ1 t h1
      exact le_trans (by linarith) (le_abs_self _)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  calc (lowSet g θ I x).card ≤ (farSet f g κ I x ∪ I₂ ∪ I₃).card := Finset.card_le_card hsub
    _ ≤ (farSet f g κ I x ∪ I₂).card + I₃.card := Finset.card_union_le _ _
    _ ≤ (farSet f g κ I x).card + I₂.card + I₃.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- Every point of `I₃` is either a low point of the shift of `g` or a far point
(TeX 1104-1106). -/
theorem card_le_lowSet_add_farSet (f g : ℤ → ℝ) {κ θ : ℝ} {I I₃ : Finset ℤ} (h3 : I₃ ⊆ I)
    (hθ3 : ∀ t ∈ I₃, f t ≤ θ - κ / 2) (x : ℤ) :
    I₃.card ≤ (lowSet g θ I₃ x).card + (farSet f g κ I x).card := by
  have hsub : I₃ ⊆ lowSet g θ I₃ x ∪ farSet f g κ I x := by
    intro t ht
    rw [Finset.mem_union, mem_lowSet, mem_farSet]
    by_cases h : g (t + x) ≤ θ
    · exact Or.inl ⟨ht, h⟩
    · right
      refine ⟨h3 ht, ?_⟩
      have h1 := hθ3 t ht
      have h2 := not_le.mp h
      exact le_trans (by linarith) (neg_le_abs _)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The low points of `g` in `q₀ + I ∪ q₁ + I`, when the two translates of `I`
overlap or touch (TeX 1082-1089). -/
theorem card_low_hull_le (g : ℤ → ℝ) (θ : ℝ) (a : ℤ) (m : ℕ) (q₀ q₁ : ℤ)
    (h10 : q₁ ≤ q₀ + m) :
    ((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card ≤
      (lowSet g θ (Finset.Ico a (a + m)) q₀).card +
        (lowSet g θ (Finset.Ico a (a + m)) q₁).card := by
  have hsub : (Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ) ⊆
      (lowSet g θ (Finset.Ico a (a + m)) q₀).image (fun t => t + q₀) ∪
        (lowSet g θ (Finset.Ico a (a + m)) q₁).image (fun t => t + q₁) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Ico] at hs
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h : s < q₀ + a + m
    · left
      refine ⟨s - q₀, ?_, by ring⟩
      rw [mem_lowSet, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [sub_add_cancel]
      exact hs.2
    · right
      refine ⟨s - q₁, ?_, by ring⟩
      rw [mem_lowSet, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [sub_add_cancel]
      exact hs.2
  calc ((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card
      ≤ ((lowSet g θ (Finset.Ico a (a + m)) q₀).image (fun t => t + q₀) ∪
          (lowSet g θ (Finset.Ico a (a + m)) q₁).image (fun t => t + q₁)).card :=
        Finset.card_le_card hsub
    _ ≤ ((lowSet g θ (Finset.Ico a (a + m)) q₀).image (fun t => t + q₀)).card +
          ((lowSet g θ (Finset.Ico a (a + m)) q₁).image (fun t => t + q₁)).card :=
        Finset.card_union_le _ _
    _ ≤ (lowSet g θ (Finset.Ico a (a + m)) q₀).card +
          (lowSet g θ (Finset.Ico a (a + m)) q₁).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Double counting of the pairs `(t, x) ∈ I₃ × B` with `g (t + x) ≤ θ`
(TeX 1092-1096). -/
theorem sum_card_lowSet_le (g : ℤ → ℝ) (θ : ℝ) (a : ℤ) (m : ℕ) (I₃ B : Finset ℤ)
    (h3 : I₃ ⊆ Finset.Ico a (a + m)) (q₀ q₁ : ℤ) (hB : ∀ x ∈ B, q₀ ≤ x ∧ x ≤ q₁) :
    ∑ x ∈ B, (lowSet g θ I₃ x).card ≤
      I₃.card * ((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card := by
  have h1 : ∑ x ∈ B, (lowSet g θ I₃ x).card =
      ∑ t ∈ I₃, (B.filter (fun x => g (t + x) ≤ θ)).card := by
    simp only [lowSet, Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ t ∈ I₃, (B.filter (fun x => g (t + x) ≤ θ)).card ≤
      ((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card := by
    intro t ht
    apply Finset.card_le_card_of_injOn (fun x => t + x)
    · intro x hx
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have ht' := Finset.mem_Ico.mp (h3 ht)
      have hq := hB x hx'.1
      have hmem : t + x ∈ (Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hx'.2⟩
      exact Finset.mem_coe.mpr hmem
    · intro x _ y _ h
      exact add_left_cancel h
  rw [h1]
  calc ∑ t ∈ I₃, (B.filter (fun x => g (t + x) ≤ θ)).card
      ≤ ∑ _t ∈ I₃, ((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card :=
        Finset.sum_le_sum h2
    _ = I₃.card * ((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Window estimate (TeX 1062-1111).** Among any `|I|` consecutive shifts, at most
`32 δ |I|` are bad. -/
theorem card_bad_window_le {f g : ℤ → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (a : ℤ) (m : ℕ)
    (I₁ I₂ I₃ : Finset ℤ) (hU : I₁ ∪ I₂ ∪ I₃ = Finset.Ico a (a + m))
    (h3l : δ * m / 2 ≤ (I₃.card : ℝ)) (h3u : (I₃.card : ℝ) ≤ δ * m)
    (h2 : (I₂.card : ℝ) ≤ δ * m) (hsep : ∀ t₁ ∈ I₁, ∀ t₃ ∈ I₃, κ + f t₃ ≤ f t₁) (c : ℤ) :
    ((Finset.filter (fun x => ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) < δ * m / 4)
      (Finset.Ico c (c + m))).card : ℝ) ≤ 32 * δ * m := by
  rcases Finset.eq_empty_or_nonempty I₃ with h3e | h3ne
  · -- then `|I| = 0` and there are no shifts at all
    have hm0 : m = 0 := by
      rw [h3e, Finset.card_empty, Nat.cast_zero] at h3l
      have h : (m : ℝ) ≤ 0 := by
        by_contra hcon
        have := mul_pos hδ (not_le.mp hcon)
        linarith
      exact_mod_cast le_antisymm h (Nat.cast_nonneg m)
    subst hm0
    simp
  set B := Finset.filter
    (fun x => ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) < δ * m / 4)
    (Finset.Ico c (c + m)) with hBdef
  rcases Finset.eq_empty_or_nonempty B with hBe | hBne
  · rw [hBe, Finset.card_empty, Nat.cast_zero]
    positivity
  have hI3 : I₃ ⊆ Finset.Ico a (a + m) := by
    rw [← hU]
    exact Finset.subset_union_right
  have hI : Finset.Ico a (a + m) ⊆ I₁ ∪ I₂ ∪ I₃ := hU.ge
  -- the threshold separating `I₃` from `I₁`
  set θ := I₃.sup' h3ne f + κ / 2 with hθ
  have hθ3 : ∀ t ∈ I₃, f t ≤ θ - κ / 2 := by
    intro t ht
    have := Finset.le_sup' f ht
    linarith
  have hθ1 : ∀ t ∈ I₁, θ + κ / 2 ≤ f t := by
    intro t ht
    have : I₃.sup' h3ne f ≤ f t - κ :=
      Finset.sup'_le h3ne f (fun t₃ h₃ => by linarith [hsep t ht t₃ h₃])
    linarith
  -- properties of bad shifts
  have hbad : ∀ x ∈ B, ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) < δ * m / 4 :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hlow : ∀ x ∈ B, ((lowSet g θ (Finset.Ico a (a + m)) x).card : ℝ) ≤ 4 * δ * m := by
    intro x hx
    have h := card_lowSet_le f g (κ := κ) hI hθ1 x
    have hR : ((lowSet g θ (Finset.Ico a (a + m)) x).card : ℝ) ≤
        ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) + (I₂.card : ℝ) + (I₃.card : ℝ) := by
      exact_mod_cast h
    have := hbad x hx
    have : 0 ≤ δ * m := by positivity
    linarith
  have hlow3 : ∀ x ∈ B, δ * m / 4 ≤ ((lowSet g θ I₃ x).card : ℝ) := by
    intro x hx
    have h := card_le_lowSet_add_farSet f g hI3 hθ3 x
    have hR : (I₃.card : ℝ) ≤ ((lowSet g θ I₃ x).card : ℝ) +
        ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) := by
      exact_mod_cast h
    have := hbad x hx
    linarith
  -- the extreme bad shifts
  have hq₀ := Finset.min'_mem B hBne
  have hq₁ := Finset.max'_mem B hBne
  set q₀ := B.min' hBne with hq₀def
  set q₁ := B.max' hBne with hq₁def
  have hq₀I := Finset.mem_Ico.mp (Finset.mem_filter.mp hq₀).1
  have hq₁I := Finset.mem_Ico.mp (Finset.mem_filter.mp hq₁).1
  have hBq : ∀ x ∈ B, q₀ ≤ x ∧ x ≤ q₁ := fun x hx => ⟨B.min'_le x hx, B.le_max' x hx⟩
  have hG : (((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card : ℝ) ≤
      8 * δ * m := by
    have h := card_low_hull_le g θ a m q₀ q₁ (by omega)
    have hR : (((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card : ℝ) ≤
        ((lowSet g θ (Finset.Ico a (a + m)) q₀).card : ℝ) +
          ((lowSet g θ (Finset.Ico a (a + m)) q₁).card : ℝ) := by
      exact_mod_cast h
    have := hlow q₀ hq₀
    have := hlow q₁ hq₁
    linarith
  -- double counting
  have hdc := sum_card_lowSet_le g θ a m I₃ B hI3 q₀ q₁ hBq
  have hdcR : ∑ x ∈ B, ((lowSet g θ I₃ x).card : ℝ) ≤
      (I₃.card : ℝ) * (((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card : ℝ) := by
    exact_mod_cast hdc
  have hlower : (B.card : ℝ) * (δ * m / 4) ≤ ∑ x ∈ B, ((lowSet g θ I₃ x).card : ℝ) := by
    calc (B.card : ℝ) * (δ * m / 4) = ∑ _x ∈ B, δ * m / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, ((lowSet g θ I₃ x).card : ℝ) := Finset.sum_le_sum hlow3
  have hδm : 0 < δ * m := by
    have h1 : (1 : ℝ) ≤ (I₃.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr h3ne
    linarith
  have hupper : (I₃.card : ℝ) *
      (((Finset.Ico (q₀ + a) (q₁ + a + m)).filter (fun s => g s ≤ θ)).card : ℝ) ≤
      (δ * m) * (8 * δ * m) :=
    mul_le_mul h3u hG (Nat.cast_nonneg _) hδm.le
  have hfin : (B.card : ℝ) * (δ * m / 4) ≤ (32 * δ * m) * (δ * m / 4) := by
    have e : (32 * δ * m) * (δ * m / 4) = (δ * m) * (8 * δ * m) := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_right hfin (by linarith)

/-- **TeX 1051, the averaging lemma.** `I = Ico a (a + m)` is covered by `I₁`, `I₂`,
`I₃`; `J = Ico b (b + n)` with `n ≥ m`. The number of shifts `x ∈ J` with fewer than
`δ m / 4` points `t ∈ I` such that `|f t - g (t + x)| ≥ κ / 2` is at most `64 δ n`. -/
theorem card_bad_shift_le {f g : ℤ → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (a : ℤ) (m : ℕ)
    (I₁ I₂ I₃ : Finset ℤ) (hU : I₁ ∪ I₂ ∪ I₃ = Finset.Ico a (a + m))
    (h3l : δ * m / 2 ≤ (I₃.card : ℝ)) (h3u : (I₃.card : ℝ) ≤ δ * m)
    (h2 : (I₂.card : ℝ) ≤ δ * m) (hsep : ∀ t₁ ∈ I₁, ∀ t₃ ∈ I₃, κ + f t₃ ≤ f t₁)
    (b : ℤ) (n : ℕ) (hmn : m ≤ n) :
    ((Finset.filter
        (fun x => ((Finset.filter (fun t => κ / 2 ≤ |f t - g (t + x)|)
          (Finset.Ico a (a + m))).card : ℝ) < δ * m / 4)
        (Finset.Ico b (b + n))).card : ℝ) ≤ 64 * δ * n := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · -- `I = ∅`: no shift is bad
    subst hm0
    rw [Finset.filter_false_of_mem (fun x _ => by simp)]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨k, hk1, hk2⟩ := exists_block_count hm hmn
  have hwin := card_bad_window_le (g := g) hδ a m I₁ I₂ I₃ hU h3l h3u h2 hsep
  have hblocks := card_filter_Ico_mul_le hwin b k
  have hsub : Finset.filter
      (fun x => ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) < δ * m / 4)
      (Finset.Ico b (b + n)) ⊆ Finset.filter
      (fun x => ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) < δ * m / 4)
      (Finset.Ico b (b + ((k * m : ℕ) : ℤ))) :=
    Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega))
  have hle : ((Finset.filter
      (fun x => ((farSet f g κ (Finset.Ico a (a + m)) x).card : ℝ) < δ * m / 4)
      (Finset.Ico b (b + n))).card : ℝ) ≤ k * (32 * δ * m) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hblocks
  have hkm : (k : ℝ) * m ≤ 2 * n := by exact_mod_cast hk2
  have h32 : (k : ℝ) * (32 * δ * m) ≤ 64 * δ * n := by
    have := mul_le_mul_of_nonneg_left hkm (by positivity : (0 : ℝ) ≤ 32 * δ)
    linarith
  exact hle.trans h32

end Tikhomirov.L2Update
