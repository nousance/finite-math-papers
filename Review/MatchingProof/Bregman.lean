module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Brégman's theorem, by Schrijver's proof

All matchings are permutations of one type. A set R of rows is still free, the other rows are matched as in τ. -/

noncomputable section
namespace Matching
open Finset
open scoped Nat Classical

variable {α : Type} [Fintype α]

/-- The permutations that agree with τ outside R and use entries of G inside R. -/
def fill (G : α → α → Prop) (R : Finset α) (τ : Equiv.Perm α) : Finset (Equiv.Perm α) :=
  {σ | (∀ i, i ∉ R → σ i = τ i) ∧ ∀ i ∈ R, G i (σ i)}

/-- The number of entries of row j in the free columns. -/
def deg (G : α → α → Prop) (R : Finset α) (τ : Equiv.Perm α) (j : α) : ℕ := #{i ∈ R | G j (τ i)}

/-- log r! / r. -/
def psi (r : ℕ) : ℝ := Real.log (r ! : ℝ) / r

lemma mul_psi (r : ℕ) : r * psi r = Real.log (r ! : ℝ) := by
  unfold psi
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  · have : (r : ℝ) ≠ 0 := by positivity
    field_simp

lemma log_succ (r : ℕ) (h : 1 ≤ r) : Real.log r + Real.log ((r - 1)! : ℝ) = Real.log (r ! : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

variable {G : α → α → Prop} {R : Finset α} {τ σ : Equiv.Perm α}

lemma mem_fill : σ ∈ fill G R τ ↔ (∀ i, i ∉ R → σ i = τ i) ∧ ∀ i ∈ R, G i (σ i) := by simp [fill]

/-- σ maps R to the same columns as τ. -/
lemma image_eq (h : ∀ i, i ∉ R → σ i = τ i) : R.image σ = R.image τ := by
  ext k
  have key : ∀ {σ τ : Equiv.Perm α}, (∀ i, i ∉ R → σ i = τ i) → k ∈ R.image σ → k ∈ R.image τ := by
    intro σ τ h hk
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    refine mem_image.2 ⟨τ.symm (σ i), ?_, by simp⟩
    by_contra c
    have := h _ c
    rw [Equiv.apply_symm_apply] at this
    exact c (by rw [← σ.injective this] at hi; exact hi)
  exact ⟨key h, key fun i hi => (h i hi).symm⟩

lemma deg_image (j : α) : deg G R τ j = #{k ∈ R.image τ | G j k} := by
  unfold deg
  rw [filter_image, card_image_of_injective _ τ.injective]

lemma deg_eq (h : ∀ i, i ∉ R → σ i = τ i) (j : α) : deg G R σ j = deg G R τ j := by
  rw [deg_image, deg_image, image_eq h]

lemma deg_erase {i : α} (hi : i ∈ R) (j : α) : deg G (R.erase i) σ j = deg G R σ j - if G j (σ i) then 1 else 0 := by
  unfold deg
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.2 ⟨hi, h⟩)]
  · rw [erase_eq_of_notMem (by simp [h]), Nat.sub_zero]

/-- The fillings with the value of σ at i. -/
lemma fill_erase {i : α} (hi : i ∈ R) (hσ : σ ∈ fill G R τ) :
    fill G (R.erase i) σ = {ρ ∈ fill G R τ | ρ i = σ i} := by
  ext ρ
  rw [mem_filter, mem_fill, mem_fill]
  rw [mem_fill] at hσ
  constructor
  · rintro ⟨h1, h2⟩
    have e := h1 i (by simp)
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, e⟩
    · rw [h1 j (fun c => hj (mem_of_mem_erase c)), hσ.1 j hj]
    · rcases eq_or_ne j i with rfl | c
      · rw [e]; exact hσ.2 j hj
      · exact h2 j (mem_erase.2 ⟨c, hj⟩)
  · rintro ⟨⟨h1, h2⟩, e⟩
    refine ⟨fun j hj => ?_, fun j hj => h2 j (mem_of_mem_erase hj)⟩
    rcases eq_or_ne j i with rfl | c
    · exact e
    · have : j ∉ R := fun d => hj (mem_erase.2 ⟨c, d⟩)
      rw [h1 j this, hσ.1 j this]

/-- One row: the average logarithm of the number of fillings after row i has been matched. -/
lemma row_step {i : α} (hi : i ∈ R) :
    (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) ≤
      ∑ σ ∈ fill G R τ, (Real.log (deg G R τ i) + Real.log #(fill G (R.erase i) σ)) := by
  rcases (fill G R τ).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have M0 : (0 : ℝ) < #(fill G R τ) := by exact_mod_cast card_pos.2 h0
  have r1 : 1 ≤ deg G R τ i := by
    obtain ⟨σ, hσ⟩ := h0
    rw [← deg_eq (mem_fill.1 hσ).1]
    exact card_pos.2 ⟨i, mem_filter.2 ⟨hi, (mem_fill.1 hσ).2 i hi⟩⟩
  have r0 : (0 : ℝ) < deg G R τ i := by exact_mod_cast r1
  have t0 : ∀ σ ∈ fill G R τ, (0 : ℝ) < #(fill G (R.erase i) σ) := by
    intro σ hσ
    have : 0 < #(fill G (R.erase i) σ) := card_pos.2 ⟨σ, by rw [fill_erase hi hσ]; exact mem_filter.2 ⟨hσ, rfl⟩⟩
    exact_mod_cast this
  -- the sum of the reciprocals
  have recip : ∑ σ ∈ fill G R τ, (1 : ℝ) / #(fill G (R.erase i) σ) ≤ deg G R τ i := by
    have e : ∑ σ ∈ fill G R τ, (1 : ℝ) / #(fill G (R.erase i) σ) =
        ∑ k ∈ (fill G R τ).image (fun σ => σ i), ∑ σ ∈ fill G R τ with σ i = k, (1 : ℝ) / #(fill G (R.erase i) σ) :=
      (sum_fiberwise_of_maps_to (fun σ hσ => mem_image_of_mem _ hσ) _).symm
    have f : ∀ k ∈ (fill G R τ).image (fun σ => σ i),
        ∑ σ ∈ fill G R τ with σ i = k, (1 : ℝ) / #(fill G (R.erase i) σ) = 1 := by
      intro k hk
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hk
      have : ∀ σ ∈ (fill G R τ).filter (fun σ => σ i = ρ i), (1 : ℝ) / #(fill G (R.erase i) σ) = 1 / #(fill G (R.erase i) ρ) := by
        intro σ hσ
        obtain ⟨h1, h2⟩ := mem_filter.1 hσ
        rw [fill_erase hi h1, fill_erase hi hρ, h2]
      rw [sum_congr rfl this, sum_const, ← fill_erase hi hρ, nsmul_eq_mul, mul_one_div_cancel (t0 ρ hρ).ne']
    rw [e, sum_congr rfl f, sum_const, nsmul_eq_mul, mul_one, deg_image]
    norm_cast
    apply card_le_card
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hk
    have := mem_fill.1 hρ
    exact mem_filter.2 ⟨by rw [← image_eq this.1]; exact mem_image_of_mem _ hi, this.2 i hi⟩
  have main : ∑ σ ∈ fill G R τ, (Real.log #(fill G R τ) - (Real.log (deg G R τ i) + Real.log #(fill G (R.erase i) σ))) ≤ 0 := by
    calc _ ≤ ∑ σ ∈ fill G R τ, ((#(fill G R τ) : ℝ) / deg G R τ i * (1 / #(fill G (R.erase i) σ)) - 1) := by
          apply sum_le_sum
          intro σ hσ
          have a := t0 σ hσ
          have := Real.log_le_sub_one_of_pos (show 0 < (#(fill G R τ) : ℝ) / deg G R τ i * (1 / #(fill G (R.erase i) σ)) by positivity)
          rw [Real.log_mul (by positivity) (by positivity), Real.log_div M0.ne' r0.ne', Real.log_div one_ne_zero a.ne', Real.log_one] at this
          linarith
      _ = (#(fill G R τ) : ℝ) / deg G R τ i * ∑ σ ∈ fill G R τ, (1 : ℝ) / #(fill G (R.erase i) σ) - #(fill G R τ) := by
          rw [sum_sub_distrib, ← mul_sum]; simp
      _ ≤ (#(fill G R τ) : ℝ) / deg G R τ i * deg G R τ i - #(fill G R τ) := by gcongr
      _ = 0 := by field_simp; ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at main
  linarith

/-- The terms of one row j over all choices of the matched row i. -/
lemma column_sum {j : α} (hj : j ∈ R) (h : G j (σ j)) :
    Real.log (deg G R σ j) + ∑ i ∈ R.erase j, psi (deg G R σ j - if G j (σ i) then 1 else 0) = #R * psi (deg G R σ j) := by
  obtain ⟨r, hr⟩ : ∃ r, r = deg G R σ j := ⟨_, rfl⟩
  have r1 : 1 ≤ r := by rw [hr]; exact card_pos.2 ⟨j, mem_filter.2 ⟨hj, h⟩⟩
  have c1 : #{i ∈ R.erase j | G j (σ i)} = r - 1 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hj, h⟩), hr]; rfl
  have c2 : #{i ∈ R.erase j | ¬ G j (σ i)} + r = #R := by
    have a := card_filter_add_card_filter_not (s := R.erase j) (fun i => G j (σ i))
    have b := card_erase_add_one hj
    omega
  rw [← hr, ← sum_filter_add_sum_filter_not (R.erase j) (fun i => G j (σ i))]
  rw [sum_congr rfl (g := fun _ => psi (r - 1)) (fun i hi => by rw [ite_eq_left (mem_filter.1 hi).2]),
    sum_congr (s₁ := {i ∈ R.erase j | ¬ G j (σ i)}) rfl (g := fun _ => psi r) (fun i hi => by rw [ite_eq_right (mem_filter.1 hi).2, Nat.sub_zero])]
  rw [sum_const, sum_const, c1, nsmul_eq_mul, nsmul_eq_mul, mul_psi, ← c2]
  have a := log_succ r r1
  have b := mul_psi r
  push_cast
  linarith

theorem bregman_fill (G : α → α → Prop) : ∀ (N : ℕ) (R : Finset α), #R = N → ∀ τ : Equiv.Perm α,
    (fill G R τ).Nonempty → Real.log #(fill G R τ) ≤ ∑ j ∈ R, psi (deg G R τ j) := by
  intro N
  induction N with
  | zero =>
    intro R hR τ h
    rw [card_eq_zero] at hR
    subst hR
    have : fill G ∅ τ ⊆ {τ} := by
      intro σ hσ
      rw [mem_singleton]
      ext i
      exact (mem_fill.1 hσ).1 i (by simp)
    have c := card_le_card this
    rw [card_singleton] at c
    have : #(fill G ∅ τ) = 1 := le_antisymm c (card_pos.2 h)
    simp [this]
  | succ N ih =>
    intro R hR τ h
    have M0 : (0 : ℝ) < #(fill G R τ) := by exact_mod_cast card_pos.2 h
    have total : ((N + 1 : ℕ) : ℝ) * ((#(fill G R τ) : ℝ) * Real.log #(fill G R τ)) ≤
        ∑ σ ∈ fill G R τ, ((N + 1 : ℕ) : ℝ) * ∑ j ∈ R, psi (deg G R τ j) := by
      calc _ = ∑ _i ∈ R, (#(fill G R τ) : ℝ) * Real.log #(fill G R τ) := by rw [sum_const, hR, nsmul_eq_mul]
        _ ≤ ∑ i ∈ R, ∑ σ ∈ fill G R τ, (Real.log (deg G R τ i) + Real.log #(fill G (R.erase i) σ)) :=
            sum_le_sum fun i hi => row_step hi
        _ = ∑ σ ∈ fill G R τ, ∑ i ∈ R, (Real.log (deg G R τ i) + Real.log #(fill G (R.erase i) σ)) := sum_comm
        _ ≤ _ := by
            apply sum_le_sum
            intro σ hσ
            have hσ' := mem_fill.1 hσ
            have D : ∀ j, deg G R τ j = deg G R σ j := fun j => (deg_eq hσ'.1 j).symm
            simp only [D]
            calc _ ≤ ∑ i ∈ R, (Real.log (deg G R σ i) + ∑ j ∈ R.erase i, psi (deg G R σ j - if G j (σ i) then 1 else 0)) := by
                  apply sum_le_sum
                  intro i hi
                  gcongr
                  have := ih (R.erase i) (by rw [card_erase_of_mem hi, hR]; rfl) σ
                    ⟨σ, mem_fill.2 ⟨fun _ _ => rfl, fun j hj => hσ'.2 j (mem_of_mem_erase hj)⟩⟩
                  simpa only [deg_erase hi] using this
              _ = ∑ j ∈ R, (Real.log (deg G R σ j) + ∑ i ∈ R.erase j, psi (deg G R σ j - if G j (σ i) then 1 else 0)) := by
                  rw [sum_add_distrib, sum_add_distrib]
                  congr 1
                  apply sum_comm'
                  intro x y
                  simp only [mem_erase]
                  tauto
              _ = ∑ j ∈ R, ((N + 1 : ℕ) : ℝ) * psi (deg G R σ j) := by
                  apply sum_congr rfl
                  intro j hj
                  rw [column_sum hj (hσ'.2 j hj), hR]
              _ = _ := by rw [mul_sum]
    rw [sum_const, nsmul_eq_mul] at total
    have n0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have : (((N + 1 : ℕ) : ℝ) * #(fill G R τ)) * Real.log #(fill G R τ) ≤
        (((N + 1 : ℕ) : ℝ) * #(fill G R τ)) * ∑ j ∈ R, psi (deg G R τ j) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)

lemma card_irrel {β : Type} {p : β → Prop} {s : Finset β} (i1 i2 : DecidablePred p) :
    #(@filter β p i1 s) = #(@filter β p i2 s) := by
  have : i1 = i2 := Subsingleton.elim _ _
  subst this; rfl

/-- Brégman's theorem for d entries in every row. -/
theorem bregman {n d : ℕ} (hd : 1 ≤ d) (G : Fin n → Fin n → Bool) (h : ∀ i, #{j | G i j = true} = d) :
    (#{σ : Equiv.Perm (Fin n) | ∀ i, G i (σ i) = true} : ℝ) ≤ (d ! : ℝ) ^ ((n : ℝ) / d) := by
  have e : (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, G i (σ i) = true) =
      fill (fun i j => G i j = true) univ (Equiv.refl _) := by ext σ; simp [fill]
  rw [e]
  have f0 : (0 : ℝ) < d ! := by exact_mod_cast Nat.factorial_pos d
  rcases (fill (fun i j => G i j = true) univ (Equiv.refl (Fin n))).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
  have b := bregman_fill _ _ univ rfl _ h0
  have D : ∀ j, deg (fun i j => G i j = true) univ (Equiv.refl (Fin n)) j = d := by
    intro j
    rw [← h j]
    exact card_irrel _ _
  simp only [D, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  have c : (0 : ℝ) < #(fill (fun i j => G i j = true) univ (Equiv.refl (Fin n))) := by exact_mod_cast card_pos.2 h0
  rw [← Real.log_le_log_iff c (by positivity), Real.log_rpow f0]
  unfold psi at b
  calc _ ≤ _ := b
    _ = _ := by ring

end Matching
