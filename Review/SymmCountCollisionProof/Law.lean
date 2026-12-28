module

public import Review.SymmCountCollisionProof.Bsg

@[expose] public section

/-! # Laws on a finite group and their collision probability -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A probability law. -/
structure IsLaw (μ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1

/-- The law of an independent sum. -/
def conv (f g : G → ℝ) (z : G) : ℝ := ∑ x, f x * g (z - x)

/-- The probability that two independent draws agree. -/
def collide (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

theorem shift_sum (g : G → ℝ) (x : G) : ∑ z, g (z - x) = ∑ z, g z :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl

theorem conv_comm (f g : G → ℝ) : conv f g = conv g f := by
  funext z
  refine Fintype.sum_equiv (Equiv.subLeft z) _ _ fun x => ?_
  simp [mul_comm]

theorem conv_total (f g : G → ℝ) : ∑ z, conv f g z = (∑ x, f x) * ∑ x, g x := by
  unfold conv
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, shift_sum]

theorem IsLaw.conv {f g : G → ℝ} (hf : IsLaw f) (hg : IsLaw g) : IsLaw (conv f g) :=
  ⟨fun z => sum_nonneg fun x _ => mul_nonneg (hf.nonneg x) (hg.nonneg _), by
    rw [conv_total, hf.total, hg.total, one_mul]⟩

/-- Young's inequality for collision probabilities. -/
theorem collide_conv_le (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    collide (conv f g) ≤ (∑ x, f x)^2 * collide g := by
  have h : ∀ z, conv f g z ^ 2 ≤ (∑ x, f x) * ∑ x, f x * g (z - x)^2 := by
    intro z
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => √(f x)) (fun x => √(f x) * g (z - x))
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · unfold conv; congr 1; refine sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hf x)]
    · congr 1
      · exact sum_congr rfl fun x _ => Real.sq_sqrt (hf x)
      · refine sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hf x)]
  calc collide (conv f g) ≤ ∑ z, (∑ x, f x) * ∑ x, f x * g (z - x)^2 := sum_le_sum fun z _ => h z
    _ = _ := by
      have e : ∑ z, ∑ x, f x * g (z - x)^2 = (∑ x, f x) * ∑ y, g y ^ 2 := by
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, shift_sum (fun y => g y ^ 2) x]
      rw [← mul_sum, e]; unfold collide; ring

theorem collide_nonneg (f : G → ℝ) : 0 ≤ collide f := sum_nonneg fun _ _ => sq_nonneg _

theorem collide_conv_law {f g : G → ℝ} (hf : IsLaw f) : collide (conv f g) ≤ collide g := by
  have := collide_conv_le f g hf.nonneg
  rwa [hf.total, one_pow, one_mul] at this

/-- The number of pairs with a given sum has the same second moment as for differences. -/
theorem energy_sum (A : Finset G) :
    ∑ z, (((A ×ˢ A).filter fun p => p.1 + p.2 = z).card)^2 = energy A := by
  rw [energy_eq]
  have e1 : ∑ z, (((A ×ˢ A).filter fun p => p.1 + p.2 = z).card)^2 =
      ∑ p ∈ A ×ˢ A, ((A ×ˢ A).filter fun q => q.1 + q.2 = p.1 + p.2).card := by
    rw [← sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := (univ : Finset G)) (g := fun p => p.1 + p.2)
      (fun p _ => mem_univ _)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => ((A ×ˢ A).filter fun p => p.1 + p.2 = x).card)
      (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rw [e1, ← card_sigma]
  simp only [reps]
  rw [← card_sigma]
  refine card_bij (fun x _ => ⟨(x.1.1, x.2.1), (x.2.2, x.1.2)⟩) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c, e⟩ h
    simp only [mem_sigma, mem_product, mem_filter] at h ⊢
    refine ⟨⟨h.1.1, h.2.1.1⟩, ⟨h.2.1.2, h.1.2⟩, ?_⟩
    rw [sub_eq_sub_iff_add_eq_add, add_comm e c, h.2.2]
  · rintro ⟨⟨a, b⟩, c, e⟩ _ ⟨⟨a', b'⟩, c', e'⟩ _ h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
  · rintro ⟨⟨a, c⟩, e, b⟩ h
    simp only [mem_sigma, mem_product, mem_filter] at h
    refine ⟨⟨(a, b), (c, e)⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_product, mem_filter]
    refine ⟨⟨h.1.1, h.2.1.2⟩, ⟨h.1.2, h.2.1.1⟩, ?_⟩
    have := sub_eq_sub_iff_add_eq_add.1 h.2.2
    rw [add_comm c e, this]

theorem energy_le (A : Finset G) : energy A ≤ A.card ^ 3 := by
  rw [energy_eq]
  calc _ ≤ ∑ _p ∈ A ×ˢ A, A.card := sum_le_sum fun p _ => reps_le A _
    _ = _ := by rw [sum_const, card_product, smul_eq_mul]; ring

/-- A function bounded by `t` on `A` and zero elsewhere has little energy. -/
theorem collide_conv_energy (A : Finset G) (ν : G → ℝ) (t : ℝ) (h0 : ∀ x, 0 ≤ ν x)
    (ht : ∀ x ∈ A, ν x ≤ t) (hA : ∀ x ∉ A, ν x = 0) :
    collide (conv ν ν) ≤ t^4 * energy A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have : conv ν ν = 0 := by
      funext z; exact sum_eq_zero fun x _ => by rw [hA x (by simp), zero_mul]
    rw [this]; simp [collide, energy]
  have t0 : 0 ≤ t := (h0 a).trans (ht a ha)
  have h : ∀ z, conv ν ν z ≤ t^2 * ((A ×ˢ A).filter fun p => p.1 + p.2 = z).card := by
    intro z
    have e : ((A ×ˢ A).filter fun p => p.1 + p.2 = z).card = (A.filter fun x => z - x ∈ A).card := by
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        obtain ⟨h3, h4⟩ := mem_product.1 h1
        refine mem_filter.2 ⟨h3, ?_⟩
        rw [← h2, add_sub_cancel_left]; exact h4
      · intro p hp q hq h
        refine Prod.ext h ?_
        have h1 := (mem_filter.1 hp).2
        rw [← (mem_filter.1 hq).2] at h1
        have h2 : p.1 = q.1 := h
        rw [h2] at h1; exact add_left_cancel h1
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        exact ⟨(x, z - x), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, by simp⟩, rfl⟩
    rw [e, card_filter]
    push_cast
    have e2 : conv ν ν z = ∑ x ∈ A, ν x * ν (z - x) :=
      (sum_subset (subset_univ A) (fun x _ hx => by rw [hA x hx, zero_mul])).symm
    rw [mul_sum, e2]
    refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · rw [mul_one, sq]; exact mul_le_mul (ht x hx) (ht _ h) (h0 _) t0
    · rw [hA _ h, mul_zero, mul_zero]
  calc collide (conv ν ν) ≤ ∑ z, (t^2 * ((A ×ˢ A).filter fun p => p.1 + p.2 = z).card)^2 := by
        refine sum_le_sum fun z _ => ?_
        have : 0 ≤ conv ν ν z := sum_nonneg fun x _ => mul_nonneg (h0 _) (h0 _)
        gcongr; exact h z
    _ = t^4 * energy A := by
        rw [← energy_sum]; push_cast; rw [mul_sum]
        exact sum_congr rfl fun z _ => by ring

end FiniteMath.SymmCount
