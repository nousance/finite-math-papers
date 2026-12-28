module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Review.SymmCountCollisionProof.Collision

@[expose] public section

/-! # Entropy modulo a subgroup and after multiplication by `p` -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical Pointwise

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- The law of the image under a homomorphism. -/
def image' (f : G →+ H) (μ : G → ℝ) (z : H) : ℝ := ∑ x ∈ univ.filter (fun x => f x = z), μ x

theorem sum_image' (f : G →+ H) (μ : G → ℝ) (g : H → ℝ) :
    ∑ z, image' f μ z * g z = ∑ x, μ x * g (f x) := by
  unfold image'
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset G)) (t := (univ : Finset H)) (g := f)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

theorem IsLaw.image' {μ : G → ℝ} (h : IsLaw μ) (f : G →+ H) : IsLaw (image' f μ) :=
  ⟨fun z => sum_nonneg fun x _ => h.nonneg x, by
    have := sum_image' f μ fun _ => 1
    simpa [h.total] using this⟩

theorem image'_conv (f : G →+ H) (a b : G → ℝ) :
    image' f (conv a b) = conv (image' f a) (image' f b) := by
  funext z
  have e : conv (image' f a) (image' f b) z = ∑ x, a x * image' f b (z - f x) :=
    sum_image' f a fun y => image' f b (z - y)
  rw [e]
  unfold image' conv
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  refine sum_bij (fun y _ => y - x) ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [map_sub, (mem_filter.1 hy).2]
  · intro a _ b _ h; exact sub_left_injective h
  · intro y hy
    refine ⟨y + x, mem_filter.2 ⟨mem_univ _, ?_⟩, by abel⟩
    rw [map_add, (mem_filter.1 hy).2]; abel
  · intro y _; rfl

theorem image'_sumLaw (f : G →+ H) (μ : G → ℝ) (m : ℕ) :
    image' f (sumLaw μ m) = sumLaw (image' f μ) m := by
  induction m with
  | zero =>
    funext z
    unfold image'
    simp only [sumLaw]
    rw [sum_filter]
    simp only [← ite_and]
    by_cases hz : z = 0
    · rw [sum_eq_single 0 (fun x _ h => by simp [h]) (by simp)]; simp [hz]
    · rw [sum_eq_zero, ite_eq_right hz]
      intro x _
      refine ite_eq_right ?_
      rintro ⟨h1, rfl⟩; exact hz (by rw [← h1, map_zero])
  | succ m ih => rw [sumLaw, image'_conv, ih]; rfl

theorem collide_pos {μ : G → ℝ} (h : IsLaw μ) : 0 < collide μ := by
  refine lt_of_le_of_ne (collide_nonneg μ) fun h0 => ?_
  have : ∀ x, μ x = 0 := fun x => by
    have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (μ x)).1 h0.symm x (mem_univ x)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have h1 := h.total
  simp [this] at h1

theorem collide_le_one {μ : G → ℝ} (h : IsLaw μ) : collide μ ≤ 1 := by
  rw [← h.total]
  refine sum_le_sum fun x _ => ?_
  have : μ x ≤ 1 := by rw [← h.total]; exact single_le_sum (fun x _ => h.nonneg x) (mem_univ x)
  rw [sq]; have := h.nonneg x; nlinarith

/-- The image of a set of mass `a` has at least `a² / collide` elements. -/
theorem mass_sq_le (f : G →+ H) {μ : G → ℝ} (h : IsLaw μ) (B : Finset G) :
    (∑ x ∈ B, μ x)^2 ≤ (B.image f).card * collide (image' f μ) := by
  have h1 : ∑ x ∈ B, μ x ≤ ∑ z ∈ B.image f, image' f μ z := by
    rw [← sum_fiberwise_of_maps_to (s := B) (t := B.image f) (g := f)
      (fun x hx => mem_image_of_mem f hx)]
    refine sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (subset_univ _)) fun x _ _ => h.nonneg x
  have h0 : 0 ≤ ∑ x ∈ B, μ x := sum_nonneg fun x _ => h.nonneg x
  calc _ ≤ (∑ z ∈ B.image f, image' f μ z)^2 := by gcongr
    _ ≤ (B.image f).card * ∑ z ∈ B.image f, image' f μ z ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
        gcongr
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- The two images of `B` fit together inside a multiple sumset. -/
theorem images_le (p : ℕ) (N : AddSubgroup G) (B : Finset G) (hB : ∀ x ∈ B, p • x ∈ N) :
    (B.image (QuotientAddGroup.mk' N)).card * (B.image fun x => p • x).card ≤ ((p+1) • B).card := by
  have hr : ∀ z ∈ B.image (QuotientAddGroup.mk' N), ∃ x ∈ B, QuotientAddGroup.mk' N x = z :=
    fun z hz => by simpa using hz
  choose! r r1 r2 using hr
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => q.2 + r q.1) ?_ ?_
  · rintro ⟨z, v⟩ hq
    obtain ⟨hz, hv⟩ := mem_product.1 hq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    rw [mem_coe, succ_nsmul]
    exact add_mem_add (nsmul_mem_nsmul hx) (r1 z hz)
  · rintro ⟨z, v⟩ hq ⟨z', v'⟩ hq' h
    obtain ⟨hz, hv⟩ := mem_product.1 hq
    obtain ⟨hz', hv'⟩ := mem_product.1 hq'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hv'
    have h' : p • x + r z = p • x' + r z' := h
    have k : ∀ x ∈ B, QuotientAddGroup.mk' N (p • x) = 0 := fun x hx =>
      (QuotientAddGroup.eq_zero_iff _).2 (hB x hx)
    have e := congrArg (QuotientAddGroup.mk' N) h'
    rw [map_add, map_add, k x hx, k x' hx', zero_add, zero_add, r2 z hz, r2 z' hz'] at e
    obtain rfl : z = z' := e
    exact Prod.ext rfl (add_right_cancel h')

/-- The constant of the next inequality. -/
def layerConstant (p : ℕ) : ℝ := 129 + 234 * (p+1)

/-- Entropy modulo `N` plus entropy of the `p`-multiple exceeds the entropy by little when one
convolution changes little. -/
theorem one_convolution (p : ℕ) (N : AddSubgroup G) (S : G → ℝ) (hS : IsLaw S)
    (hN : ∀ x, S x ≠ 0 → p • x ∈ N) (D : ℝ) (hD : 0 ≤ D)
    (h : (2:ℝ)^(-D) * collide S ≤ collide (conv S S)) :
    (2:ℝ)^(-(layerConstant p * (D+8))) * collide S ≤
      collide (image' (QuotientAddGroup.mk' N) S) * collide (image' (nsmulAddMonoidHom p) S) := by
  have c0 := collide_pos hS
  obtain ⟨h', hh⟩ : ∃ h' : ℝ, collide S = (2:ℝ)^(-h') :=
    ⟨-Real.logb 2 (collide S), by rw [neg_neg, Real.rpow_logb two_pos (by norm_num) c0]⟩
  obtain ⟨en, cA⟩ := middle_atoms S hS h' 0 D le_rfl hD (by rw [hh, zero_sub])
    (by rw [hh, pow_two_mul] at h; refine le_trans (le_of_eq ?_) h; congr 1; ring)
  rw [zero_add] at en cA
  set L := D + 8 with hL
  set A := (univ : Finset G).filter fun x => (2:ℝ)^(-h'-3*L) ≤ S x ∧ S x ≤ (2:ℝ)^(-h'+3*L) with hA
  have L8 : 8 ≤ L := by linarith
  have enp : (0:ℝ) < energy A := lt_of_lt_of_le (two_pos_pow _) en
  have neA : A.Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro h0; rw [h0] at enp; simp [energy] at enp
  have hcube : (energy A : ℝ) ≤ (A.card:ℝ)^3 := by exact_mod_cast energy_le A
  have lowA : (2:ℝ)^(h'-5*L) ≤ A.card := by
    by_contra hcon
    have : (A.card:ℝ)^3 < ((2:ℝ)^(h'-5*L))^3 := by
      have := not_le.1 hcon; gcongr
    rw [pow_two_nat] at this
    have := pow_two_le (a := (h'-5*L)*((3:ℕ):ℝ)) (b := 3*h'-13*L) (by push_cast; linarith)
    linarith
  obtain ⟨B, hB, b1, b2⟩ := bsg A neA ((2:ℝ)^(23*L)) (by
      calc (1:ℝ) = (2:ℝ)^(0:ℝ) := (Real.rpow_zero 2).symm
        _ ≤ _ := pow_two_le (by linarith)) (by
      rw [div_le_iff₀ (two_pos_pow _)]
      calc (A.card:ℝ)^3 ≤ ((2:ℝ)^(h'+3*L))^3 := by gcongr
        _ = (2:ℝ)^((h'+3*L)*((3:ℕ):ℝ)) := pow_two_nat _ _
        _ ≤ (2:ℝ)^(3*h'-13*L+23*L) := pow_two_le (by push_cast; linarith)
        _ = (2:ℝ)^(3*h'-13*L) * (2:ℝ)^(23*L) := (pow_two_mul _ _).symm
        _ ≤ _ := by gcongr)
  have cB0 : (0:ℝ) < B.card := lt_of_lt_of_le (by have := neA.card_pos; positivity) b1
  have neB : B.Nonempty := card_pos.1 (by exact_mod_cast cB0)
  have hdiff : ((B - B).card : ℝ) / B.card ≤ (2:ℝ)^(25+230*L) := by
    rw [div_le_iff₀ cB0]
    refine b2.trans (le_of_eq ?_)
    rw [pow_two_nat, ← Real.rpow_natCast 2 25, pow_two_mul]
    congr 2; push_cast; ring
  have cBA : (B.card : ℝ) ≤ (2:ℝ)^(h'+3*L) := le_trans (by exact_mod_cast card_le_card hB) cA
  have hsum : (((p+1) • B).card : ℝ) ≤ (2:ℝ)^((25+230*L)*(p+1)) * (2:ℝ)^(h'+3*L) := by
    have q := pluennecke_ruzsa_inequality_nsmul_sub neB B (p+1)
    have q' : (((p+1) • B).card : ℝ) ≤ (((B - B).card : ℝ) / B.card)^(p+1) * B.card := by
      have q3 : ((((p+1) • B).card : ℚ≥0) : ℝ) ≤
          ((((B - B).card : ℚ≥0) / B.card)^(p+1) * B.card : ℚ≥0) := NNRat.cast_le.2 q
      push_cast at q3; exact q3
    refine q'.trans ?_
    have e : ((2:ℝ)^(25+230*L))^(p+1) = (2:ℝ)^((25+230*L)*(p+1)) := by
      rw [pow_two_nat]; push_cast; rfl
    rw [← e]
    gcongr
  have b1' : (2:ℝ)^(h'-28*L-3) ≤ B.card := by
    refine le_trans ?_ b1
    rw [le_div_iff₀ (by positivity)]
    calc (2:ℝ)^(h'-28*L-3) * (8 * (2:ℝ)^(23*L)) = (2:ℝ)^(h'-5*L) := by
          rw [show (8:ℝ) = (2:ℝ)^(3:ℝ) by norm_num, pow_two_mul, pow_two_mul]; congr 1; ring
      _ ≤ _ := lowA
  have mass : (2:ℝ)^(-31*L-3) ≤ ∑ x ∈ B, S x := by
    calc (2:ℝ)^(-31*L-3) = (2:ℝ)^(h'-28*L-3) * (2:ℝ)^(-h'-3*L) := by
          rw [pow_two_mul]; congr 1; ring
      _ ≤ B.card * (2:ℝ)^(-h'-3*L) := by gcongr
      _ = ∑ _x ∈ B, (2:ℝ)^(-h'-3*L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun x hx => (mem_filter.1 (hB hx)).2.1
  have m1 := mass_sq_le (QuotientAddGroup.mk' N) hS B
  have m2 := mass_sq_le (nsmulAddMonoidHom p) hS B
  have hi := images_le p N B fun x hx => hN x fun h0 => by
    have := (mem_filter.1 (hB hx)).2.1
    rw [h0] at this; exact absurd this (not_le.2 (two_pos_pow _))
  have m1 : (∑ x ∈ B, S x)^2 ≤ ((B.image (QuotientAddGroup.mk' N)).card : ℝ) *
      collide (image' (QuotientAddGroup.mk' N) S) := by convert m1
  set c1 := collide (image' (QuotientAddGroup.mk' N) S)
  set c2 := collide (image' (nsmulAddMonoidHom p) S)
  have c10 : 0 ≤ c1 := collide_nonneg _
  have c20 : 0 ≤ c2 := collide_nonneg _
  have key : ((2:ℝ)^(-31*L-3))^2 * ((2:ℝ)^(-31*L-3))^2 ≤
      (2:ℝ)^((25+230*L)*(p+1)) * (2:ℝ)^(h'+3*L) * (c1*c2) := by
    calc _ ≤ (∑ x ∈ B, S x)^2 * (∑ x ∈ B, S x)^2 := by gcongr
      _ ≤ ((B.image (QuotientAddGroup.mk' N)).card * c1) *
          ((B.image fun x => p • x).card * c2) := by
          refine mul_le_mul m1 m2 (sq_nonneg _) (by positivity)
      _ = ((B.image (QuotientAddGroup.mk' N)).card * (B.image fun x => p • x).card : ℝ) * (c1*c2) := by
          ring
      _ ≤ (((p+1) • B).card : ℝ) * (c1*c2) := by
          gcongr; exact_mod_cast hi
      _ ≤ _ := by gcongr
  rw [pow_two_nat, pow_two_mul, pow_two_mul] at key
  rw [hh, pow_two_mul]
  have fin : (2:ℝ)^(-(layerConstant p * L) + -h') * (2:ℝ)^((25+230*L)*(p+1)+(h'+3*L)) ≤
      (c1*c2) * (2:ℝ)^((25+230*L)*(p+1)+(h'+3*L)) := by
    rw [pow_two_mul, mul_comm (c1*c2)]
    refine le_trans (pow_two_le ?_) key
    unfold layerConstant
    have : (0:ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    nlinarith
  exact le_of_mul_le_mul_right fin (two_pos_pow _)

end FiniteMath.SymmCount
