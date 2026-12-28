module

public import Review.BlocksTransferProof.Kernel
public import FiniteMath.ChangingBlocks.Paired

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The mass across a gap -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks
namespace Transfer

variable {ι : Type*} [Fintype ι]

/-- The two points differ by at most t in each slot outside the block. -/
def closeOut (t : ℝ) (B : Finset ι) (p q : ι → ℝ) : Prop := ∀ i ∉ B, |p i - q i| ≤ t

/-- Points with nearly equal entries can be moved a little so that all of them become equal,
and the sums too. -/
theorem round (Z : Finset (ι → ℝ)) (sums : ∀ z ∈ Z, ∑ i, z i = 1) (b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Y : (ι → ℝ) → (ι → ℝ), (∃ s, ∀ z ∈ Z, ∑ i, Y z i = s) ∧
      (∀ B : Finset ι, B.card = b → ∀ z ∈ Z, ∀ z' ∈ Z, closeOut t B z z' → ∀ i ∉ B, Y z i = Y z' i) ∧
      ∀ z ∈ Z, ∀ i, |z i - Y z i| ≤ (Fintype.card ι * Z.card).factorial * t := by
  let A : (Z × Z) ⊕ (Z × Z × ι) → Z × ι → ℤ := fun r c => match r with
    | .inl (z, z') => (if c.1 = z then 1 else 0) - if c.1 = z' then 1 else 0
    | .inr (z, z', i) => if ∃ B : Finset ι, B.card = b ∧ closeOut t B z z' ∧ i ∉ B then
        (if c = (z, i) then 1 else 0) - if c = (z', i) then 1 else 0 else 0
  have s1 : ∀ (f : Z × ι → ℝ) (z z' : Z), ∑ c, (A (.inl (z, z')) c : ℝ) * f c =
      ∑ i, f (z, i) - ∑ i, f (z', i) := by
    intro f z z'
    rw [Fintype.sum_prod_type]
    simp only [A, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single z (fun y _ ne => by simp [ne]) (by simp)]; simp
    · rw [Finset.sum_eq_single z' (fun y _ ne => by simp [ne]) (by simp)]; simp
  have s2 : ∀ (f : Z × ι → ℝ) (z z' : Z) (i : ι), (∃ B : Finset ι, B.card = b ∧ closeOut t B z z' ∧ i ∉ B) →
      ∑ c, (A (.inr (z, z', i)) c : ℝ) * f c = f (z, i) - f (z', i) := by
    intro f z z' i h
    simp only [A, ite_eq_left h, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨y, hy, near⟩ := near_kernel A (by
    rintro (⟨z, z'⟩ | ⟨z, z', i⟩) c
    · simp only [A]; split_ifs <;> simp
    · simp only [A]; split_ifs <;> simp) (fun c => c.1.1 c.2) ht (by
    rintro (⟨z, z'⟩ | ⟨z, z', i⟩)
    · rw [s1 (fun c => c.1.1 c.2)]
      change |∑ i, z.1 i - ∑ i, z'.1 i| ≤ t
      rw [sums z z.2, sums z' z'.2, sub_self, abs_zero]; exact ht
    · by_cases h : ∃ B : Finset ι, B.card = b ∧ closeOut t B z z' ∧ i ∉ B
      · rw [s2 (fun c => c.1.1 c.2) z z' i h]
        obtain ⟨B, _, cl, hi⟩ := h
        exact cl i hi
      · simp only [A, ite_eq_right h, Int.cast_zero, zero_mul, Finset.sum_const_zero, abs_zero]; exact ht)
  let Y : (ι → ℝ) → (ι → ℝ) := fun z i => if h : z ∈ Z then y (⟨z, h⟩, i) else 0
  have Yv : ∀ (z) (h : z ∈ Z) (i), Y z i = y (⟨z, h⟩, i) := fun z h i => dite_eq_left h
  refine ⟨Y, ?_, fun B hB z hz z' hz' cl i hi => ?_, fun z hz i => ?_⟩
  · rcases Z.eq_empty_or_nonempty with e | ⟨z₀, h0⟩
    · exact ⟨0, fun z hz => absurd (e ▸ hz) (Finset.notMem_empty z)⟩
    · refine ⟨∑ i, Y z₀ i, fun z hz => ?_⟩
      have := hy (.inl (⟨z, hz⟩, ⟨z₀, h0⟩))
      rw [s1] at this
      simp only [Yv z hz, Yv z₀ h0]
      exact sub_eq_zero.mp this
  · have := hy (.inr (⟨z, hz⟩, ⟨z', hz'⟩, i))
    rw [s2 _ _ _ _ ⟨B, hB, cl, hi⟩] at this
    rw [Yv z hz, Yv z' hz']
    exact sub_eq_zero.mp this
  · have := near (⟨z, hz⟩, i)
    rw [Yv z hz]
    rw [Fintype.card_prod, Fintype.card_coe, mul_comm Z.card] at this
    exact this

/-- If the signed mass of every class of points that are close outside a block is at most ω/t,
the mass on one side of a gap is small. -/
theorem cut_mass {b : ℕ} (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) {Z : Finset (ι → ℝ)}
    (sums : ∀ z ∈ Z, ∑ i, z i = 1) {s : ℕ} (hs : Z.card ≤ s) (hF : s < bound (Fintype.card ι) b)
    {w : (ι → ℝ) → ℝ} {t ω : ℝ} (ht : 0 < t) (hω : 0 ≤ ω)
    (classes : ∀ B : Finset ι, B.card = b → ∀ T ⊆ Z,
      (∀ x ∈ T, ∀ y ∈ Z \ T, ¬ closeOut t B x y) → t * |∑ z ∈ T, w z| ≤ ω)
    {A : Finset (ι → ℝ)} (hA : A ⊆ Z) (far : ∀ x ∈ A, ∀ y ∈ Z \ A,
      3 * ((Fintype.card ι * s).factorial * t) ≤ dist x y) :
    t * |∑ z ∈ A, w z| ≤ s * s.factorial * ω := by
  obtain ⟨Y, ⟨c, Ys⟩, Yc, Yn⟩ := round Z sums b ht.le
  set q : ℝ := (Fintype.card ι * s).factorial * t with hq
  have q0 : 0 < q := by positivity
  have near : ∀ z ∈ Z, dist z (Y z) ≤ q := by
    intro z hz
    refine (dist_pi_le_iff q0.le).mpr fun i => ?_
    rw [Real.dist_eq]
    refine (Yn z hz i).trans (mul_le_mul_of_nonneg_right ?_ ht.le)
    exact_mod_cast Nat.factorial_le (Nat.mul_le_mul_left _ hs)
  let P := Z.image Y
  let W : (ι → ℝ) → ℝ := fun p => ∑ z ∈ Z.filter fun z => Y z = p, w z
  have cP : P.card ≤ s := Finset.card_image_le.trans hs
  -- the class sums of the moved points
  have cls : ∀ B : Finset ι, B.card = b → ∀ p : ι → ℝ,
      t * |∑ r ∈ P.filter fun r => ∀ i ∉ B, r i = p i, W r| ≤ ω := by
    intro B hB p
    have e : ∑ r ∈ P.filter fun r => ∀ i ∉ B, r i = p i, W r =
        ∑ z ∈ Z.filter fun z => ∀ i ∉ B, Y z i = p i, w z := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Z.filter fun z => ∀ i ∉ B, Y z i = p i)
        (t := P.filter fun r => ∀ i ∉ B, r i = p i) (g := Y) fun z hz => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Y h1, h2⟩]
      refine Finset.sum_congr rfl fun r hr => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by rw [h2]; exact (Finset.mem_filter.mp hr).2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [e]
    refine classes B hB _ (Finset.filter_subset _ _) fun x hx y hy cl => ?_
    obtain ⟨x1, x2⟩ := Finset.mem_filter.mp hx
    obtain ⟨y1, y2⟩ := Finset.mem_sdiff.mp hy
    exact y2 (Finset.mem_filter.mpr ⟨y1, fun i hi => by rw [← Yc B hB x x1 y y1 cl i hi, x2 i hi]⟩)
  -- each mass is small
  have mass : ∀ p ∈ P, |W p| ≤ s.factorial * (ω / t) := by
    let R := {B : Finset ι // B.card = b} × P
    let M : R → P → ℤ := fun r p => if ∀ i ∉ r.1.1, p.1 i = r.2.1 i then 1 else 0
    have Ms : ∀ (f : P → ℝ) (r : R), ∑ p, (M r p : ℝ) * f p =
        ∑ p : P with ∀ i ∉ r.1.1, p.1 i = r.2.1 i, f p := by
      intro f r
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [M]
      split_ifs <;> simp
    obtain ⟨y, hy, ny⟩ := near_kernel M (fun r p => by simp only [M]; split_ifs <;> simp)
      (fun p : P => W p) (δ := ω / t) (by positivity) (fun r => by
        rw [Ms]
        have := cls r.1.1 r.1.2 r.2.1
        rw [le_div_iff₀ ht, mul_comm]
        convert this using 3
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort P])
    have zero : ∀ p, y p = 0 := by
      by_contra no
      push Not at no
      obtain ⟨p₀, h0⟩ := no
      let Q := (univ.filter fun p : P => y p ≠ 0).image Subtype.val
      have pairs : paired (allBlocks ι b) Q := by
        intro z hz B hB
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        have ne := (Finset.mem_filter.mp hp).2
        have sum := hy (⟨B, hB⟩, p)
        rw [Ms] at sum
        have mem : p ∈ univ.filter fun p' : P => ∀ i ∉ B, p'.1 i = p.1 i :=
          Finset.mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
        rw [← Finset.add_sum_erase _ _ mem] at sum
        obtain ⟨p', hp', ne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (fun e => ne (by
          rw [e, add_zero] at sum; exact sum))
        obtain ⟨d, h⟩ := Finset.mem_erase.mp hp'
        exact ⟨p', Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _, ne'⟩),
          fun e => d (Subtype.ext e), (Finset.mem_filter.mp h).2⟩
      have big := (good_card hb hm univ card_univ Q Q c (fun z hz => by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨z, hz, e⟩ := Finset.mem_image.mp p.2
          rw [← e]; exact Ys z hz)
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ p₀, h0⟩)⟩
        (good_univ pairs (meets_self _ _))).1
      have : Q.card ≤ P.card := Finset.card_le_card fun z hz => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
        exact p.2
      omega
    intro p hp
    have := ny ⟨p, hp⟩
    rw [zero, sub_zero, Fintype.card_coe] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Nat.factorial_le cP
  -- the side A is a union of classes of moved points
  have side : ∑ z ∈ A, w z = ∑ p ∈ A.image Y, W p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := A.image Y) (g := Y)
      fun z hz => Finset.mem_image_of_mem Y hz]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [Finset.mem_filter]
    refine ⟨fun h => ⟨hA h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    by_contra no
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hp
    have f := far x hx z (Finset.mem_sdiff.mpr ⟨h.1, no⟩)
    have n1 := near x (hA hx)
    have n2 := near z h.1
    have : dist x z ≤ dist x (Y x) + dist (Y x) z := dist_triangle _ _ _
    rw [e, ← h.2, dist_comm (Y z) z] at this
    rw [e, ← h.2] at n1
    linarith
  rw [side]
  have sub : A.image Y ⊆ P := Finset.image_subset_image hA
  have b1 : |∑ p ∈ A.image Y, W p| ≤ s * (s.factorial * (ω / t)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun p hp => mass p (sub hp)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_le_card sub).trans cP
  calc t * |∑ p ∈ A.image Y, W p| ≤ t * (s * (s.factorial * (ω / t))) :=
        mul_le_mul_of_nonneg_left b1 ht.le
    _ = s * s.factorial * ω := by field_simp

end Transfer
end ChangingBlocks
