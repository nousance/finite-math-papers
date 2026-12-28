module

public import Review.CubeSectionProof.Sections

@[expose] public section
/-!
# A large section has bounded row supports

Sperner on a subset of equal-sign coefficients suffices for the density
conclusion. No classification of the coefficients is used.
-/

noncomputable section
namespace CubeSections
open Finset
open scoped Classical

lemma central_estimate (n : ℕ) :
    (n+1) * (Nat.centralBinom n)^2 ≤ (4^n)^2 := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    have aux : (n+2) * (2 * (2*n+1))^2 ≤ 16 * (n+1)^3 := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    calc
      _ = (n+2) * ((n+1)*Nat.centralBinom (n+1))^2 := by ring
      _ = (n+2) * (2*(2*n+1))^2 * (Nat.centralBinom n)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ 16 * (n+1)^3 * (Nat.centralBinom n)^2 := Nat.mul_le_mul_right _ aux
      _ = 16 * (n+1)^2 * ((n+1)*(Nat.centralBinom n)^2) := by ring
      _ ≤ 16 * (n+1)^2 * (4^n)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma small_level (M : ℕ) (n : ℕ) (hn : n = (2*M)^2) :
    M * (2 * Nat.centralBinom n) < 2^(2*n) := by
  have h : (M * (2 * Nat.centralBinom n))^2 < (2^(2*n))^2 := by
    calc
      _ = n * (Nat.centralBinom n)^2 := by rw [hn]; ring
      _ < (n+1) * (Nat.centralBinom n)^2 := by
        have hp := Nat.centralBinom_pos n
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (4^n)^2 := central_estimate n
      _ = _ := by rw [pow_mul]; rfl
  exact lt_of_not_ge fun h' => (not_le.mpr h) (Nat.pow_le_pow_left h' _)

variable {ι J : Type*} [DecidableEq ι]

lemma local_sperner {s : Finset ι} (F : Finset (Finset ι))
    (hs : ∀ x ∈ F, x ⊆ s)
    (ha : ∀ x ∈ F, ∀ y ∈ F, x ⊆ y → x = y) :
    #F ≤ Nat.choose #s (#s/2) := by
  let g := fun x : Finset ι => x.subtype (· ∈ s)
  have he : ∀ x ∈ F, (g x).map (Function.Embedding.subtype (· ∈ s)) = x :=
    fun x hx => subtype_map_of_mem fun _ hi => hs x hx hi
  have hh : IsAntichain (· ⊆ ·) (↑(F.image g) : Set (Finset ↥s)) := by
    intro u hu v hv hne hsub
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    apply hne
    apply congrArg g
    apply ha x hx y hy
    rw [← he x hx, ← he y hy]
    intro i hi
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    exact mem_map.mpr ⟨u, hsub hu, rfl⟩
  have hinj : Set.InjOn g (↑F) := by
    intro x hx y hy h
    rw [← he x hx, ← he y hy,h]
  simpa only [card_image_of_injOn hinj, Fintype.card_coe] using hh.sperner

def level (s : Finset ι) (f : ι → ℝ) (z : ℝ) :=
  s.powerset.filter fun x => ∑ i ∈ x, f i = z

lemma level_bound {s : Finset ι} (f : ι → ℝ) (z : ℝ)
    (hf : (∀ i ∈ s, 0 < f i) ∨ (∀ i ∈ s, f i < 0)) :
    #(level s f z) ≤ Nat.choose #s (#s/2) := by
  apply local_sperner (s := s)
  · exact fun x hx => mem_powerset.mp (mem_filter.mp hx).1
  intro x hx y hy hxy
  have ex := (mem_filter.mp hx).2
  have ey := (mem_filter.mp hy).2
  have ys := mem_powerset.mp (mem_filter.mp hy).1
  have ez : ∑ i ∈ y \ x, f i = 0 := by
    have h := sum_sdiff hxy (f := f)
    rw [ex, ey] at h
    linarith
  apply Subset.antisymm hxy
  by_contra h
  rcases hf with hp|hn
  · have hpos : 0 < ∑ i ∈ y \ x, f i :=
      sum_pos (fun i hi => hp i (ys (mem_sdiff.mp hi).1)) (sdiff_nonempty.mpr h)
    exact (ne_of_gt hpos) ez
  · have hneg : (∑ i ∈ y \ x, f i) < 0 :=
      sum_neg (fun i hi => hn i (ys (mem_sdiff.mp hi).1)) (sdiff_nonempty.mpr h)
    exact (ne_of_lt hneg) ez

lemma same_sign {s : Finset ι} (a : J → ι → ℝ) (b : J → ℝ) (j : J)
    (hf : (∀ i ∈ s, 0 < a j i) ∨ (∀ i ∈ s, a j i < 0)) :
    #(solutions s a b) ≤ 2 * Nat.choose #s (#s/2) := by
  let E := level s (a j) (-b j)
  let F := level s (a j) (1-b j)
  have h : solutions s a b ⊆ E ∪ F := by
    intro x hx
    obtain ⟨hu, he⟩ := mem_solutions.mp hx
    have hm := mem_powerset.mpr hu
    apply mem_union.mpr
    rcases he j with h0 | h1
    · exact Or.inl (mem_filter.mpr ⟨hm, by linarith⟩)
    · exact Or.inr (mem_filter.mpr ⟨hm, by linarith⟩)
  rw [two_mul]
  exact le_trans (card_le_card h) <| le_trans (card_union_le _ _)
    (Nat.add_le_add (level_bound _ _ hf) (level_bound _ _ hf))


lemma bound_sign_block {s c : Finset ι} (hc : c ⊆ s) {a : J → ι → ℝ}
    {b : J → ℝ} {M : ℕ} (hd : 2^#s ≤ M * #(solutions s a b)) (j : J)
    (hsign : (∀ i ∈ c, 0 < a j i) ∨ (∀ i ∈ c, a j i < 0)) :
    #c < 2*((2*M)^2) := by
  by_contra! hg
  let n := (2*M)^2
  obtain ⟨u, hu, hcard⟩ := exists_subset_card_eq hg
  have hsub := hu.trans hc
  have hu' : (∀ i ∈ u, 0 < a j i) ∨ (∀ i ∈ u, a j i < 0) :=
    hsign.imp (fun h i hi => h i (hu hi)) (fun h i hi => h i (hu hi))
  have he : s \ (s \ u) = u := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => by tauto, fun hi => ⟨hsub hi, by tauto⟩⟩
  rw [split_count (sdiff_subset (s := s) (t := u)), he, mul_sum] at hd
  apply (not_lt.mpr hd)
  calc
    _ < ∑ _x ∈ (s \ u).powerset, (2:ℕ)^#u := by
      apply sum_lt_sum_of_nonempty
      · exact powerset_nonempty _
      intro x _
      apply lt_of_le_of_lt (Nat.mul_le_mul_left M (same_sign a _ j hu'))
      rw [hcard, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact small_level M n rfl
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_powerset, ← pow_add, card_sdiff_add_card_eq_card hsub]

def support (s : Finset ι) (f : ι → ℝ) := s.filter fun i => f i ≠ 0

omit [DecidableEq ι] in
@[simp] lemma mem_support {s : Finset ι} {f : ι → ℝ} {i : ι} :
    i ∈ support s f ↔ i ∈ s ∧ f i ≠ 0 := mem_filter

theorem width {s : Finset ι} {a : J → ι → ℝ} {b : J → ℝ} {M : ℕ}
    (hd : 2^#s ≤ M * #(solutions s a b)) (j : J) :
    #(support s (a j)) ≤ 4*((2*M)^2) := by
  let P := s.filter fun i => 0 < a j i
  let Q := s.filter fun i => a j i < 0
  have hp : #P < 2*((2*M)^2) := bound_sign_block (filter_subset _ _) hd j
    (Or.inl fun _ h => (mem_filter.mp h).2)
  have hq : #Q < 2*((2*M)^2) := bound_sign_block (filter_subset _ _) hd j
    (Or.inr fun _ h => (mem_filter.mp h).2)
  have hs : support s (a j) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨h,k⟩ := mem_support.mp hi
    exact mem_union.mpr (k.lt_or_gt.symm.imp
      (fun t => mem_filter.mpr ⟨h,t⟩) (fun t => mem_filter.mpr ⟨h,t⟩))
  have hle := (card_le_card hs).trans (card_union_le P Q)
  omega

end CubeSections
