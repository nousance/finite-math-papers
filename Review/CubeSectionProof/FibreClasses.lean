module

public import Review.CubeSectionProof.LargeFibres

@[expose] public section
/-!
# A bounded coefficient per loss, with loss zero always present
-/
noncomputable section
namespace CubeSections

open Finset
open scoped Classical

def Description (k H d n : ℕ) : Prop :=
  ∃ h ≤ H, ∃ L : Finset ℕ, 0 ∈ L ∧ #L ≤ 2^d ∧
    ∃ w : ℕ → ℕ, (∀ i, w i ≤ 2^H) ∧ n = ∑ i ∈ L, 2^(k-h-i) * w i

namespace Unary
variable {ι J : Type*} [DecidableEq ι] {s X E : Finset ι} {a : J → ι → ℝ}
  {b : J → ℝ} {d r H : ℕ}

private lemma dimension (he : E ⊆ s) :
    #(free s a b) = #s-#E-#(forced s a b \ E) + #(free s a b ∩ E) := by
  have sub : forced s a b \ E ⊆ s \ E := sdiff_subset_sdiff (forced_sub ..) (Subset.refl _)
  have eq : (s \ E) \ (forced s a b \ E) = free s a b \ E := by
    ext i
    have h : i ∈ free s a b → i ∈ s := fun hi => free_sub _ _ _ hi
    simp only [forced,mem_sdiff]
    tauto
  rw [← card_sdiff_of_subset he,← card_sdiff_of_subset sub,eq,card_sdiff_add_card_inter]

def coefficient (s E : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) (x : Finset ι) :=
  2^#(free s a (shift a b x) ∩ E)

lemma grouped (hu : Single s a) (he : E ⊆ s) :
    let f := loss s E a b
    let F := feasible X s a b
    let w := fun i => ∑ x ∈ F with f x = i, coefficient s E a b x
    (∀ i, w i ≤ 2^(#X+#E)) ∧
    (∑ x ∈ X.powerset, #(solutions s a (shift a b x))) =
      ∑ i ∈ F.image f, 2^(#s-#E-i) * w i := by
  intro f F w
  constructor
  · intro i
    have hs : F.filter (fun x => f x = i) ⊆ X.powerset :=
      (filter_subset _ _).trans (filter_subset _ _)
    have hb (x : Finset ι) : coefficient s E a b x ≤ 2^#E :=
      Nat.pow_le_pow_right (by decide) (card_le_card inter_subset_right)
    rw [pow_add,← card_powerset X]
    exact (sum_le_card_nsmul _ _ _ (fun _ _ => hb _)).trans (Nat.mul_le_mul_right _ (card_le_card hs))
  let n := fun x => #(solutions s a (shift a b x))
  have hc : (∑ x ∈ F, n x) = ∑ x ∈ X.powerset, n x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hn
    exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hx,card_pos.mp h⟩)
  change (∑ x ∈ X.powerset, n x) = _
  rw [← hc,← sum_fiberwise_of_maps_to (s := F) (t := F.image f)
    (g := f) (fun _ h => mem_image_of_mem f h) n]
  apply sum_congr rfl
  intro i _
  unfold w
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hfx,rfl⟩ := mem_filter.mp hx
  change #(solutions s a (shift a b x)) = _
  rw [size hu (mem_filter.mp hfx).2,dimension he,pow_add]
  rfl

theorem describe (hu : Single s a)
    (hd : Dense d r (#X + #s) (∑ x ∈ X.powerset, #(solutions s a (shift a b x))))
    (hh : #X + 2^#X*r ≤ H) :
    Description (#X+#s) H d (∑ x ∈ X.powerset, #(solutions s a (shift a b x))) := by
  let Z := large X s a b r
  let E := exceptions Z s a b
  have hz := many_large hu hd
  have hne : Z.Nonempty := by
    change 2^#X < #Z*2^(d+1) at hz
    by_contra! he
    simp [he] at hz
  have hE : #X+#E ≤ H := (Nat.add_le_add_left exceptions_bound _).trans hh
  obtain ⟨h1,h2⟩ := grouped (X := X) (b := b) hu (show E ⊆ s from exceptions_sub)
  refine ⟨_,hE,_,free_class hne (filter_subset _ _),few_losses hu large_sub hz,
    _,fun i => (h1 i).trans (Nat.pow_le_pow_right (by decide) hE),?_⟩
  rw [Nat.add_sub_add_left]
  exact h2

end Unary
end CubeSections
