module

public import Review.CubeSectionProof.PackProjection
public import Review.CubeSectionProof.UnaryFibres

@[expose] public section
/-!
# A test distinguishing freedom patterns

Take a test on a bit free over every member of Z. Its offset there
is unique. On any other feasible fibre its offset differs by 0 or ±1.
It distinguishes a forced value from a free one by a unit difference.
-/
noncomputable section
namespace CubeSections.Unary
open Finset
open scoped Classical

lemma same_offset {z t u : ℝ} (hu : u ≠ 0) (hz : Allows z u) (ht : Allows t u) :
    z = t := by
  rcases hz with ⟨h|h,k|k⟩ <;> rcases ht with ⟨p|p,q|q⟩ <;> first | linarith | exact (hu (by linarith)).elim

private lemma ternary {z t u : ℝ} (hz : Allows z u) (ht : bit t ∨ bit (t+u)) :
    t-z = 0 ∨ t-z = 1 ∨ t-z = -1 := by
  rcases ht with h|h
  · rcases hz.1 with h'|h' <;> rcases h with h|h <;>
      first | left; linarith | right; left; linarith | right; right; linarith
  rcases hz.2 with h'|h' <;> rcases h with h|h <;>
    first | left; linarith | right; left; linarith | right; right; linarith

private lemma integral {z t u : ℝ} (hz : Allows z u) (ht : bit t ∨ bit (t+u)) :
    ∃ b : ℤ, t-z = b := by
  rcases ternary hz ht with h|h|h
  · exact ⟨0,by simpa⟩
  · exact ⟨1,by simpa⟩
  · exact ⟨-1,by simpa⟩

variable {ι J : Type*} [DecidableEq ι] {s X : Finset ι}
  {a : J → ι → ℝ} {b : J → ℝ} {i : ι} {j : J}

def feasible (X s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) :=
  X.powerset.filter fun x => (solutions s a (shift a b x)).Nonempty

def exceptions (Z : Finset (Finset ι)) (s : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) :=
  Z.biUnion fun x => forced s a (shift a b x)

def loss (s E : Finset ι) (a : J → ι → ℝ) (b : J → ℝ) (x : Finset ι) :=
  #(forced s a (shift a b x) \ E)

lemma outside_all {Z : Finset (Finset ι)} {x : Finset ι}
    (hi : i ∈ s) (h : a j i ≠ 0) (hne : i ∉ exceptions Z s a b) (hx : x ∈ Z) :
    Allows (shift a b x j) (a j i) := by
  by_contra hn
  exact hne (mem_biUnion.mpr ⟨x,hx,forced_iff.mpr ⟨hi,j,h,hn⟩⟩)

private lemma test_for {E x y : Finset ι} (hlt : loss s E a b y < loss s E a b x) :
    ∃ i ∈ s, i ∉ E ∧ ∃ j, a j i ≠ 0 ∧
      Allows (shift a b y j) (a j i) ∧ ¬Allows (shift a b x j) (a j i) := by
  have hn : ¬(forced s a (shift a b x) \ E ⊆ forced s a (shift a b y) \ E) :=
    fun h => hlt.not_ge (card_le_card h)
  obtain ⟨i,hi,hne⟩ := not_subset.mp hn
  obtain ⟨hif,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hs,j,hj,hx⟩ := forced_iff.mp hif
  exact ⟨i,hs,hn,j,hj,by
    by_contra h
    exact hne (mem_sdiff.mpr ⟨forced_iff.mpr ⟨hs,j,hj,h⟩,hn⟩),hx⟩

private lemma distinguishing {Z : Finset (Finset ι)} {x y : Finset ι} (hu : Single s a)
    (hx : x ∈ feasible X s a b) (hy : y ∈ feasible X s a b)
    (hne : loss s (exceptions Z s a b) a b x ≠ loss s (exceptions Z s a b) a b y) :
    ∃ c : ι → ℝ,
      (∀ u ∈ Z, ∀ v ∈ Z, (∑ l ∈ u, c l) = ∑ l ∈ v, c l) ∧
      (∀ u ∈ feasible X s a b, ∀ v ∈ feasible X s a b,
        ∃ z : ℤ, (∑ l ∈ u, c l) - (∑ l ∈ v, c l) = z) ∧
      ((∑ l ∈ x, c l) - (∑ l ∈ y, c l) = 1 ∨ (∑ l ∈ x, c l) - (∑ l ∈ y, c l) = -1) := by
  wlog hlt : loss s (exceptions Z s a b) a b y < loss s (exceptions Z s a b) a b x
    generalizing x y
  · obtain ⟨c,hc,hi,h⟩ := this hy hx hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne)
    exact ⟨c,hc,hi,by rcases h with hh|hh; right; linarith; left; linarith⟩
  obtain ⟨i,hi,hnot,j,hj,good,bad⟩ := test_for hlt
  refine ⟨a j,?_,?_,?_⟩
  · intro u hu v hv
    exact add_left_cancel (same_offset hj (outside_all hi hj hnot hu) (outside_all hi hj hnot hv))
  · intro u h v k
    obtain ⟨r,hr⟩ := integral good (possible hu hi hj (mem_filter.mp h).2)
    obtain ⟨s,hs⟩ := integral good (possible hu hi hj (mem_filter.mp k).2)
    refine ⟨r-s,?_⟩
    unfold shift at hr hs
    push_cast
    linarith
  · have hn : shift a b x j - shift a b y j ≠ 0 :=
      fun he => bad ((sub_eq_zero.mp he).symm ▸ good)
    have v := (ternary good (possible hu hi hj (mem_filter.mp hx).2)).resolve_left hn
    unfold shift at v
    rcases v with h|h
    · left; linarith
    · right; linarith

theorem few_losses {Z : Finset (Finset ι)} {d : ℕ} (hu : Single s a)
    (hZ : Z ⊆ X.powerset) (hz : 2^#X < #Z*2^(d+1)) :
    #((feasible X s a b).image (loss s (exceptions Z s a b) a b)) ≤ 2^d := by
  let F := feasible X s a b
  let f := loss s (exceptions Z s a b) a b
  let W := F.image f
  have pick (i : ↥W) : ∃ x ∈ F, f x = i.val := mem_image.mp i.property
  choose r hr using pick
  rw [← Fintype.card_coe]
  apply Packing.count r (fun i => mem_powerset.mp (mem_filter.mp (hr i).1).1) hZ hz
  intro i j hn
  have h : f (r i) ≠ f (r j) := by
    rw [(hr i).2,(hr j).2]
    exact fun e => hn (Subtype.ext e)
  obtain ⟨c,hc,hs,hp⟩ := distinguishing hu (hr i).1 (hr j).1 h
  exact ⟨c,hc,fun x y => hs _ (hr x).1 _ (hr y).1,hp⟩

end CubeSections.Unary
