module

public import Review.CubeSectionProof.Levels

@[expose] public section
/-!
# Extracting a bounded set of coordinates

The cost of each exposed block is paid by the increase in density on
a most populous slice. The resulting bound is independent of codimension.
-/

noncomputable section
namespace CubeSections
open Finset
open scoped Classical

variable {ι J : Type*} [DecidableEq ι]

lemma pair_cut {i l : ι} (hne : i ≠ l) (a : J → ι → ℝ) (b : J → ℝ)
    (j : J) (hi : a j i ≠ 0) (hl : a j l ≠ 0) :
    #(solutions {i,l} a b) ≤ 3 := by
  let P : Finset ι := {i,l}
  have h : solutions P a b ⊂ P.powerset := by
    refine ⟨filter_subset _ _, ?_⟩
    intro hall
    have h0 := (mem_solutions.mp (hall (mem_powerset.mpr (empty_subset P)))).2 j
    have h1 := (mem_solutions.mp (hall (mem_powerset.mpr
      (show ({i} : Finset ι) ⊆ P from singleton_subset_iff.mpr (by simp [P]))))).2 j
    have h2 := (mem_solutions.mp (hall (mem_powerset.mpr
      (show ({l} : Finset ι) ⊆ P from singleton_subset_iff.mpr (by simp [P]))))).2 j
    have h3 := (mem_solutions.mp (hall (mem_powerset.mpr (Subset.refl P)))).2 j
    simp [P, hne, bit] at h0 h1 h2 h3
    rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
      rcases h3 with h3|h3 <;> first | exact hi (by linarith) | exact hl (by linarith)
  have hh := card_lt_card h
  have hc : #P = 2 := by simp [P,hne]
  rw [card_powerset, hc] at hh
  exact Nat.le_of_lt_succ hh

lemma three_quarters {s : Finset ι} (a : J → ι → ℝ) (b : J → ℝ)
    (j : J) (hs : 1 < #(support s (a j))) :
    4 * #(solutions s a b) ≤ 3 * 2^#s := by
  obtain ⟨i, hi, l, hl, hne⟩ := one_lt_card.mp hs
  obtain ⟨his, hi⟩ := mem_support.mp hi
  obtain ⟨hls, hl⟩ := mem_support.mp hl
  let P : Finset ι := {i,l}
  have hp : P ⊆ s := insert_subset his (singleton_subset_iff.mpr hls)
  have hc : #P = 2 := by simp [P,hne]
  have he : s \ (s \ P) = P := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => by tauto, fun hx => ⟨hp hx, by tauto⟩⟩
  rw [split_count (sdiff_subset (s := s) (t := P)), he]
  calc
    _ ≤ 4 * ∑ _x ∈ (s \ P).powerset, (3:ℕ) :=
      Nat.mul_le_mul_left 4 (sum_le_sum fun x _ => pair_cut hne _ _ j hi hl)
    _ = 3 * (2^#(s \ P) * 2^#P) := by
      rw [sum_const, smul_eq_mul, card_powerset,hc]
      ring
    _ = _ := by rw [← pow_add,card_sdiff_add_card_eq_card hp]

lemma best_slice {s : Finset ι} (a : J → ι → ℝ) (b : J → ℝ) (j : J) :
    let u := support s (a j)
    let aa : Unit → ι → ℝ := fun _ => a j
    let bb : Unit → ℝ := fun _ => b j
    ∃ b' : J → ℝ, #(solutions s a b) ≤ #(solutions u aa bb) * #(solutions (s \ u) a b') := by
  let u := support s (a j)
  let aa : Unit → ι → ℝ := fun _ => a j
  let bb : Unit → ℝ := fun _ => b j
  let count := fun x => #(solutions (s \ u) a (shift a b x))
  obtain ⟨y, _, hy⟩ := exists_max_image u.powerset count (powerset_nonempty _)
  have hsub : u ⊆ s := filter_subset _ _
  have hvalid : ∀ x, 0 < count x → x ∈ u.powerset → x ∈ solutions u aa bb := by
    intro x hp hx
    obtain ⟨z,hz⟩ := card_pos.mp hp
    obtain ⟨hsz, hz⟩ := mem_solutions.mp hz
    have hzero : ∑ i ∈ z, a j i = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp (hsz hi)
      exact by_contra fun hn => h2 (mem_support.mpr ⟨h1,hn⟩)
    have := hz j
    rw [hzero,add_zero] at this
    exact mem_solutions.mpr ⟨mem_powerset.mp hx, fun _ => this⟩
  have hbound : #(solutions s a b) ≤ #(solutions u aa bb) * count y := by
    rw [split_count hsub]
    change ∑ x ∈ u.powerset, count x ≤ _
    have he : ∑ x ∈ u.powerset, count x = ∑ x ∈ solutions u aa bb, count x := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      exact fun x hx hn => Nat.eq_zero_of_not_pos fun hp => hn (hvalid x hp hx)
    rw [he]
    simpa only [smul_eq_mul] using sum_le_card_nsmul (solutions u aa bb) count
        (count y) (fun x hx => hy x (mem_filter.mp hx).1)
  exact ⟨shift a b y,hbound⟩

lemma dense_slice {s : Finset ι} (a : J → ι → ℝ) (b : J → ℝ)
    (j : J) (hs : 1 < #(support s (a j))) :
    let u := support s (a j)
    ∃ b' : J → ℝ, 4 * #(solutions s a b) ≤ 3 * 2^#u * #(solutions (s \ u) a b') := by
  let u := support s (a j)
  let aa : Unit → ι → ℝ := fun _ => a j
  let bb : Unit → ℝ := fun _ => b j
  have heq : support u (aa ()) = u := by ext; simp [u,aa]
  have hcut := three_quarters aa bb () (s := u) (by rw [heq]; exact hs)
  obtain ⟨c,hbound⟩ := best_slice (s := s) a b j
  refine ⟨c,?_⟩
  exact (Nat.mul_le_mul_left 4 hbound).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hcut)


def widthLimit (M : ℕ) := 4*((2*M)^2)
def headLimit (M : ℕ) := widthLimit M * (3*M)

/-- A bound including the cost of the current density, for induction. -/
lemma amortized {M : ℕ} (a : J → ι → ℝ) (s : Finset ι) (b : J → ℝ)
    (hd : 2^#s ≤ M * #(solutions s a b)) :
    ∃ c ⊆ s, (∀ j, #(support (s \ c) (a j)) ≤ 1) ∧
      #c * 2^#s + headLimit M * #(solutions s a b) ≤ headLimit M * 2^#s := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases h : ∀ j, #(support s (a j)) ≤ 1
    · refine ⟨∅,empty_subset _,by simpa using h, ?_⟩
      simpa using Nat.mul_le_mul_left (headLimit M) (solutions_le s a b)
    push Not at h
    obtain ⟨j,hj⟩ := h
    let u := support s (a j)
    have hu : u ⊆ s := filter_subset _ _
    have hw : #u ≤ widthLimit M := width hd j
    obtain ⟨b',hb'⟩ := dense_slice a b j hj
    let A := #(solutions s a b)
    let B := #(solutions (s \ u) a b')
    let e := (2:ℕ)^#u
    let f := (2:ℕ)^#(s \ u)
    have hb : 4*A ≤ 3*e*B := hb'
    have he : (2:ℕ)^#s = e*f := by
      dsimp [e,f]
      rw [mul_comm,← pow_add,card_sdiff_add_card_eq_card hu]
    rw [he] at hd
    have hshift : e*f + 3*M*A ≤ e * (3*M*B) := by
      calc
        _ ≤ M*A + 3*M*A := Nat.add_le_add_right hd _
        _ = M*(4*A) := by ring
        _ ≤ M*(3*e*B) := Nat.mul_le_mul_left _ hb
        _ = _ := by ring
    have hd' : f ≤ M*B := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < e by unfold e; positivity)
      apply le_trans hd
      have ht : A ≤ e*B := by nlinarith [show 0 ≤ e*B from Nat.zero_le _]
      exact (Nat.mul_le_mul_left M ht).trans (by rw [mul_left_comm])
    have hlt : s \ u ⊂ s := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #u from Nat.lt_trans (by decide) hj)
      exact ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' (hu hi))).2 hi⟩
    obtain ⟨v,hv,hun,hcost⟩ := ih _ hlt b' hd'
    refine ⟨u ∪ v, union_subset hu (hv.trans sdiff_subset),?_,?_⟩
    · have : s \ (u ∪ v) = (s \ u) \ v := by ext; simp; tauto
      rw [this]
      exact hun
    have hstep : #u*(e*f) + headLimit M*A ≤ e*(headLimit M*B) := by
      apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _)
      unfold headLimit
      calc
        _ = widthLimit M * (e*f + 3*M*A) := by ring
        _ ≤ widthLimit M * (e*(3*M*B)) := Nat.mul_le_mul_left _ hshift
        _ = _ := by ring
    rw [he]
    calc
      _ ≤ (#u + #v)*(e*f) + headLimit M*A :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_union_le _ _)) _
      _ = e*(#v*f) + (#u*(e*f)+headLimit M*A) := by ring
      _ ≤ e*(#v*f) + e*(headLimit M*B) := Nat.add_le_add_left hstep _
      _ = e*(#v*f+headLimit M*B) := by ring
      _ ≤ e*(headLimit M*f) := Nat.mul_le_mul_left _ hcost
      _ = headLimit M*(e*f) := by ring

/-- After removing the head, every row contains at most one remaining variable. -/
theorem bounded_head {M : ℕ} (a : J → ι → ℝ) (s : Finset ι) (b : J → ℝ)
    (hd : 2^#s ≤ M * #(solutions s a b)) :
    ∃ c ⊆ s, #c ≤ headLimit M ∧ ∀ j, #(support (s \ c) (a j)) ≤ 1 := by
  obtain ⟨c,hc,hs,hcost⟩ := amortized a s b hd
  exact ⟨c,hc,Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hcost)
    (by positivity),hs⟩

end CubeSections
