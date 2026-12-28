module

public import Review.CliqueCountProof.CliqueFibres

@[expose] public section
/-!
# Adding one data edge controls one low bit

A selector u outside a clique C acquires a neighbour x inside it. The
outside choice A containing u has exactly j common core neighbours beforehand.
Every omission from A other than u frees at least one more core vertex.
The other data edges can be arbitrary subject to these local hypotheses.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

structure Switch (G H : SimpleGraph V) (C A : Finset V) (u x : V) (j : ℕ) : Prop where
  core : G.IsClique (C : Set V)
  address : A ∈ outside G C
  selector : u ∈ A
  data : x ∈ C
  absent : ¬ G.Adj x u
  add : ∀ p q, H.Adj p q ↔ G.Adj p q ∨ (p = x ∧ q = u) ∨ (p = u ∧ q = x)
  covers : ∀ y, y ∉ C → G.Adj u y → G.Adj x y → y ∈ A
  sees : ∀ y ∈ A, y ≠ u → G.Adj x y
  places : #(common G C A) = j
  release : ∀ y ∈ A, y ≠ u → ∃ v ∈ C, ¬G.Adj v y ∧ ∀ p ∈ A, p ≠ y → G.Adj v p

namespace Switch

variable {G H : SimpleGraph V} {C A : Finset V} {u x : V} {j : ℕ} (h : Switch G H C A u x j)
include h

lemma more : G ≤ H := fun a b hab => (h.add a b).mpr (.inl hab)

lemma grows (S : Finset V) : common G C S ⊆ common H C S := by
  intro y hy
  obtain ⟨hc,hy⟩ := mem_common.mp hy
  exact mem_common.mpr ⟨hc,fun z hz => h.more (hy z hz)⟩

lemma fixed : outside H C = outside G C := by
  ext S
  rw [mem_outside, mem_outside]
  refine ⟨fun ⟨hs,hd⟩ => ⟨?_,hd⟩,fun ⟨hs,hd⟩ => ⟨hs.mono h.more,hd⟩⟩
  intro a ha b hb hne
  rcases (h.add a b).mp (hs ha hb hne) with e | ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact e
  · exact (disjoint_left.mp hd ha h.data).elim
  · exact (disjoint_left.mp hd hb h.data).elim

lemma back {y : V} (hy : y ∈ C) (z : V) (he : H.Adj y z)
    (hmiss : y ≠ x ∨ z ≠ u) : G.Adj y z := by
  rcases (h.add y z).mp he with e | ⟨rfl,rfl⟩ | ⟨rfl,_⟩
  · exact e
  · simp at hmiss
  · exact (disjoint_left.mp (mem_outside.mp h.address).2 h.selector hy).elim

lemma full : #(common H C A) = j+1 := by
  have hx : x ∉ common G C A := fun hm => h.absent ((mem_common.mp hm).2 u h.selector)
  have id : common H C A = insert x (common G C A) := by
    ext y
    rw [mem_insert]
    constructor
    · intro hy
      by_cases he : y = x
      · exact Or.inl he
      obtain ⟨hc,hy⟩ := mem_common.mp hy
      exact Or.inr (mem_common.mpr ⟨hc,fun z hz => h.back hc z (hy z hz) (.inl he)⟩)
    · rintro (eq|hy)
      · subst y
        refine mem_common.mpr ⟨h.data,fun z hz => ?_⟩
        by_cases he : z = u
        · exact (h.add x z).mpr (.inr (.inl ⟨rfl,he⟩))
        · exact h.more (h.sees z hz he)
      · exact h.grows A hy
  rw [id, card_insert_of_notMem hx, h.places]

lemma other {S : Finset V} (hs : S ∈ outside G C) (hne : S ≠ A) :
    common H C S = common G C S ∨ j < #(common G C S) := by
  by_cases hm : u ∈ S ∧ x ∈ common H C S
  · right
    obtain ⟨hs,hd⟩ := mem_outside.mp hs
    have sub : S ⊆ A := by
      intro y hy
      by_cases he : y = u
      · exact he ▸ h.selector
      have hx := (mem_common.mp hm.2).2 y hy
      exact h.covers y (disjoint_left.mp hd hy) (hs hm.1 hy (Ne.symm he))
        (h.back h.data y hx (.inr he))
    have missing : ¬A ⊆ S := fun hs' => hne (Subset.antisymm sub hs')
    obtain ⟨y,hy,hys⟩ := not_subset.mp missing
    obtain ⟨v,hv,hvy,rest⟩ := h.release y hy (fun eq => hys (eq ▸ hm.1))
    rw [← h.places]
    refine card_lt_card ⟨common_anti sub,fun he => hvy ?_⟩
    have vm : v ∈ common G C S :=
      mem_common.mpr ⟨hv,fun z hz => rest z (sub hz) (fun eq => hys (eq ▸ hz))⟩
    exact (mem_common.mp (he vm)).2 y hy
  · left
    refine Subset.antisymm ?_ (h.grows S)
    intro y hy
    have hc := (mem_common.mp hy).1
    refine mem_common.mpr ⟨hc,fun z hz => h.back hc z ((mem_common.mp hy).2 z hz) ?_⟩
    by_cases he : y = x
    · exact .inr fun eq => hm ⟨eq ▸ hz,he ▸ hy⟩
    · exact .inl he

omit h in
private lemma mod_sum {α : Type*} {s : Finset α} {f g : α → ℕ} {m : ℕ}
    (hf : ∀ a ∈ s, f a ≡ g a [MOD m]) :
    (∑ a ∈ s, f a) ≡ (∑ a ∈ s, g a) [MOD m] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (hf _ (mem_insert_self ..)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem toggle : #(cliques H) ≡ #(cliques G) + 2^j [MOD 2^(j+1)] := by
  rw [core_sum (h.core.mono h.more),core_sum h.core,h.fixed,
      ← add_sum_erase _ _ h.address, ← add_sum_erase _ (fun S => 2 ^ #(common G C S)) h.address,
      h.full,h.places,pow_succ,mul_two,add_right_comm (2^j) _ (2^j)]
  refine Nat.ModEq.add_left _ (mod_sum ?_)
  intro S hs
  obtain ⟨hne,hs⟩ := mem_erase.mp hs
  rcases h.other hs hne with eq|hlt
  · rw [eq]
  have hh := hlt.trans_le (card_le_card (h.grows S))
  rw [← mul_two, ← pow_succ]
  exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hh)).trans
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hlt)).symm

end Switch

lemma next_bit {m a y : ℕ} (hm : 0 < m) (ha : a ≡ y [MOD m]) :
    a ≡ y [MOD m*2] ∨ a+m ≡ y [MOD m*2] := by
  unfold Nat.ModEq at *
  simp only [Nat.mod_mul, Nat.add_div_right _ hm, Nat.add_mod_right, ha]
  rcases (show a/m%2 = y/m%2 ∨ (a/m+1)%2 = y/m%2 by omega) with h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

/-- Lift a residue already fixed below place a. The count may have a
constant offset from a previously chosen part of the graph. -/
theorem lift_word {a b : ℕ} (F : Finset ℕ → ℕ)
    (step : ∀ j < b, ∀ w ⊆ range j, F (insert j w) ≡ F w + 2^(a+j) [MOD 2^(a+j+1)])
    (y : ℕ) (start : F ∅ ≡ y [MOD 2^a]) :
    ∃ w ⊆ range b, F w ≡ y [MOD 2^(a+b)] := by
  induction b with
  | zero => exact ⟨∅,empty_subset _,start⟩
  | succ b ih =>
    obtain ⟨w,hw,eq⟩ := ih (fun j hj => step j (by omega))
    have sub := hw.trans (range_mono (show b ≤ b+1 by omega))
    rcases next_bit (Nat.two_pow_pos _) eq with hy|hy
    · exact ⟨w,sub,by rwa [← add_assoc,pow_succ]⟩
    · refine ⟨insert b w,insert_subset (mem_range.mpr (by omega)) sub,?_⟩
      rw [← add_assoc]
      exact (step b (by omega) w hw).trans (by rwa [pow_succ])

/-- The edge condition need only hold along paths from the lowest bit upwards.
In particular no assumption of independence between partial choices is needed. -/
theorem all_residues {b : ℕ} (G : Finset ℕ → SimpleGraph V)
    (step : ∀ j < b, ∀ w ⊆ range j, ∃ C A u x, Switch (G w) (G (insert j w)) C A u x j)
    (y : ℕ) : ∃ w ⊆ range b, #(cliques (G w)) ≡ y [MOD 2^b] := by
  suffices h : ∃ w ⊆ range b, #(cliques (G w)) ≡ y [MOD 2^(0+b)] by simpa using h
  apply lift_word (fun w => #(cliques (G w)))
  · intro j hj w hw
    obtain ⟨_,_,_,_,h⟩ := step j hj w hw
    simpa using h.toggle
  · simp [Nat.ModEq,Nat.mod_one]

end CliqueCounts
