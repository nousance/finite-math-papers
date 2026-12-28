module

public import Review.CubeSectionProof.BinaryWeight
public import Review.CubeSectionProof.CliqueRigid

@[expose] public section
/-!
# Four separated positions above three sixteenths force a small exterior
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

open Rigidity
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Finset V} {E : Finset ℕ}

/-- Four of the set bits have large intervening gaps. -/
def separatedFour (E : Finset ℕ) := ∃ A ⊆ E, #A = 4 ∧ Separated A 54

theorem two_expensive (hc : G.IsClique (C : Set V)) (hw : #(Cᶜ) ≤ 9)
    (he : #(cliques G) = binarySum E) (hg : separatedFour E) :
    2 ≤ #(expensive G C 5) := by
  rw [core_sum hc] at he
  obtain ⟨A,sub,size,hs⟩ := hg
  obtain ⟨r,hr⟩ := Digits.representatives (outside_bound G C) he
  let H := expensive G C 5
  let F := fun i => r i ∩ H
  have against (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hlt : i < j) (eq : F i = F j) :
      False := by
    have h1 := hr i (sub hi)
    have h2 := hr j (sub hj)
    have h3 := grouped (d := 4) h1.1 eq
    have h4 := hs i hi j hj hlt
    omega
  have inj : Set.InjOn F A := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|h|gt
    · exact (against _ hi _ hj lt eq).elim
    · exact h
    · exact (against _ hj _ hi gt eq.symm).elim
  have hcard : #A ≤ #(H.powerset) := card_le_card_of_injOn F
    (fun _ _ => mem_powerset.mpr inter_subset_right) inj
  rw [size,card_powerset] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

lemma at_most_three (hc : G.IsClique (C : Set V)) (mx : ∀ S ∈ cliques G, #S ≤ #C)
    (hn : 5 ≤ Fintype.card V) (big : 3*2^(Fintype.card V-4) < #(cliques G))
    (hh : 2 ≤ #(expensive G C 5)) : #(Cᶜ) ≤ 3 := by
  let H := expensive G C 5
  have h := retained_sum hc mx H (filter_subset _ _)
  have e := (expensive_preserves hc 5 hn).1
  change 2 ≤ #H at hh
  by_contra! hz
  have h1 : 2^(Fintype.card V-#H) ≤ 4 * 2^(Fintype.card V-4) := by
    rw [show 4 = (2:ℕ)^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^#C ≤ 2^(Fintype.card V-4) := by
    rw [card_compl] at hz
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2*2^(Fintype.card V-5) = 2^(Fintype.card V-4) := by
    rw [←pow_succ',show Fintype.card V-5+1 = Fintype.card V-4 by omega]
  unfold H at h h1
  omega

lemma exterior (hc : G.IsClique (C : Set V)) (mx : ∀ S ∈ cliques G, #S ≤ #C)
    (hn : 5 ≤ Fintype.card V) (big : 3*2^(Fintype.card V-4) < #(cliques G))
    (he : #(cliques G) = binarySum E) (hg : separatedFour E) (hw : 5 ≤ #E) :
    #(Cᶜ) = 3 ∧ 2 ≤ #(expensive G C 5) := by
  have gt : 2^(Fintype.card V-3) < #(cliques G) := by
    rw [show Fintype.card V-3 = Fintype.card V-4+1 by omega,pow_succ]
    omega
  have hh := two_expensive hc (small_exterior hc mx gt) he hg
  refine ⟨le_antisymm (at_most_three hc mx hn big hh) ?_,hh⟩
  have w := sum_weight (outside G C) (fun S => 2^#(common G C S))
    (n := 1) (fun _ _ => power_weight _)
  rw [←core_sum hc,he,mul_one] at w
  have b := w.count.trans (outside_bound G C)
  by_contra! lt
  have := b.trans (Nat.pow_le_pow_right (by decide) (show #(Cᶜ) ≤ 2 by omega))
  omega

theorem misses_one (hc : G.IsClique (C : Set V)) (mx : ∀ S ∈ cliques G, #S ≤ #C)
    (hn : 5 ≤ Fintype.card V) (big : 3*2^(Fintype.card V-4) < #(cliques G))
    (hw : #(Cᶜ) = 3) (hh : 2 ≤ #(expensive G C 5)) :
    ∃ p ∈ Cᶜ, #(missed G C p) = 1 := by
  let H := expensive G C 5
  let A := (outside G C).filter (avoids H)
  let f := fun S => (2:ℕ)^#(common G C S)
  have hem : ∅ ∈ A := by simp [A,avoids,mem_outside]
  have hsize : #A ≤ 2 := by
    have sub : A ⊆ (Cᶜ \ H).powerset := by
      intro S hs
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      exact mem_powerset.mpr fun _ hi =>
        mem_sdiff.mpr ⟨outside_subset hs hi,disjoint_left.mp hd hi⟩
    apply (card_le_card sub).trans
    rw [card_powerset,card_sdiff_of_subset (show H ⊆ Cᶜ from filter_subset _ _)]
    change 2 ≤ #H at hh
    exact Nat.pow_le_pow_right (by decide) (show #(Cᶜ)-#H ≤ 1 by omega)
  have e : 2*(#(cliques G) - ∑ S ∈ A, f S) ≤ 2^(Fintype.card V-5) :=
    (expensive_preserves hc 5 hn).1
  have h0 : f ∅ = 4*2^(Fintype.card V-5) := by
    have h : #C = 2+(Fintype.card V-5) := by rw [card_compl] at hw; omega
    simp only [f,common,notMem_empty,IsEmpty.forall_iff,implies_true,filter_true]
    rw [h,pow_add]
    rfl
  have hi : 2^(Fintype.card V-4) = 2*2^(Fintype.card V-5) := by
    rw [←pow_succ',show Fintype.card V-5+1 = Fintype.card V-4 by omega]
  rw [hi] at big
  rw [←add_sum_erase _ _ hem] at e
  have ex : ∃ S ∈ A.erase ∅, 2^(Fintype.card V-5) < f S := by
    by_contra! bad
    have t := sum_le_card_nsmul (A.erase ∅) f _ bad
    rw [smul_eq_mul] at t
    have c := card_erase_add_one hem
    have z := t.trans (Nat.mul_le_mul_right _ (show #(A.erase ∅) ≤ 1 by omega))
    rw [one_mul] at z
    change (∑ x ∈ A.erase ∅, f x) ≤ 2^(Fintype.card V-5) at z
    omega
  obtain ⟨S,hs,hf⟩ := ex
  have hne := (mem_erase.mp hs).1
  have hS := (mem_filter.mp (mem_erase.mp hs).2).1
  obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp hne
  have hx := outside_subset hS hp
  refine ⟨p,hx,?_⟩
  have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hf
  have hmax := common_max hc mx hS
  have hp' := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
  have hj := common_lost (G := G) (C := C) hp
  have hl : S = {p} := by
    rw [card_compl] at hw
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
      (by rw [card_singleton]; omega) |>.symm
  have eg : common G C S = C \ missed G C p := by ext; simp [hl]; tauto
  rw [eg,card_sdiff_of_subset (show missed G C p ⊆ C from filter_subset _ _)] at hmax
  rw [card_compl] at hw
  omega

end CliqueCounts.Triples
