module

public import Review.CliqueCountProof.CliquePrefix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# A large count leaves few vertices outside a largest clique

The first inequality is the largest-clique argument of Erdős and Erné
(1986), pp. 236–237. The second bounds the number of expensive vertices
directly by the integral deficit using the one-carry lemma.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*}

/-- Vertices in the core missed by one outside vertex. -/
def missed (G : SimpleGraph V) (C : Finset V) (v : V) : Finset V :=
  C.filter (fun x => ¬G.Adj x v)

@[simp] lemma mem_missed {G : SimpleGraph V} {C : Finset V} {x v : V} :
    x ∈ missed G C v ↔ x ∈ C ∧ ¬G.Adj x v := by simp [missed]

variable [Fintype V]

lemma outside_subset {G : SimpleGraph V} {C S : Finset V}
    (hs : S ∈ outside G C) : S ⊆ Cᶜ :=
  fun _ hi => mem_compl.mpr (disjoint_left.mp (mem_outside.mp hs).2 hi)

omit [Fintype V] in
lemma common_lost {G : SimpleGraph V} {C S : Finset V} {v : V} (hv : v ∈ S) :
    #(common G C S) + #(missed G C v) ≤ #C := by
  have hd : Disjoint (common G C S) (missed G C v) := by
    exact disjoint_left.mpr fun _ h h' => (mem_missed.mp h').2 ((mem_common.mp h).2 v hv)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (fun _ h => (mem_common.mp h).1) (fun _ h => (mem_missed.mp h).1))

lemma common_max {G : SimpleGraph V} {C S : Finset V} (hc : G.IsClique (C : Set V))
    (mx : ∀ T ∈ cliques G, #T ≤ #C) (hs : S ∈ outside G C) :
    #S + #(common G C S) ≤ #C := by
  obtain ⟨hs,hd⟩ := mem_outside.mp hs
  have sub : common G C S ⊆ C := fun _ h => (mem_common.mp h).1
  rw [← card_union_of_disjoint (hd.mono_right sub)]
  apply mx
  apply mem_cliques.mpr
  intro x hx y hy hne
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact hs h k hne
  · exact ((mem_common.mp k).2 x h).symm
  · exact (mem_common.mp h).2 y k
  · exact hc (sub h) (sub k) hne

theorem largest_clique_bound {G : SimpleGraph V} {C : Finset V}
    (hc : G.IsClique (C : Set V)) (mx : ∀ T ∈ cliques G, #T ≤ #C) :
    #(cliques G) * 2^#(Cᶜ) ≤ 2^#C * 3^#(Cᶜ) := by
  have aux (X : Finset V) : (∑ S ∈ X.powerset, 2 ^ #(X \ S)) = (3:ℕ)^#X := by
    simpa using (prod_add (fun _ : V => (1:ℕ)) (fun _ => 2) X).symm
  rw [core_sum hc, sum_mul, ← aux, mul_sum]
  refine le_trans (b := ∑ S ∈ outside G C, 2^#C * 2^#(Cᶜ \ S)) ?_ ?_
  · refine sum_le_sum fun S hs => ?_
    have hs' := outside_subset hs
    rw [← pow_add, ← pow_add,card_sdiff_of_subset hs']
    have := common_max hc mx hs
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact sum_le_sum_of_subset (fun _ hs => mem_powerset.mpr (outside_subset hs))

private lemma width_aux {D w : ℕ} (h : 4 ^ w < 3 ^ w * 2 ^ D) : w ≤ 3 * D := by
  by_contra! ht
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le ht.le
  rw [he, pow_add, pow_add, pow_mul, pow_mul] at h
  apply (not_lt.mpr _ h)
  calc
    _ = (3^3*2)^D * (3:ℕ)^e := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem small_exterior {G : SimpleGraph V} {C : Finset V} {D : ℕ}
    (hc : G.IsClique (C : Set V)) (mx : ∀ T ∈ cliques G, #T ≤ #C)
    (big : 2 ^ (Fintype.card V - D) < #(cliques G)) :
    #(Cᶜ) ≤ 3 * D := by
  apply width_aux
  have hn : Fintype.card V = #C + #(Cᶜ) := by
    rw [card_compl]
    exact (Nat.add_sub_of_le (card_le_univ C)).symm
  have he : 2 ^ Fintype.card V < #(cliques G) * 2^D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show Fintype.card V ≤ Fintype.card V - D + D by omega)).trans_lt
      (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right big (Nat.two_pow_pos _))
  apply Nat.lt_of_mul_lt_mul_left (a := 2^#C)
  calc
    _ = 2 ^ Fintype.card V * 2 ^ #(Cᶜ) := by
      rw [hn, pow_add, mul_assoc, ← mul_pow, show (2:ℕ)*2 = 4 by decide]
    _ < _ := Nat.mul_lt_mul_of_pos_right he (Nat.two_pow_pos _)
    _ = #(cliques G) * 2^#(Cᶜ) * 2^D := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (largest_clique_bound hc mx)

def expensive (G : SimpleGraph V) (C : Finset V) (q : ℕ) : Finset V :=
  Cᶜ.filter fun v => q < #(missed G C v)

def avoids (H S : Finset V) : Prop := Disjoint S H

lemma expensive_preserves {G : SimpleGraph V} {C : Finset V} (hc : G.IsClique (C : Set V))
    (q : ℕ) (hq : q ≤ Fintype.card V) :
    let keep := avoids (expensive G C q)
    let a := ∑ S ∈ outside G C with keep S, 2 ^ #(common G C S)
    let d := 2^(Fintype.card V - q)
    2 * (#(cliques G) - a) ≤ d ∧
      ∃ c ≤ 1, #(cliques G) / d = a / d + c := by
  refine one_carry hc q hq (avoids (expensive G C q)) ?_
  intro S _ hn
  unfold avoids at hn
  obtain ⟨v, hv, he⟩ := not_disjoint_iff.mp hn
  exact (Nat.add_le_add_left (mem_filter.mp he).2 _).trans (common_lost hv)

theorem few_expensive {G : SimpleGraph V} {C : Finset V} {D : ℕ}
    (hc : G.IsClique (C : Set V)) (big : 2 ^ (Fintype.card V - D) < #(cliques G)) :
    #(expensive G C (D+1)) ≤ D := by
  let H := expensive G C (D+1)
  let A := (outside G C).filter (avoids H)
  let n := Fintype.card V
  change #H ≤ D
  by_contra! ht
  have hd : D+1 ≤ n := ht.trans_le (card_le_univ H)
  have sub : H ⊆ Cᶜ := filter_subset _ _
  have ha : A ⊆ (Cᶜ \ H).powerset := by
    intro S hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    exact mem_powerset.mpr fun _ hi => mem_sdiff.mpr ⟨outside_subset hs hi,disjoint_left.mp hd hi⟩
  have bound : (∑ S ∈ A, 2 ^ #(common G C S)) ≤ 2 ^ (n-(D+1)) := by
    calc
      _ ≤ #A • (2:ℕ)^#C :=
        sum_le_card_nsmul _ _ _ fun _ _ => Nat.pow_le_pow_right (by decide)
          (card_le_card (fun _ h => (mem_common.mp h).1))
      _ ≤ #((Cᶜ \ H).powerset) * (2:ℕ)^#C := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card ha)
      _ ≤ _ := by
        rw [card_powerset,card_sdiff_of_subset sub,← pow_add,card_compl]
        have h := card_le_card sub
        rw [card_compl] at h
        exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have loss : 2 * (#(cliques G) - ∑ S ∈ A, 2 ^ #(common G C S)) ≤ 2 ^ (n-(D+1)) :=
    (expensive_preserves hc (D+1) hd).1
  change 2 ^ (n-D) < _ at big
  rw [show n-D = n-(D+1)+1 by omega, pow_succ] at big
  omega

end CliqueCounts
