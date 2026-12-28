module

public import Review.CliqueCountProof.CliqueGlue

@[expose] public section
/-!
# A calculus for the number of additional cliques

An attachment counts only cliques using at least one outside vertex.
The outside vertex count is exact.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

def Attaches (m k c : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (P : Part (Fin m) X),
    Fintype.card X = k ∧ #(cliques (partGraph P)) = 2^m + c

namespace Attaches
variable {m k c j l d : ℕ}

theorem of_part {A X : Type} [Fintype A] [Fintype X] (P : Part A X)
    (hm : Fintype.card A ≤ m) (hk : Fintype.card X = k)
    (hc : #(cliques (partGraph P)) = 2^Fintype.card A + c) :
    Attaches m k c := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin m) (by simpa using hm)
  refine ⟨X, inferInstance, enlarge P f, hk, ?_⟩
  have h := enlarge_count P f
  rw [hc,Fintype.card_fin] at h
  omega

theorem mem (h : Attaches m k c) : 2^m+c ∈ spectrum (m+k) := by
  obtain ⟨X,inst,P,hk,hc⟩ := h
  exact graph_mem _ (by simp [hk]) hc

theorem grow (h : Attaches j k c) (hle : j ≤ m) : Attaches m k c := by
  obtain ⟨X,inst,P,hk,hc⟩ := h
  exact of_part P (by simpa using hle) hk (by simpa using hc)

theorem add (hl : Attaches m k c) (hr : Attaches m l d) : Attaches m (k+l) (c+d) := by
  obtain ⟨X,ix,P,hk,hc⟩ := hl
  obtain ⟨Y,iy,Q,hl,hd⟩ := hr
  refine ⟨X ⊕ Y,inferInstance,combine P Q,by simp [hk,hl],?_⟩
  have he := combine_count P Q
  rw [hc,hd,Fintype.card_fin] at he
  omega

theorem bound (h : Attaches m k c) : c ≤ 2^(m+k) := by
  obtain ⟨X,inst,P,hk,hc⟩ := h
  have t := trivial_bound (partGraph P)
  rw [hc,Fintype.card_sum,Fintype.card_fin,hk] at t
  exact (Nat.le_add_left _ _).trans t

theorem zero (m : ℕ) : Attaches m 0 0 := by
  let P : Part (Fin m) Empty := ⟨⊥,fun _ _ => False⟩
  refine ⟨Empty,inferInstance,P,by simp,?_⟩
  have t := trivial_bound (partGraph P)
  have b := core_le P
  simp at t b
  exact le_antisymm (by simpa using t) (by simpa using b)

theorem single (hj : j ≤ m) : Attaches m 1 (2^j) := by
  suffices h : Attaches j 1 (2^j) from h.grow hj
  let P : Part (Fin j) Unit := ⟨⊥,fun _ _ => True⟩
  refine ⟨Unit,inferInstance,P,by simp,?_⟩
  have all : (partGraph P).IsClique (Set.univ : Set (Fin j ⊕ Unit)) := by
    rintro (i|x) _ (k|y) _ h
    · exact fun he => h (congrArg _ he)
    · trivial
    · trivial
    · exact (h (congrArg Sum.inr (Subsingleton.elim x y))).elim
  have h := complete_count (G := partGraph P) (A := univ) (by simpa using all)
  have id : contained (partGraph P) univ = cliques (partGraph P) := by
    ext; simp
  rw [id, card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,pow_succ,mul_two] at h
  exact h

end Attaches
end CliqueCounts
