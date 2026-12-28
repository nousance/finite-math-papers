module

public import Review.CliqueCountProof.CliqueSwitch
public import Review.CliqueCountProof.CliqueAttach

@[expose] public section
/-!
# Consecutive intervals of programmable places

The offset includes everything outside the current part. It lets us
compose consecutive blocks even when the second has nonzero low digits.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

/-- On a core of size m, use exactly k exterior vertices. Their contribution
is at most E. Once a fixed initial residue modulo 2^a agrees with the target,
we can achieve the target modulo 2^b. -/
def Encodes (m a b k E : ℕ) : Prop :=
  ∃ initial : ℕ, ∀ offset y : ℕ, offset + initial ≡ y [MOD 2^a] →
    ∃ c ≤ E, Attaches m k c ∧ offset + c ≡ y [MOD 2^b]

namespace Encodes

variable {m a b k E d l F : ℕ}

theorem add (h : Encodes m a b k E) (g : Encodes m b d l F) :
    Encodes m a d (k+l) (E+F) := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,g⟩ := g
  refine ⟨i+j,fun offset y hy => ?_⟩
  rw [add_comm i j,← add_assoc] at hy
  obtain ⟨c,hc,pc,eq⟩ := h (offset+j) y hy
  rw [add_right_comm] at eq
  obtain ⟨c',hc',pc',eq'⟩ := g (offset+c) y eq
  exact ⟨c+c',Nat.add_le_add hc hc',pc.add pc',by rwa [← add_assoc]⟩

theorem weaken (h : Encodes m a b k E) (hle : E ≤ F) : Encodes m a b k F := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,fun x y he => ?_⟩
  obtain ⟨c,hc,pc,eq⟩ := h x y he
  exact ⟨c,hc.trans hle,pc,eq⟩

theorem zero (m a : ℕ) : Encodes m a a 0 0 :=
  ⟨0,fun _ _ he => ⟨0,le_rfl,Attaches.zero m,he⟩⟩

theorem single (h : a < m) : Encodes m a (a+1) 1 (2^(m+1)) := by
  refine ⟨2^a,fun x y he => ?_⟩
  rcases next_bit (Nat.two_pow_pos _) he with eq|eq
  · have p := Attaches.single h.le
    exact ⟨_,p.bound,p,by rwa [pow_succ]⟩
  · have p := Attaches.single (show a+1 ≤ m from h)
    refine ⟨_,p.bound,p,?_⟩
    rw [add_assoc,← mul_two,← pow_succ] at eq
    exact eq

theorem low_places (h : a ≤ m) : Encodes m 0 a a (a*2^(m+1)) := by
  induction a with
  | zero => simpa using zero m 0
  | succ a ih =>
    simpa [Nat.succ_mul] using (ih (by omega)).add (single (show a < m from h))

theorem start (h : Encodes m 0 b k E) (offset y : ℕ) :
    ∃ c ≤ E, Attaches m k c ∧ offset + c ≡ y [MOD 2^b] := by
  obtain ⟨i,h⟩ := h
  exact h offset y (by simp [Nat.ModEq,Nat.mod_one])

/-- Each new bit is witnessed by an actual edge switch in the local graph.
Enlargement embeds its local core into the common one. -/
theorem of_switches {A X : Type} [Fintype A] [Fintype X]
    (P : Finset ℕ → Part A X) (ha : Fintype.card A ≤ m) (hx : Fintype.card X = k)
    (step : ∀ j < b, ∀ w ⊆ range j, ∃ C S u x,
      Switch (partGraph (P w)) (partGraph (P (insert j w))) C S u x (a+j)) :
    Encodes m a (a+b) k (2^(m+k)) := by
  let F := fun w => #(cliques (partGraph (P w))) - 2^Fintype.card A
  have card (w) : #(cliques (partGraph (P w))) = 2^Fintype.card A + F w :=
    (Nat.add_sub_of_le (core_le _)).symm
  refine ⟨F ∅,fun offset y he => ?_⟩
  have bit (j) (hj : j < b) (w : Finset ℕ) (hw : w ⊆ range j) :
      offset + F (insert j w) ≡ offset + F w + 2^(a+j) [MOD 2^(a+j+1)] := by
    obtain ⟨_,_,_,_,h⟩ := step j hj w hw
    have ht := h.toggle
    rw [card,card,add_assoc (2^Fintype.card A) (F w)] at ht
    rw [add_assoc offset (F w)]
    exact (Nat.ModEq.add_left_cancel' _ ht).add_left _
  obtain ⟨w,_,hit⟩ := lift_word (fun w => offset + F w) bit y he
  have h := Attaches.of_part (P w) ha hx (card w)
  exact ⟨F w,h.bound,h,hit⟩

end Encodes
end CliqueCounts
