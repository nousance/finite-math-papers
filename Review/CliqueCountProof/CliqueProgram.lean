module

public import Review.CliqueCountProof.CliqueBlock

@[expose] public section
/-!
# A consecutive block of bits, with the graph and vertex cost exhibited
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

namespace Addresses

variable {W : Type} [Fintype W] [DecidableEq W] {q g a t : ℕ}

private lemma add_link (B : Addresses W q g) (a : ℕ) (w : Finset ℕ) (i : Fin t) (v : Fin q)
    (x : B.Local a t) (y : Shell t W) :
    (B.block a t (insert (position i v) w)).link x y ↔
      (B.block a t w).link x y ∨ (x = .inr (.inr v) ∧ y = .inl i) := by
  rcases x with (x|x|x) <;> cases y <;> simp [block,position_eq, and_comm,or_comm]

theorem edge (B : Addresses W q g) (ha : g ≤ a) (i : Fin t) (v : Fin q)
    (w : Finset ℕ) (hw : position i v ∉ w) :
    Switch (partGraph (B.block a t w)) (partGraph (B.block a t (insert (position i v) w)))
      (core _ _) (choice _ i (B.select v)) (.inr (.inl i)) (.inl (.inr (.inr v)))
      (a + position i v) := by
  refine ⟨core_complete _,B.choice_clique w i _ _,(selector_choice ..).mpr rfl,
    inl_core _,hw,?_,?_,?_,B.places ha i v w hw,?_⟩
  · rintro (x|x) (y|y) <;> simp [partGraph,add_link,and_comm]
    rfl
  · rintro (d|k|x) hn hu hx
    · exact (hn (inl_core d)).elim
    · exact False.elim hu
    · exact (slot_choice ..).mpr hx
  · rintro (d|k|x) hy hn
    · exact (not_core_choice d i _ hy).elim
    · obtain rfl := (selector_choice ..).mp hy
      exact (hn rfl).elim
    · exact (slot_choice ..).mp hy
  · rintro (d|k|x) hy hn
    · exact (not_core_choice d i _ hy).elim
    · obtain rfl := (selector_choice ..).mp hy
      exact (hn rfl).elim
    refine ⟨.inl (.inr (.inl ⟨x,⟨0,B.positive x⟩⟩)),inl_core _,fun h => h rfl,?_⟩
    rintro (e|j|y) hm he
    · exact (not_core_choice e i _ hm).elim
    · trivial
    · exact fun hyx => he (congrArg (fun z => Sum.inr (Sum.inr z)) hyx.symm)

end Addresses

open Addresses

theorem block_encodes {ℓ g t a m : ℕ} (hℓ : ℓ < 2^g) (hg : g ≤ a)
    (ht : 0 < t) (hcore : a + (t+1)*2^ℓ + g - 1 ≤ m) :
    Encodes m a (a+t*2^ℓ) (ℓ+2*g+t) (2^(m+(ℓ+2*g+t))) := by
  let B := binary ℓ g hℓ
  apply Encodes.of_switches (B.block a t) ((B.core_size hg ht).le.trans hcore)
  · simp [Shell,Slots,add_comm,mul_comm]
  intro j hj w hw
  let i : Fin t := ⟨j / 2^ℓ,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hj⟩
  let v : Fin (2^ℓ) := ⟨j % 2^ℓ,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have he : position i v = j := by
    dsimp only [position,i,v]
    rw [add_comm,mul_comm,Nat.mod_add_div]
  have hn : position i v ∉ w := fun hm =>
    ne_of_lt (mem_range.mp (hw hm)) he
  have step := B.edge hg i v w hn
  rw [he] at step
  exact ⟨_,_,_,_,step⟩

end CliqueCounts
