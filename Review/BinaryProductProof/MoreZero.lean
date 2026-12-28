module

public import Review.BinaryProductProof.OriginCount

@[expose] public section

/-! # Level zero without a size test

The classification of the equality cases for sign matrices and for spanning sets. -/

noncomputable section
namespace SignProjection.Model

open Hierarchy
open scoped Classical

variable {s k : ℕ}

theorem zero_sign {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (hsign : ∀ i j, IsSign (A i j))
    (row : Reduced A.row) (col : Reduced A.col) (hs : 1 ≤ s) (rank : A.rank ≤ s)
    (eq : Fintype.card I*Fintype.card J = target s 0) :
    Either (signedTable A) s 0 := by
  have pos : 0 < Fintype.card I * Fintype.card J := by
    rw [eq]; unfold target H; positivity
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right pos)
  have : Nonempty J := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨S,ea,eb,r,u,v,e⟩ := realize_table A hsign row col
  rw [← ea,← eb] at eq
  refine transport_either u v e ?_
  rcases le_total S.b S.a with order | order
  · exact Or.inl (equality_zero S hs (r.trans rank) order eq)
  · refine Or.inr (direct_swap S (equality_zero S.swap hs ?_ ?_ ?_))
    · rw [S.swap_rank]; exact r.trans rank
    · simpa using order
    · rwa [S.swap_a,S.swap_b,mul_comm]

/-- All levels. The size tests are needed at positive levels only. -/
theorem all_sign {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (hsign : ∀ i j, IsSign (A i j))
    (row : Reduced A.row) (col : Reduced A.col) (hs : 1 ≤ s) (rank : A.rank ≤ s+k)
    (test : k = 0 ∨ ((s+1)*2^k < 2*Fintype.card I ∧ (s+1)*2^k < 2*Fintype.card J)) :
    Fintype.card I*Fintype.card J = target s k ↔ Classified (signedTable A) s k := by
  refine ⟨fun eq => ?_, product_of_classified hs⟩
  rcases test with rfl | ⟨a,b⟩
  · exact Or.inl (zero_sign A hsign row col hs rank eq)
  · exact equality_sign A hsign row col hs rank a b eq

theorem all_bound {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (hsign : ∀ i j, IsSign (A i j))
    (row : Reduced A.row) (col : Reduced A.col) (hs : 1 ≤ s) (rank : A.rank ≤ s+k)
    (test : k = 0 ∨ ((s+1)*2^k < 2*Fintype.card I ∧ (s+1)*2^k < 2*Fintype.card J)) :
    Fintype.card I*Fintype.card J ≤ target s k := by
  rcases test with rfl | ⟨a,b⟩
  · have := sign_product A hsign row col s rank
    rw [pow_step hs] at this
    simp only [target,H,pow_zero,add_zero,mul_one]
    nlinarith only [this]
  · have e : s+k-k = s := Nat.add_sub_cancel s k
    have := sign_hierarchy A hsign row col (s+k) k (by omega) rank (by rwa [e]) (by rwa [e])
    rwa [e] at this

theorem zero_sizes {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (hsign : ∀ i j, IsSign (A i j))
    (row : Reduced A.row) (col : Reduced A.col) (hs : 1 ≤ s) (rank : A.rank ≤ s) :
    Fintype.card I*Fintype.card J = s*2^(s-1) ↔
      (Fintype.card I = 2^(s-1) ∧ Fintype.card J = s) ∨
      (Fintype.card I = s ∧ Fintype.card J = 2^(s-1)) := by
  constructor
  · intro eq
    have key : ∀ {X Y : Type} [Fintype X] [Fintype Y] {M : (Bool × X) → (Bool × Y) → ℝ},
        Matches M s 0 → Fintype.card X = 2^(s-1) ∧ Fintype.card Y = s := by
      rintro X Y _ _ M ⟨u,v,-⟩
      have a := Fintype.card_congr u
      have b := Fintype.card_congr v
      rw [card_points,Fintype.card_prod,Fintype.card_bool,pow_step hs] at a
      rw [card_tests,Fintype.card_prod,Fintype.card_bool] at b
      omega
    rcases zero_sign A hsign row col hs rank (by simpa [target,H] using eq) with m | m
    · exact Or.inl (key m)
    · exact Or.inr (key m).symm
  · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> rw [a,b]
    ring

end SignProjection.Model

namespace SignProjection.Origin

open Set Polytope Hierarchy
open scoped Classical
open Model (bit entry signedTable binaryTable Matches Either Classified)

variable {d m k s : ℕ} {A B : Set (Space d)}

/-- Equality for sets, with the tests only at positive levels. -/
theorem set_equality (hp : Pair A B) (test : Eligible d k A.ncard B.ncard) :
    A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1) ↔
    0 ∈ A ∧ 0 ∈ B ∧ Classified (signedTable (binaryTable A B)) (d-k+1) k := by
  have e : target (d-k+1) k = (2^(d-k)+k)*2^k*(d-k+1) := by
    unfold target H; rw [Nat.add_sub_cancel]; ring
  have fa := finite_binary hp.2.1 hp.2.2
  have fb := finite_binary hp.swap.2.1 hp.swap.2.2
  let _ := fa.fintype
  let _ := fb.fintype
  constructor
  · intro eq
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · obtain rfl : k = 0 := by have := test.1; omega
      have eq : A.ncard * B.ncard = 1 := eq
      have ne : ∀ C : Set (Space 0), C.ncard ≠ 0 → C = univ := fun C hC =>
        Subsingleton.eq_univ_of_nonempty (nonempty_of_ncard_ne_zero hC)
      have ea := ne A (left_ne_zero_of_mul (by rw [eq]; exact one_ne_zero))
      have eb := ne B (right_ne_zero_of_mul (by rw [eq]; exact one_ne_zero))
      subst ea eb
      refine ⟨mem_univ _, mem_univ _, Or.inl (Model.zero_sign _ ?_ ?_ ?_ le_rfl ?_ ?_)⟩
      · intro i j; left; simp [binaryTable]
      · exact ⟨fun i j _ => Subsingleton.elim _ _, fun i j h => by
          have := h ⟨0, mem_univ _⟩
          norm_num [binaryTable, Matrix.row] at this⟩
      · exact ⟨fun i j _ => Subsingleton.elim _ _, fun i j h => by
          have := h ⟨0, mem_univ _⟩
          norm_num [binaryTable, Matrix.col] at this⟩
      · refine (Matrix.rank_le_card_width _).trans ?_
        simp
      · simp [target, H]
    · have t := Extremal.tests ⟨hp, test, eq⟩ pos
      exact (Model.binary_equality A B hp.1 hp.2.1 hp.2.2 k test.1 t.1 t.2).1 eq
  · rintro ⟨-, -, m⟩
    have := Model.product_of_classified (by omega : 1 ≤ d-k+1) m
    rwa [fintypeCard_eq_ncard, fintypeCard_eq_ncard, e] at this

/-- Any pivot of the model gives two spanning sets with the origins at the pivot. -/
theorem pivot (hs : 1 ≤ s) (dim : d + 1 = s + k) (p : Model.Point s k) (t : Model.Test s k)
    (one : entry p t = 1) :
    ∃ (f : Model.Point s k → Space d) (g : Model.Test s k → Space d) (A B : Set (Space d)),
      A = f '' {x | entry x t = 1} ∧ B = g '' {y | entry p y = 1} ∧
      Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ ∧
      (∀ x y, entry x t = 1 → entry p y = 1 → entry x y = 1 - 2*(f x ⬝ᵥ g y)) ∧
      f p = 0 ∧ g t = 0 ∧ A.ncard = 2^(s-1)+k ∧ B.ncard = s*2^k := by
  suffices ∃ A B : Set (Space d), Represents A B p t ∧ Submodule.span ℝ A = ⊤ ∧
      Submodule.span ℝ B = ⊤ ∧ A.ncard = 2^(s-1)+k ∧ B.ncard = s*2^k by
    obtain ⟨A, B, ⟨f, g, ea, eb, val⟩, sa, sb, na, nb⟩ := this
    refine ⟨f, g, A, B, ea.symm, eb.symm, sa, sb, fun x y a b => by rw [val x y a b]; ring,
      ?_, ?_, na, nb⟩
    · refine zero_of_span sb ?_
      rw [← eb]
      rintro _ ⟨y, hy, rfl⟩
      have hy : entry p y = 1 := hy
      rw [dotProduct_comm, val p y one hy, hy]; norm_num
    · refine zero_of_span sa ?_
      rw [← ea]
      rintro _ ⟨x, hx, rfl⟩
      have hx : entry x t = 1 := hx
      rw [val x t hx one, hx]; norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel]
  rcases p with w | c
  · obtain rfl : d = m + k := by omega
    have q := word_pair m k
    have n := word_sizes m k
    exact ⟨_, _, represents_word w t one, q.1, q.2.1, n.1, n.2⟩
  · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := c.1.isLt; omega⟩
    obtain rfl : d = m + 1 + k := by omega
    have q := unit_pair m k
    have n := unit_sizes m k
    exact ⟨_, _, represents_unit c t one, q.1, q.2.1, n.1, n.2⟩

end SignProjection.Origin
