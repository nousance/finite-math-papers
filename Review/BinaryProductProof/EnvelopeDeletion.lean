module

public import Review.BinaryProductProof.WeightTail

@[expose] public section

/-!
# The exact number of deletions at the size bound

Equality in the dense section bound forces a small support.
Conversely, more than half a cube cannot fit in lower rank.
This determines the minimum number of row types whose removal
lowers the rank, without needing to classify the matrix.
-/

noncomputable section
namespace SignProjection.Labels
open Hierarchy Finset
open scoped Classical

variable {h l : ℕ} {D : Cut}

lemma strict_large (F : D.Frame) (rank : D.agree.rank = h)
    (large : h < D.c) (dep : D.S.rank < D.S.b) (big : 2^h < 2*D.S.a) :
    4*D.S.a*2^D.S.b < 2^(h+1)*2^D.S.b+2^(h+1)*2^(h+1) := by
  have ih : Envelope h D.a₀ D.c := D.agree.envelope _ rank.le
  have e : D.S.b = D.c+D.x := by rw [D.b_eq,D.c_eq]; omega
  have pos : 0 < D.x := D.pairs.a_pos
  have a : D.a₁ < D.a₀ := by
    have g := D.gram dep
    have hb : D.S.b = D.S.b-1+1 := by omega
    have ap := D.S.a_pos
    rw [hb] at g
    rw [Nat.add_sub_cancel] at g
    nlinarith only [g,ap,D.a_eq,Nat.mul_le_mul_left (D.S.b-1) D.a_le]
  unfold Envelope at ih
  rw [D.a_eq,e,pow_add,pow_succ]
  by_cases one : D.x = 1
  · rw [one]
    nlinarith only [ih,Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < 2^D.c)]
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h+1 ≤ D.c from large)
  rw [pow_succ] at p
  by_cases two : D.x = 2
  · rw [two]
    have le : 2^h < 2^D.c := by
      have hp : 0 < 2^h := by positivity
      omega
    nlinarith only [ih,Nat.mul_le_mul_right (2^D.c) (F.ratio two.ge),
      Nat.mul_lt_mul_of_pos_left le (by positivity : 0 < 2^h)]
  have upper : 8*D.a₀ ≤ 3*2^h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^D.c by positivity)
    nlinarith only [ih,Nat.mul_le_mul_left (2^h) p]
  have degree : 3 ≤ D.p := by
    by_contra! no
    have t : 2*D.x ≤ 2^D.p := D.p_eq ▸ D.pairs.a_bound
    have q := Nat.pow_le_pow_right (show 0 < 2 by decide) (show D.p ≤ 2 by omega)
    norm_num at q
    omega
  have lower : 8*D.a₁ ≤ 2^h := by
    rw [← rank,← F.rank_eq,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by decide) degree) F.second_cap
  have := D.a_eq
  omega

lemma support_upper (S : System) (rank : S.rank ≤ h+1) (large : h+1 < S.b)
    (enough : H h+2^(2*h-S.b) ≤ S.a) (pos : 1 ≤ h) (wide : Width (2*l) (space S.B)) :
    l ≤ 2^(2*h-S.b) := by
  obtain ⟨T,ea,eb,tr,sat,safe⟩ := S.fill wide
  obtain ⟨D,rfl⟩ := T.has_cut (by omega)
  have bigger : H h+2^(2*h-D.S.b) ≤ D.S.a := by
    rw [ea]
    exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _).trans enough
  have big : 2^h < 2*D.S.a := by
    have x : 0 < 2^(2*h-D.S.b) := by positivity
    unfold H at bigger
    rw [pow_step pos]
    omega
  obtain ⟨eq,⟨F⟩⟩ := D.possible (tr.trans rank) sat big
  by_cases small : D.c ≤ h
  · have : D.y ≤ 2*h-S.b := by have := D.c_eq; have := D.b_eq; omega
    exact (D.minimum_support safe).trans
      (F.changed_bound.trans (Nat.pow_le_pow_right (by decide) this))
  have strict := strict_large F eq (by omega) (by omega) big
  have power : 2^h*2^h ≤ 2^(2*h-D.S.b)*2^D.S.b := by
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at strict
  have step : 2^h = H h*2 := pow_step pos
  nlinarith only [strict,power,Nat.mul_le_mul_right (2^D.S.b) bigger,
    congrArg (· * 2^D.S.b) step]

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}

lemma enough_remain (hs : ∀ i j, IsSign (M i j)) (hr : Reduced M.row)
    (rank : M.rank = h+1) (large : H h+l ≤ Fintype.card I) (pos : 1 ≤ h) : Survives M l := by
  intro E he
  let N := M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id
  have le : N.rank ≤ M.rank := M.rank_submatrix_le _ _
  refine le.antisymm ?_
  by_contra! low
  have sub : space ((Eᶜ : Finset I).image M.row) ≤ Submodule.span ℝ (Set.range N.row) := by
    apply Submodule.span_mono
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact ⟨⟨i,hi⟩,rfl⟩
  have dimLe : dim ((Eᶜ : Finset I).image M.row) ≤ h :=
    (Submodule.finrank_mono sub).trans (N.finrank_span_range_row.le.trans (by omega))
  have b := (retained_signs M hs hr Eᶜ).trans (Nat.pow_le_pow_right (by decide) dimLe)
  have := card_compl_add_card E
  rw [pow_step pos] at b
  unfold H at large
  omega

theorem exact_deletion (hs : ∀ i j, IsSign (M i j)) (hr : Reduced M.row) (hc : Reduced M.col)
    (rank : M.rank = h+1) (pos : 1 ≤ h) (large : h+1 < Fintype.card J)
    (full : Fintype.card I = H h+2^(2*h-Fintype.card J)) :
    Survives M l ↔ l ≤ 2^(2*h-Fintype.card J) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [full]; positivity)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro keep
    obtain ⟨S,a,b,tr,safe⟩ := realize_with_width M hs hr hc keep.width
    rw [← b]
    exact support_upper S (tr.trans rank.le) (by omega) (by rw [a,b,full]) pos safe
  · intro le
    exact enough_remain hs hr rank (by omega) pos

end SignProjection.Labels
