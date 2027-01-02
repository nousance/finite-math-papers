module

public import Review.CorankLowProof.Sizes
public import Review.CorankLowProof.ErrGraph

@[expose] public section

/-! # The counts at rank `r` -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {r m n x y : ℕ}

theorem cnt_union (X Y : Finset (Rows x y)) : cnt (X ∪ Y) ≤ cnt X + cnt Y := by
  unfold cnt
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le X Y) (by positivity)

theorem cnt_disjoint {X Y : Finset (Rows x y)} (h : Disjoint X Y) : cnt (X ∪ Y) = cnt X + cnt Y := by
  unfold cnt
  rw [← add_div, card_union_of_disjoint h, Nat.cast_add]

theorem cnt_inter (X Y : Finset (Rows x y)) : cnt X + cnt Y = cnt (X ∪ Y) + cnt (X ∩ Y) := by
  unfold cnt
  rw [← add_div, ← add_div]
  congr 1
  exact_mod_cast (card_union_add_card_inter X Y).symm

/-- The transposed arrays. -/
def turned (Y : Finset (Rows y x)) : Finset (Rows x y) := univ.filter fun z => tr z ∈ Y

theorem mem_turned {Y : Finset (Rows y x)} {z : Rows x y} : z ∈ turned Y ↔ tr z ∈ Y := by
  simp [turned]

theorem cnt_turned (Y : Finset (Rows y x)) : cnt (turned Y) = cnt Y := by
  have e := cnt_tr (m := x) (n := y) fun z => z ∈ Y
  unfold turned
  refine Eq.trans ?_ (e.trans ?_)
  · congr!
  · congr 1
    ext z; simp

/-- Rank `r` with more than `r` types on both sides. -/
def Main (r m n : ℕ) : Finset (Rows m n) :=
  univ.filter fun x => (mat x).rank = r ∧ r < types x ∧ r < types (tr x)

/-- Rank `r` with `r` types on one side. -/
def Copied (r m n : ℕ) : Finset (Rows m n) :=
  univ.filter fun x => (mat x).rank = r ∧ ¬ (r < types x ∧ r < types (tr x))

variable (T : Hyp r m n)
include T

theorem main_upper : cnt (Main r m n) ≤ rest r m n + 5 * (unit r m * Wr' r m n) := by
  have hr := T.hr
  have sub : Main r m n ⊆ ((famH (r+1) m n ∪ turned (famH (r+1) n m)) ∪
      (famJ (r-1) m n ∪ turned (famJ (r-1) n m))) ∪
      ((Miss (r-1) m n ∪ turned (Miss (r-1) n m)) ∪
        ((univ.filter fun x : Rows m n => (mat x).rank = r ∧ Light r x) ∪
          ((univ.filter fun x : Rows m n => Graphic r x) ∪
            (univ.filter fun x : Rows m n => Graphic r (tr x))))) := by
    intro x hx
    obtain ⟨rk, tx, ty⟩ := (mem_filter.1 hx).2
    simp only [mem_union, mem_turned, mem_filter, mem_univ, true_and]
    rcases all_cases hr T.mpos T.npos rk tx ty with (h | h) | (h | h) | (h | h) | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨rk, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have h1 := famH_le (x := m) (y := n) hr
  have h2 := famH_le (x := n) (y := m) hr
  have j1 := famJ_le (x := m) (y := n) hr
  have j2 := famJ_le (x := n) (y := m) hr
  obtain ⟨e1, e2⟩ := err_miss T
  have e3 := err_light T
  obtain ⟨e4, e5⟩ := err_graph T
  rw [← cnt_turned] at h2 j2 e2
  have c := cnt_mono sub
  have u1 := cnt_union (famH (r+1) m n) (turned (famH (r+1) n m))
  have u2 := cnt_union (famJ (r-1) m n) (turned (famJ (r-1) n m))
  have u3 := cnt_union (Miss (r-1) m n) (turned (Miss (r-1) n m))
  refine le_trans c (le_trans (cnt_union _ _) ?_)
  refine le_trans (add_le_add (cnt_union _ _) (cnt_union _ _)) ?_
  refine le_trans (add_le_add_right (add_le_add_right (cnt_union _ _) _) _) ?_
  refine le_trans (add_le_add_right (add_le_add_right (add_le_add_right (cnt_union _ _) _) _) _) ?_
  unfold rest
  linarith

theorem main_lower : rest r m n ≤ cnt (Main r m n) + 8 * (unit r m * Wr' r m n) := by
  have hr := T.hr
  have h1 := goodH_ge (x := m) (y := n) hr T.npos (2*(r-1))
  have h2 := goodH_ge (x := n) (y := m) hr T.mpos (2*(r-1))
  have j1 := goodJ_ge (x := m) (y := n) hr T.npos (2*(r-1))
  have j2 := goodJ_ge (x := n) (y := m) hr T.mpos (2*(r-1))
  obtain ⟨a1, a2⟩ := errJ_le T (c := 2*(r-1)) rfl
  obtain ⟨b1, b2⟩ := errH_le T (c := 2*(r-1)) rfl
  set A := goodJ (r-1) m n (2*(r-1)) with hA
  set A' := turned (goodJ (r-1) n m (2*(r-1))) with hA'
  set B := goodH (r+1) m n (2*(r-1)) with hB
  set B' := turned (goodH (r+1) n m (2*(r-1))) with hB'
  have sA (z) (hz : z ∈ A) := goodJ_spec (by omega) hz
  have sB (z) (hz : z ∈ B) := goodH_spec hz
  have sA' (z) (hz : z ∈ A') := goodJ_spec (by omega) (mem_turned.1 hz)
  have sB' (z) (hz : z ∈ B') := goodH_spec (mem_turned.1 hz)
  have tt (z : Rows m n) : tr (tr z) = z := rfl
  have d1 : Disjoint A A' := disjoint_left.2 fun z h h' => by
    have := sA z h; have := sA' z h'
    rw [tt] at this; omega
  have d2 : Disjoint B B' := disjoint_left.2 fun z h h' => by
    have := sB z h; have := sB' z h'
    rw [tt] at this; omega
  have d3 : Disjoint (A ∪ A') (B ∪ B') := disjoint_left.2 fun z h h' => by
    rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h'
    · have := sA z h; have := sB z h'; omega
    · have := sA z h; have := sB' z h'; rw [tt] at this; omega
    · have := sA' z h; have := sB z h'; rw [tt] at *; omega
    · have := sA' z h; have := sB' z h'; omega
  have sub : (A ∪ A') ∪ (B ∪ B') ⊆ Main r m n := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hz with h | h <;> rcases mem_union.1 h with h | h
    · have := sA z h
      exact ⟨by omega, by omega, by omega⟩
    · have := sA' z h
      rw [tt, rank_tr] at this
      exact ⟨by omega, by omega, by omega⟩
    · have := sB z h
      exact ⟨by omega, by omega, by omega⟩
    · have := sB' z h
      rw [tt, rank_tr] at this
      exact ⟨by omega, by omega, by omega⟩
  have c := cnt_mono sub
  rw [cnt_disjoint d3, cnt_disjoint d1, cnt_disjoint d2, hA', hB', cnt_turned, cnt_turned] at c
  unfold rest
  linarith

theorem copied_upper : cnt (Copied r m n) ≤ copies r m n := by
  have hr := T.hr
  have sub : Copied r m n ⊆ famF r m n ∪ turned (famF r n m) := by
    intro x hx
    obtain ⟨rk, no⟩ := (mem_filter.1 hx).2
    rw [mem_union, mem_turned]
    by_cases h : r < types x
    · exact Or.inr (mem_famF (by rw [rank_tr, rk]) (not_lt.1 fun h' => no ⟨h, h'⟩))
    · exact Or.inl (mem_famF rk (not_lt.1 h))
  have f1 := famF_le (r := r) (x := m) (y := n) (by omega)
  have f2 := famF_le (r := r) (x := n) (y := m) (by omega)
  rw [← cnt_turned] at f2
  have := (cnt_mono sub).trans (cnt_union _ _)
  unfold copies
  linarith

theorem copied_lower : copies r m n ≤ cnt (Copied r m n) + 3 * (unit r m * Wr' r m n) := by
  have hr := T.hr
  have f1 := goodF_ge (r := r) (x := m) (y := n) (by omega) T.npos
  have f2 := goodF_ge (r := r) (x := n) (y := m) (by omega) T.mpos
  obtain ⟨e1, e2, e3⟩ := errF_le T
  rw [← cnt_turned] at f2
  have sub : goodF r m n ∪ turned (goodF r n m) ⊆ Copied r m n := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hz with h | h
    · have := goodF_spec h
      exact ⟨this.1, by omega⟩
    · have := goodF_spec (mem_turned.1 h)
      rw [rank_tr] at this
      exact ⟨this.1, by omega⟩
  have sub' : goodF r m n ∩ turned (goodF r n m) ⊆
      univ.filter fun z : Rows m n => types z = r ∧ types (tr z) = r := by
    intro z hz
    obtain ⟨h, h'⟩ := mem_inter.1 hz
    exact mem_filter.2 ⟨mem_univ _, (goodF_spec h).2, (goodF_spec (mem_turned.1 h')).2⟩
  have i := cnt_inter (goodF r m n) (turned (goodF r n m))
  have a := cnt_mono sub
  have b := (cnt_mono sub').trans ((both_few r m n).trans e3)
  unfold copies
  linarith

omit T in
theorem split_rank : cnt (univ.filter fun x : Rows m n => (mat x).rank = r) =
    cnt (Main r m n) + cnt (Copied r m n) := by
  rw [← cnt_disjoint]
  · congr 1
    ext x
    simp only [Main, Copied, mem_filter, mem_univ, true_and, mem_union]
    tauto
  · rw [disjoint_left]
    intro x h h'
    exact (mem_filter.1 h').2.2 (mem_filter.1 h).2.2

omit T in
theorem split_low : cnt (univ.filter fun x : Rows m n => (mat x).rank ≤ r) =
    cnt (univ.filter fun x : Rows m n => (mat x).rank = r) +
      cnt (univ.filter fun x : Rows m n => (mat x).rank < r) := by
  rw [← cnt_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [disjoint_left]
    intro x h h'
    have := (mem_filter.1 h).2
    have := (mem_filter.1 h').2
    omega

/-- The three estimates and the comparison with the copies. -/
theorem estimates :
    |cnt (Main r m n) - rest r m n| ≤ Real.exp (-(m/(32*r) : ℝ)) * rest r m n ∧
    |cnt (univ.filter fun x : Rows m n => (mat x).rank = r) - (copies r m n + rest r m n)| ≤
      Real.exp (-(m/(32*r) : ℝ)) * rest r m n ∧
    |cnt (univ.filter fun x : Rows m n => (mat x).rank ≤ r) - (copies r m n + rest r m n)| ≤
      Real.exp (-(m/(32*r) : ℝ)) * rest r m n := by
  have u := main_upper T
  have l := main_lower T
  have cu := copied_upper T
  have cl := copied_lower T
  have low := err_low T
  have tot := total T (c := 32) le_rfl
  have low0 : 0 ≤ cnt (univ.filter fun x : Rows m n => (mat x).rank < r) := by
    unfold cnt; positivity
  have w0 : 0 ≤ unit r m * Wr' r m n :=
    mul_nonneg (Real.exp_pos _).le (Wt_pos T.R16 T.B1000).le
  rw [split_low, split_rank]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

end CorankLow
