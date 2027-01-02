module

public import Review.CorankLowProof.Final

@[expose] public section

/-! # The share of each family -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {r m n : ℕ}

theorem share {N M j R d : ℝ} (hR : 0 < R) (h0 : 0 ≤ d) (h1 : d < 1) (hj : 0 ≤ j) (hjR : j ≤ R)
    (hN : |N - j| ≤ d * R) (hM : |M - R| ≤ d * R) : |N / M - j / R| ≤ 2 * d / (1 - d) := by
  have a := abs_le.1 hM
  have M1 : (1 - d) * R ≤ M := by linarith
  have M0 : 0 < M := lt_of_lt_of_le (mul_pos (by linarith) hR) M1
  have e : N / M - j / R = ((N - j) + j / R * (R - M)) / M := by field_simp; ring
  rw [e, abs_div, abs_of_pos M0, div_le_div_iff₀ M0 (by linarith)]
  have q0 : 0 ≤ j / R := by positivity
  have q1 : j / R ≤ 1 := (div_le_one hR).2 hjR
  have b : |(N - j) + j / R * (R - M)| ≤ 2 * (d * R) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg q0, abs_sub_comm R M]
    have := mul_le_mul q1 hM (abs_nonneg _) zero_le_one
    linarith
  calc |(N - j) + j / R * (R - M)| * (1 - d) ≤ 2 * (d * R) * (1 - d) :=
        mul_le_mul_of_nonneg_right b (by linarith)
    _ = 2 * d * ((1 - d) * R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left M1 (by linarith)

variable (T : Hyp r m n)
include T

/-- The parts of the count that belong to one family each. -/
theorem goods : ∃ A A' B B' : Finset (Rows m n),
    (∀ z ∈ A ∪ A' ∪ B ∪ B', z ∈ Main r m n) ∧
    (∀ z ∈ A, types z = 2*(r-1) ∧ 2*(r-1) < types (tr z)) ∧
    (∀ z ∈ A', types (tr z) = 2*(r-1) ∧ 2*(r-1) < types z) ∧
    (∀ z ∈ B, types z = r+1 ∧ 2*(r-1) < types (tr z)) ∧
    (∀ z ∈ B', types (tr z) = r+1 ∧ 2*(r-1) < types z) ∧
    J r m n ≤ cnt A + 2 * (unit r m * Wr' r m n) ∧ J r n m ≤ cnt A' + 2 * (unit r m * Wr' r m n) ∧
    H r m n ≤ cnt B + 2 * (unit r m * Wr' r m n) ∧ H r n m ≤ cnt B' + 2 * (unit r m * Wr' r m n) := by
  have hr := T.hr
  have h1 := goodH_ge (x := m) (y := n) hr T.npos (2*(r-1))
  have h2 := goodH_ge (x := n) (y := m) hr T.mpos (2*(r-1))
  have j1 := goodJ_ge (x := m) (y := n) hr T.npos (2*(r-1))
  have j2 := goodJ_ge (x := n) (y := m) hr T.mpos (2*(r-1))
  obtain ⟨a1, a2⟩ := errJ_le T (c := 2*(r-1)) rfl
  obtain ⟨b1, b2⟩ := errH_le T (c := 2*(r-1)) rfl
  have sA (z) (hz : z ∈ goodJ (r-1) m n (2*(r-1))) := goodJ_spec (by omega) hz
  have sB (z) (hz : z ∈ goodH (r+1) m n (2*(r-1))) := goodH_spec hz
  have sA' (z : Rows m n) (hz : z ∈ turned (goodJ (r-1) n m (2*(r-1)))) :=
    goodJ_spec (by omega) (mem_turned.1 hz)
  have sB' (z : Rows m n) (hz : z ∈ turned (goodH (r+1) n m (2*(r-1)))) :=
    goodH_spec (mem_turned.1 hz)
  have tt (z : Rows m n) : tr (tr z) = z := rfl
  simp only [tt, rank_tr] at sA' sB'
  refine ⟨goodJ (r-1) m n (2*(r-1)), turned (goodJ (r-1) n m (2*(r-1))),
    goodH (r+1) m n (2*(r-1)), turned (goodH (r+1) n m (2*(r-1))), ?_, fun z hz => (sA z hz).2,
    fun z hz => (sA' z hz).2, fun z hz => (sB z hz).2, fun z hz => (sB' z hz).2, by linarith,
    by rw [cnt_turned]; linarith, by linarith, by rw [cnt_turned]; linarith⟩
  intro z hz
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  simp only [mem_union] at hz
  rcases hz with ((h | h) | h) | h
  · have := sA z h
    exact ⟨by omega, by omega, by omega⟩
  · have := sA' z h
    exact ⟨by omega, by omega, by omega⟩
  · have := sB z h
    exact ⟨by omega, by omega, by omega⟩
  · have := sB' z h
    exact ⟨by omega, by omega, by omega⟩

/-- A part of the count that contains one family and avoids the others. -/
theorem one_family {N A X Y Z : Finset (Rows m n)} {j a b c : ℝ} (hN : N ⊆ Main r m n)
    (hA : A ⊆ N) (hX : X ⊆ Main r m n) (hY : Y ⊆ Main r m n) (hZ : Z ⊆ Main r m n)
    (d1 : Disjoint N X) (d2 : Disjoint N Y) (d3 : Disjoint N Z) (d4 : Disjoint X Y)
    (d5 : Disjoint X Z) (d6 : Disjoint Y Z) (sum : j + a + b + c = rest r m n)
    (ha : j ≤ cnt A + 2 * (unit r m * Wr' r m n)) (hx : a ≤ cnt X + 2 * (unit r m * Wr' r m n))
    (hy : b ≤ cnt Y + 2 * (unit r m * Wr' r m n)) (hz : c ≤ cnt Z + 2 * (unit r m * Wr' r m n)) :
    |cnt N - j| ≤ Real.exp (-(m/(32*r) : ℝ)) * rest r m n := by
  have w0 : 0 ≤ unit r m * Wr' r m n :=
    mul_nonneg (Real.exp_pos _).le (Wt_pos T.R16 T.B1000).le
  have u := main_upper T
  have tot := total T (c := 32) le_rfl
  have s1 := cnt_mono hA
  have dd : Disjoint N (X ∪ (Y ∪ Z)) := by
    rw [disjoint_union_right, disjoint_union_right]; exact ⟨d1, d2, d3⟩
  have dd' : Disjoint X (Y ∪ Z) := by rw [disjoint_union_right]; exact ⟨d4, d5⟩
  have s2 := cnt_mono (union_subset hN (union_subset hX (union_subset hY hZ)))
  rw [cnt_disjoint dd, cnt_disjoint dd', cnt_disjoint d6] at s2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rest_pos : 0 < rest r m n := by
  have w := (Wt_pos (m := m) (g := n-m) T.R16 T.B1000).trans_le (Wt_le T)
  exact pos_of_mul_pos_right w (by positivity)

theorem delta_lt : Real.exp (-(m/(32*r) : ℝ)) < 1 := by
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  have := T.R16
  have : (0:ℝ) < m := by exact_mod_cast T.mpos
  positivity

/-- The four shares. -/
theorem four_shares :
    let ε := 2 * Real.exp (-(m/(32*r) : ℝ)) / (1 - Real.exp (-(m/(32*r) : ℝ)))
    |cnt ((Main r m n).filter fun x => types x = 2*(r-1)) / cnt (Main r m n) -
      J r m n / rest r m n| ≤ ε ∧
    |cnt ((Main r m n).filter fun x => types (tr x) = 2*(r-1)) / cnt (Main r m n) -
      J r n m / rest r m n| ≤ ε ∧
    |cnt ((Main r m n).filter fun x => types x = r+1) / cnt (Main r m n) -
      H r m n / rest r m n| ≤ ε ∧
    |cnt ((Main r m n).filter fun x => types (tr x) = r+1) / cnt (Main r m n) -
      H r n m / rest r m n| ≤ ε := by
  intro ε
  have hr := T.hr
  obtain ⟨A, A', B, B', all, sA, sA', sB, sB', eA, eA', eB, eB'⟩ := goods T
  have M := (estimates T).1
  have R0 := rest_pos T
  have d0 := (Real.exp_pos (-(m/(32*r) : ℝ))).le
  have d1 := delta_lt T
  have j1 := J_nonneg (x := m) (y := n) hr
  have j2 := J_nonneg (x := n) (y := m) hr
  have h1 := H_nonneg (x := m) (y := n) hr
  have h2 := H_nonneg (x := n) (y := m) hr
  have mA : A ⊆ Main r m n := fun z hz => all z (by simp [hz])
  have mA' : A' ⊆ Main r m n := fun z hz => all z (by simp [hz])
  have mB : B ⊆ Main r m n := fun z hz => all z (by simp [hz])
  have mB' : B' ⊆ Main r m n := fun z hz => all z (by simp [hz])
  have fin {j : ℝ} {N : Finset (Rows m n)} (h0 : 0 ≤ j) (hj : j ≤ rest r m n)
      (h : |cnt N - j| ≤ Real.exp (-(m/(32*r) : ℝ)) * rest r m n) :
      |cnt N / cnt (Main r m n) - j / rest r m n| ≤ ε := share R0 d0 d1 h0 hj h M
  have aa : Disjoint A A' := disjoint_left.2 fun z h h' => by have := sA z h; have := sA' z h'; omega
  have ab : Disjoint A B := disjoint_left.2 fun z h h' => by have := sA z h; have := sB z h'; omega
  have ab' : Disjoint A B' := disjoint_left.2 fun z h h' => by have := sA z h; have := sB' z h'; omega
  have a'b : Disjoint A' B := disjoint_left.2 fun z h h' => by have := sA' z h; have := sB z h'; omega
  have a'b' : Disjoint A' B' := disjoint_left.2 fun z h h' => by
    have := sA' z h; have := sB' z h'; omega
  have bb : Disjoint B B' := disjoint_left.2 fun z h h' => by have := sB z h; have := sB' z h'; omega
  refine ⟨fin j1 (by unfold rest; linarith) ?_, fin j2 (by unfold rest; linarith) ?_,
    fin h1 (by unfold rest; linarith) ?_, fin h2 (by unfold rest; linarith) ?_⟩
  · refine one_family T (A := A) (X := A') (Y := B) (Z := B') (filter_subset _ _)
      (fun z hz => mem_filter.2 ⟨mA hz, (sA z hz).1⟩) mA' mB mB' ?_ ?_ ?_ a'b a'b' bb
      (by unfold rest; ring) eA eA' eB eB' <;>
    refine disjoint_left.2 fun z h h' => ?_ <;> have := (mem_filter.1 h).2
    · have := sA' z h'; omega
    · have := sB z h'; omega
    · have := sB' z h'; omega
  · refine one_family T (A := A') (X := A) (Y := B) (Z := B') (filter_subset _ _)
      (fun z hz => mem_filter.2 ⟨mA' hz, (sA' z hz).1⟩) mA mB mB' ?_ ?_ ?_ ab ab' bb
      (by unfold rest; ring) eA' eA eB eB' <;>
    refine disjoint_left.2 fun z h h' => ?_ <;> have := (mem_filter.1 h).2
    · have := sA z h'; omega
    · have := sB z h'; omega
    · have := sB' z h'; omega
  · refine one_family T (A := B) (X := A) (Y := A') (Z := B') (filter_subset _ _)
      (fun z hz => mem_filter.2 ⟨mB hz, (sB z hz).1⟩) mA mA' mB' ?_ ?_ ?_ aa ab' a'b'
      (by unfold rest; ring) eB eA eA' eB' <;>
    refine disjoint_left.2 fun z h h' => ?_ <;> have := (mem_filter.1 h).2
    · have := sA z h'; omega
    · have := sA' z h'; omega
    · have := sB' z h'; omega
  · refine one_family T (A := B') (X := A) (Y := A') (Z := B) (filter_subset _ _)
      (fun z hz => mem_filter.2 ⟨mB' hz, (sB' z hz).1⟩) mA mA' mB ?_ ?_ ?_ aa ab a'b
      (by unfold rest; ring) eB' eA eA' eB <;>
    refine disjoint_left.2 fun z h h' => ?_ <;> have := (mem_filter.1 h).2
    · have := sA z h'; omega
    · have := sA' z h'; omega
    · have := sB z h'; omega

end CorankLow
