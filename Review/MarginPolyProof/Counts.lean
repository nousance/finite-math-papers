module

public import Review.MarginPolyProof.Scales
public import Review.MarginGainProof.Answer

@[expose] public section

/-! # From moments to the polynomial bound outside the links

The remaining analytic hypothesis concerns only a family of character sums on
weight-d words. The count outside row links uses no enumeration hypothesis. -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginLowRank MarginGain
open scoped Classical

/-- At the starting exponent S, exceptional normalized vectors may occupy n²g^(n-3)
places. Here g = 2^S. At later exponents mark at most an exp(-4n) fraction of
all points. The absolute n-th moment must satisfy the bound along every
unmarked path. This is a hypothesis, including the required starting estimate. -/
def DyadicMoments (η : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      let S := MarginSingle.top δ p n
      ∃ (E : Exception n) (M : Marks n),
        #{u | E S u} ≤ n ^ 2 * (2 ^ S) ^ (n - 3) ∧
        (∀ s, S ≤ s → s < last n d →
          (#(M s) : ℝ) ≤ Real.exp (-(4 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n) ∧
        Continuation C n d S (last n d) E M

/-- At the starting modulus the exceptional relation estimate costs at most 1/b.
It is important that the cardinality bound is needed only at that modulus. -/
theorem initial_count {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      let S := MarginSingle.top δ p n
      ∀ E : Exception n, #{u | E S u} ≤ n ^ 2 * (2 ^ S) ^ (n - 3) →
        (n.choose d : ℝ) * #{X : Table n n | Reg d d X ∧ OneRel (fun s u => s = S → E s u) X} ≤
          total n d := by
  let ε := (1 - 2 * δ) * η
  have e0 : 0 < ε := mul_pos (by linarith) hη
  obtain ⟨N, H⟩ := square_top hη hη1 hδ hδ1 e0 2
  refine ⟨N, fun n d hn p p1 p2 hd => ?_⟩
  intro S E hE
  have est := H n 2 hn le_rfl p p1 p2 d hd (fun s u => s = S → E s u) (by
    intro s _
    rw [Nat.sub_sub]
    exact (MarginGain.Answer.count_mono _ _ (fun _ hu => hu rfl)).trans hE)
  have low := entropy_lower hη p1 p2
  have e1 : ε ≤ (1 - 2 * δ) * Real.binEntropy p :=
    mul_le_mul_of_nonneg_left low (by linarith)
  have exp_bd : Real.exp (-((1 - δ) * ((2 : ℕ) : ℝ) * n * Real.binEntropy p) + ε * n) ≤
      Real.exp (-(n * Real.binEntropy p)) := by
    apply Real.exp_le_exp.2
    push_cast
    linarith [mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg n)]
  have b := MarginLower.choose_le_exp (by linarith : 0 < p) (by linarith : p < 1) hd
  calc _ ≤ Real.exp (n * Real.binEntropy p) * (total n d * Real.exp (-(n * Real.binEntropy p))) :=
          mul_le_mul b (est.trans (mul_le_mul_of_nonneg_left exp_bd (total_nonneg n d)))
            (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- A finite consequence of the unmarked moment bound and the initial and mark counts. -/
theorem long_count {n d S : ℕ} {C : ℝ} {E : Exception n} {M : Marks n}
    (hn : 0 < n) (hC : 0 ≤ C) (hS : 1 ≤ S) (hSK : S ≤ last n d)
    (h : Continuation C n d S (last n d) E M)
    (initial : (n.choose d : ℝ) * #{X : Table n n | Reg d d X ∧
      OneRel (fun s u => s = S → E s u) X} ≤ total n d)
    (hm : Budget d S (last n d) M) :
    (n.choose d : ℝ) * #{X : Table n n | Reg d d X ∧ LongRel 1 (scaleW 1 n) X} ≤
      total n d * ((1 + 5 * C) * (n : ℝ) ^ 16) := by
  let A := univ.filter fun X : Table n n => Reg d d X ∧ OneRel (fun s u => s = S → E s u) X
  let B := charges C d S (last n d) M
  let F := survivors C n d (last n d)
  have sub : ({X : Table n n | Reg d d X ∧ LongRel 1 (scaleW 1 n) X} : Finset _) ⊆ A ∪ (B ∪ F) := by
    intro X hX
    obtain ⟨-, reg, long⟩ := mem_filter.1 hX
    rcases cover h hSK reg long with bad | mark | last
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, reg, bad⟩)
    · exact mem_union_right _ (mem_union_left _ mark)
    · exact mem_union_right _ (mem_union_right _ last)
  have card : (#{X : Table n n | Reg d d X ∧ LongRel 1 (scaleW 1 n) X} : ℝ) ≤ #A + (#B + (#F : ℝ)) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have hB : (n.choose d : ℝ) * #B ≤ n * (C * total n d) := charges_count hC hm (last_le n d)
  have hF : (n.choose d : ℝ) * #F ≤ 4 * C * (n : ℝ) ^ 16 * total n d := by
    calc _ ≤ 2 * 2 ^ last n d * (n : ℝ) ^ 16 * #F :=
            mul_le_mul_of_nonneg_right (last_lower hn d) (Nat.cast_nonneg _)
      _ = 2 * (n : ℝ) ^ 16 * (2 ^ last n d * #F) := by ring
      _ ≤ 2 * (n : ℝ) ^ 16 * (2 * C * total n d) :=
            mul_le_mul_of_nonneg_left (final_count hn (hS.trans hSK) _ hC) (by positivity)
      _ = _ := by ring
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n16 : (n : ℝ) ≤ (n : ℝ) ^ 16 := le_self_pow₀ n1 (by decide)
  have T0 := total_nonneg n d
  calc _ ≤ (n.choose d : ℝ) * (#A + (#B + (#F : ℝ))) :=
          mul_le_mul_of_nonneg_left card (Nat.cast_nonneg _)
    _ ≤ total n d + (n * (C * total n d) + 4 * C * (n : ℝ) ^ 16 * total n d) := by
      rw [mul_add, mul_add]
      exact add_le_add initial (add_le_add hB hF)
    _ ≤ (n : ℝ) ^ 16 * total n d +
        ((n : ℝ) ^ 16 * (C * total n d) + 4 * C * (n : ℝ) ^ 16 * total n d) :=
      add_le_add (le_mul_of_one_le_left T0 (n1.trans n16))
        (add_le_add (mul_le_mul_of_nonneg_right n16 (by positivity)) le_rfl)
    _ = _ := by ring

/-- The polynomial upper bound outside forests of one row link. -/
theorem outside_links {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (mom : DyadicMoments η) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      MarginLowRank.Answer.pr n n d d (fun X => 1 ≤ MarginLowRank.Answer.deficiency X ∧
        ¬ MarginGain.Answer.LinkForest p 1 X) ≤ C * (n : ℝ) ^ 16 / n.choose d := by
  obtain ⟨δ, hδ, hδ1, C, hC, N₁, H⟩ := mom
  obtain ⟨N₂, prec⟩ := precisions hη hδ hδ1
  obtain ⟨N₃, init⟩ := initial_count hη hη1 hδ hδ1
  obtain ⟨c, hc, N₄, gain⟩ := rows_gain hη hη1 one_pos (le_refl 1)
  refine ⟨2 + 5 * C, by positivity, max N₁ (max N₂ (max N₃ (max N₄ 1))), ?_⟩
  intro n d hn p p1 p2 hd
  have n0 : 0 < n := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have dn := degree_le (by linarith : p ≤ 1) hd
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  obtain ⟨hS, hSK⟩ := prec n d (by omega) p p1 p2 hd
  obtain ⟨E, M, hE, hM, path⟩ := H n d (by omega) p p1 p2 hd
  have long := long_count n0 hC.le hS hSK.le path (init n d (by omega) p p1 p2 hd E hE)
    (budget_of_fraction (last_le n d) hM)
  let A := fun X : Table n n => 1 ≤ n - (tab ℝ X).rank ∧ ¬ Forest p 1 X ∧
    ¬ (n = n ∧ LongRel 1 (scaleW 1 n) X)
  have T0 := total_nonneg n d
  have short : (n.choose d : ℝ) * #{X : Table n n | Reg d d X ∧ A X} ≤ total n d := by
    have g := gain n n (by omega) le_rfl (by rw [one_mul]) p p1 p2 d d hd hd
    have b := MarginLower.choose_le_exp (by linarith : 0 < p) (by linarith : p < 1) hd
    have e : Real.exp (-(((1 : ℕ) : ℝ) * n * Real.binEntropy p) - c * n) ≤
        Real.exp (-(n * Real.binEntropy p)) := by
      apply Real.exp_le_exp.2
      rw [Nat.cast_one, one_mul]
      exact sub_le_self _ (by positivity)
    calc _ ≤ Real.exp (n * Real.binEntropy p) * (total n d * Real.exp (-(n * Real.binEntropy p))) :=
            mul_le_mul b (g.trans (mul_le_mul_of_nonneg_left e T0))
              (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  let bad := fun X : Table n n => 1 ≤ MarginLowRank.Answer.deficiency X ∧ ¬ MarginGain.Answer.LinkForest p 1 X
  have sub : ({X : Table n n | Reg d d X ∧ bad X} : Finset _) ⊆ (univ.filter fun X => Reg d d X ∧ A X) ∪
      (univ.filter fun X => Reg d d X ∧ LongRel 1 (scaleW 1 n) X) := by
    intro X hX
    obtain ⟨-, reg, defic, no⟩ := mem_filter.1 hX
    by_cases l : LongRel 1 (scaleW 1 n) X
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, reg, l⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, reg, defic, no, fun h => l h.2⟩)
  apply MarginGain.Answer.pr_bound (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ b0, mul_comm _ (n.choose d : ℝ)]
  have card := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at card
  refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ (fun X h => h))).trans card) b0.le).trans ?_
  rw [mul_add]
  refine (add_le_add short long).trans ?_
  change total n d + _ ≤ total n d * _
  have lt : total n d ≤ total n d * (n : ℝ) ^ 16 := le_mul_of_one_le_right T0 (one_le_pow₀ n1)
  linarith

end MarginPoly
