module

public import Review.BallsBothProof.Recursion
public import Review.BallsBothProof.Levels

@[expose] public section

/-! The penalty for the row scores as a weight: its mean and its violations in one environment of rows. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open BallsAbs (Nb)
open scoped Classical

variable {n h : ℕ} {G : Type} [Fintype G]

/-- The indices: sets of h lines. -/
abbrev Idx (n h : ℕ) := {I : Finset (Fin n) // #I = h}

/-- The groups that an index meets. -/
def groupsOf (ρ : Fin n → Option G) (I : Idx n h) : Finset G := {g | ∃ i ∈ I.1, ρ i = some g}

/-- The disjoint collections inside T. -/
def inside (T : Finset (Idx n h)) : Finset (Finset (Idx n h)) := {P | P ⊆ T ∧ ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I.1 J.1}

lemma inside_nonempty (T : Finset (Idx n h)) : (inside T).Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩

/-- The largest total excess of a disjoint collection inside T. -/
def best (e : Idx n h → ℝ) (T : Finset (Idx n h)) : ℝ := (inside T).sup' (inside_nonempty T) fun P => ∑ I ∈ P, e I

lemma le_best {e : Idx n h → ℝ} {T P : Finset (Idx n h)} (h1 : P ⊆ T) (h2 : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I.1 J.1) : ∑ I ∈ P, e I ≤ best e T :=
  le_sup' (fun P => ∑ I ∈ P, e I) (mem_filter.2 ⟨mem_univ _, h1, h2⟩)

lemma best_le {e : Idx n h → ℝ} {T : Finset (Idx n h)} {c : ℝ} (hc : ∀ P, P ⊆ T → (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I.1 J.1) → ∑ I ∈ P, e I ≤ c) : best e T ≤ c :=
  sup'_le _ _ fun P hP => hc P (mem_filter.1 hP).2.1 (mem_filter.1 hP).2.2

/-- The penalty of the introduction to Section 9.2 in terms of `best`. -/
lemma penalty_eq (Λ w R a : ℝ) (S : Finset (Fin n) → ℝ) : penalty h Λ w R a S = min (10 * Λ) (w * best (fun I : Idx n h => excess R a (S I)) univ) := by
  unfold penalty
  congr 2
  refine le_antisymm (sup'_le _ _ fun P hP => ?_) (best_le fun P _ hP => ?_)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hP
    have e : ∑ I ∈ P, excess R a (S I) = ∑ I ∈ P.subtype (fun I => #I = h), excess R a (S I) := by
      rw [sum_subtype_of_mem (p := fun I : Finset (Fin n) => #I = h) (fun I => excess R a (S I)) h1]
    rw [e]
    refine le_best (e := fun I : Idx n h => excess R a (S I)) (subset_univ _) fun I hI J hJ ne => ?_
    exact h2 _ (mem_subtype.1 hI) _ (mem_subtype.1 hJ) fun q => ne (Subtype.ext q)
  · have e : ∑ I ∈ P, excess R a (S I) = ∑ I ∈ P.map (Function.Embedding.subtype _), excess R a (S I) := by rw [sum_map]; rfl
    rw [e]
    refine le_sup' (fun P => ∑ I ∈ P, excess R a (S I)) (mem_filter.2 ⟨mem_univ _, fun I hI => ?_, fun I hI J hJ ne => ?_⟩)
    · obtain ⟨I', -, rfl⟩ := mem_map.1 hI; exact I'.2
    · obtain ⟨I', h1, rfl⟩ := mem_map.1 hI
      obtain ⟨J', h2, rfl⟩ := mem_map.1 hJ
      exact hP _ h1 _ h2 fun q => ne (by rw [q])

lemma excess_nonneg (R a v : ℝ) : 0 ≤ excess R a v := sq_nonneg _

lemma disjoint_lines {ρ : Fin n → Option G} (hρ : ∀ i, ρ i ≠ none) {I J : Idx n h} (dis : Disjoint (groupsOf ρ I) (groupsOf ρ J)) : Disjoint I.1 J.1 := by
  rw [disjoint_left]; intro i hi hj
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hρ i)
  exact disjoint_left.1 dis (mem_filter.2 ⟨mem_univ _, i, hi, hg⟩) (mem_filter.2 ⟨mem_univ _, i, hj, hg⟩)

lemma not_nb {ρ : Fin n → Option G} {I J : Idx n h} (hJ : J ∉ Nb (groupsOf ρ) I) : J ≠ I ∧ Disjoint (groupsOf ρ I) (groupsOf ρ J) := by
  unfold Nb at hJ
  simpa only [mem_filter, mem_univ, true_and, not_or, not_not] using hJ

/-- The weight on the rows. The index I is active if W_I > a, and a violation if W_I ≥ a + R. -/
theorem row_weight {ρ : Fin n → Option G} (hρ : ∀ i, ρ i ≠ none) {w R a : ℝ} (hw : 0 ≤ w) (hR : 0 < R) (V : Table n → Finset (Fin n) → ℝ)
    (hV : ∀ (I : Idx n h) X Y, (∀ i ∈ I.1, X i = Y i) → V X I = V Y I) :
    Weight ρ (groupsOf (h := h) ρ) (fun I X => a < V X I) (fun I X => a + R ≤ V X I)
      (fun T X => Real.exp (-(w * best (fun I : Idx n h => excess R a (V X I)) T))) (Real.exp (-w)) := by
  refine ⟨fun T X => Real.exp_pos _, fun X => ?_, fun T T' X sub => ?_, fun I T X hI => ?_, fun I T X Y dis off => ?_, fun I T X hI hB => ?_, fun I X hB => by linarith⟩
  · have : best (fun I : Idx n h => excess R a (V X I)) ∅ = 0 := by
      refine le_antisymm (best_le fun P hP _ => ?_) ?_
      · rw [subset_empty.1 hP]; simp
      · have := le_best (e := fun I : Idx n h => excess R a (V X I)) (T := ∅) (P := ∅) (Subset.refl _) (by simp)
        simpa using this
    rw [this]; simp
  · rw [Real.exp_le_exp]
    have : best (fun I : Idx n h => excess R a (V X I)) T ≤ best (fun I : Idx n h => excess R a (V X I)) T' := best_le fun P h1 h2 => le_best (h1.trans sub) h2
    have := mul_le_mul_of_nonneg_left this hw; linarith
  · have z : excess R a (V X I) = 0 := by
      have : (V X I - a) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hI]) hR.le
      unfold excess clip; rw [max_eq_left this]; simp
    have : best (fun I : Idx n h => excess R a (V X I)) (insert I T) = best (fun I : Idx n h => excess R a (V X I)) T := by
      refine le_antisymm (best_le fun P h1 h2 => ?_) (best_le fun P h1 h2 => le_best (h1.trans (subset_insert _ _)) h2)
      have e : ∑ J ∈ P, excess R a (V X J) = ∑ J ∈ P.erase I, excess R a (V X J) := by
        by_cases hm : I ∈ P
        · rw [← add_sum_erase _ _ hm, z, zero_add]
        · rw [erase_eq_of_notMem hm]
      rw [e]
      exact le_best (e := fun I : Idx n h => excess R a (V X I)) (fun J hJ => (mem_insert.1 (h1 (mem_of_mem_erase hJ))).resolve_left (ne_of_mem_erase hJ))
        fun J hJ K hK => h2 J (mem_of_mem_erase hJ) K (mem_of_mem_erase hK)
    refine congrArg (fun z => Real.exp (-(w * z))) ?_
    convert this
  · have : best (fun I : Idx n h => excess R a (V X I)) T = best (fun I : Idx n h => excess R a (V Y I)) T := by
      unfold best
      refine sup'_congr _ rfl fun P hP => sum_congr rfl fun J hJ => ?_
      beta_reduce
      rw [hV J X Y fun i hi => off i fun g hg e => ?_]
      exact disjoint_left.1 (dis J ((mem_filter.1 hP).2.1 hJ)) hg (mem_filter.2 ⟨mem_univ _, i, hi, e⟩)
    rw [this]
  · rw [← Real.exp_add, Real.exp_le_exp]
    have z : excess R a (V X I) = 1 := by
      have : 1 ≤ (V X I - a) / R := by rw [le_div_iff₀ hR]; linarith
      unfold excess clip; rw [max_eq_right (by linarith), min_eq_left this]; norm_num
    have : best (fun I : Idx n h => excess R a (V X I)) (T.filter (· ∉ Nb (groupsOf ρ) I)) + 1 ≤ best (fun I : Idx n h => excess R a (V X I)) T := by
      rw [← le_sub_iff_add_le]
      refine best_le fun P h1 h2 => ?_
      rw [le_sub_iff_add_le, ← z]
      have far : ∀ J ∈ P, J ≠ I ∧ Disjoint (groupsOf ρ I) (groupsOf ρ J) := fun J hJ => not_nb (mem_filter.1 (h1 hJ)).2
      have nI : I ∉ P := fun hm => (far I hm).1 rfl
      have := le_best (e := fun I : Idx n h => excess R a (V X I)) (T := T) (P := insert I P) (insert_subset hI fun J hJ => (mem_filter.1 (h1 hJ)).1) (by
        intro J hJ K hK ne
        rcases mem_insert.1 hJ with q1 | q1 <;> rcases mem_insert.1 hK with q2 | q2
        · exact absurd (q1.trans q2.symm) ne
        · rw [q1]; exact disjoint_lines hρ (far K q2).2
        · rw [q2]; exact (disjoint_lines hρ (far J q1).2).symm
        · exact h2 J q1 K q2 ne)
      rw [sum_insert nI] at this; linarith
    have t : -(w * best (fun I : Idx n h => excess R a (V X I)) T) ≤ -w + -(w * best (fun I : Idx n h => excess R a (V X I)) (T.filter (· ∉ Nb (groupsOf ρ) I))) := by
      nlinarith [mul_le_mul_of_nonneg_left this hw]
    convert t

/-- Estimates (weight-lower) and (remove): the mean of the capped weight Q = exp(-D) under an admissible law, and the mass of the violations. -/
theorem side_bounds {ρ : Fin n → Option G} (hρ : ∀ i, ρ i ≠ none) {d k : ℕ} {X₀ : Table n} {W : Table n → ℝ} {δ β Λ w R a : ℝ} (hw : 0 ≤ w) (hR : 0 < R)
    (V : Table n → Finset (Fin n) → ℝ) (hV : ∀ (I : Idx n h) X Y, (∀ i ∈ I.1, X i = Y i) → V X I = V Y I)
    (hA : Admissible ρ d X₀ W k δ β) (r : Rare ρ d X₀ (groupsOf (h := h) ρ) (fun I X => a < V X I) k δ β) :
    Real.exp (-((1 + 32 * δ) * ∑ I : Idx n h, prEnv ρ d X₀ fun X => a < V X I)) ≤ ew ρ d X₀ W (fun X => Real.exp (-penalty h Λ w R a (V X))) ∧
      ew ρ d X₀ W (fun X => if ∃ I : Idx n h, a + R ≤ V X I then Real.exp (-penalty h Λ w R a (V X)) else 0) ≤
        2 * Real.exp (-w) * (∑ I : Idx n h, prEnv ρ d X₀ fun X => a < V X I) * ew ρ d X₀ W (fun X => Real.exp (-penalty h Λ w R a (V X))) + Real.exp (-(10 * Λ)) := by
  have we := row_weight (h := h) (a := a) hρ hw hR V hV
  obtain ⟨q, hq⟩ : ∃ q : Table n → ℝ, q = fun X => Real.exp (-(w * best (fun I : Idx n h => excess R a (V X I)) univ)) := ⟨_, rfl⟩
  have q0 : ∀ X, 0 < q X := fun X => by rw [hq]; exact Real.exp_pos _
  have b1 : ∀ X, q X ≤ Real.exp (-penalty h Λ w R a (V X)) := fun X => by
    rw [hq, Real.exp_le_exp, neg_le_neg_iff, penalty_eq]; exact min_le_right _ _
  have b2 : ∀ X, Real.exp (-penalty h Λ w R a (V X)) ≤ q X + Real.exp (-(10 * Λ)) := fun X => by
    rw [penalty_eq]
    rcases min_choice (10 * Λ) (w * best (fun I : Idx n h => excess R a (V X I)) univ) with e | e <;> rw [e]
    · linarith [q0 X]
    · rw [hq]; linarith [Real.exp_pos (-(10 * Λ))]
  have m1 : ew ρ d X₀ W q ≤ ew ρ d X₀ W (fun X => Real.exp (-penalty h Λ w R a (V X))) := ew_mono hA b1
  have lo := weight_lower hA r we univ
  rw [← hq] at lo
  refine ⟨lo.trans m1, ?_⟩
  have p0 : ∀ I : Idx n h, 0 ≤ prEnv ρ d X₀ fun X => a < V X I := fun I => prEnv_nonneg _
  have s1 : ew ρ d X₀ W (fun X => if ∃ I : Idx n h, a + R ≤ V X I then Real.exp (-penalty h Λ w R a (V X)) else 0) ≤
      ew ρ d X₀ W (fun X => ∑ I : Idx n h, (if a + R ≤ V X I then q X else 0) + Real.exp (-(10 * Λ))) := by
    refine ew_mono hA fun X => ?_
    have nn : ∀ I : Idx n h, 0 ≤ (if a + R ≤ V X I then q X else 0) := fun I => by split_ifs; exacts [(q0 X).le, le_rfl]
    by_cases ex : ∃ I : Idx n h, a + R ≤ V X I
    · rw [ite_eq_left ex]
      obtain ⟨I, hI⟩ := ex
      have := single_le_sum (f := fun I : Idx n h => if a + R ≤ V X I then q X else 0) (fun I _ => nn I) (mem_univ I)
      beta_reduce at this
      rw [ite_eq_left hI] at this
      linarith [b2 X]
    · rw [ite_eq_right ex]
      exact add_nonneg (sum_nonneg fun I _ => nn I) (Real.exp_pos _).le
  have s2 : ew ρ d X₀ W (fun X => ∑ I : Idx n h, (if a + R ≤ V X I then q X else 0) + Real.exp (-(10 * Λ))) =
      ∑ I : Idx n h, ew ρ d X₀ W (fun X => if a + R ≤ V X I then q X else 0) + Real.exp (-(10 * Λ)) := by
    unfold ew
    simp only [mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm, ← sum_mul, hA.one, one_mul]
  rw [s2] at s1
  refine s1.trans ?_
  gcongr
  calc _ ≤ ∑ I : Idx n h, 2 * Real.exp (-w) * (prEnv ρ d X₀ fun X => a < V X I) * ew ρ d X₀ W q := by
        refine sum_le_sum fun I _ => ?_
        have := violation hA r we (Real.exp_pos _).le univ (mem_univ I)
        rw [hq]; exact this
    _ = 2 * Real.exp (-w) * (∑ I : Idx n h, prEnv ρ d X₀ fun X => a < V X I) * ew ρ d X₀ W q := by rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by
        have := sum_nonneg fun I (_ : I ∈ (univ : Finset (Idx n h))) => p0 I
        gcongr

end BallsRows
