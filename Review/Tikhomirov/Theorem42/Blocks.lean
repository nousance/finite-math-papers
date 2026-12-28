module

public import Review.Tikhomirov.Statements4
public import Review.Tikhomirov.Theorem42.Compose
public import Review.Tikhomirov.Theorem42.Params
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Proof of Theorem 4.2: the factors of an admissible set, and one block

* `isIntervalUnion_of_admissible`: every factor `A_i` of an
  `(N, n, K, δ)`-admissible set with `N ≥ 1` is a disjoint union of integer
  intervals of cardinality at least `N` each, which is what Proposition 4.10
  asks of the distributions of the `X_i` (TeX 1235-1236). For `i > δ n` it is
  one interval of cardinality at least `2N + 1`. For `i ≤ δ n` it is an
  origin-symmetric union of two intervals that misses `[-N, N]` and has at
  least `2N` elements; such a set is `[a, b] ∪ [-b, -a]` with `0 < a ≤ b`
  (`isIntervalUnion_of_twoIntervals`), two disjoint intervals of the same
  cardinality, at least `N`.
* `nonempty_of_admissible`, `isLaw_unif_factor`: the factors are nonempty, so
  the uniform weights are laws.
* `refine_step`: the conditioning step for one block of coordinates
  (TeX 1508-1515), as a Fubini statement for `unifBox A`.
-/

namespace Tikhomirov.Theorem42

open Finset

noncomputable section

/-! ## Factors of an admissible set are unions of intervals -/

theorem isIntervalUnion_one {N : ℕ} {a b : ℤ} (hc : N ≤ (Finset.Icc a b).card) :
    Statements.IsIntervalUnion N (Finset.Icc a b) := by
  refine ⟨1, fun _ => a, fun _ => b, Nat.one_pos, ?_, ?_, ?_⟩
  · ext x
    simp
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro _
    exact hc

theorem isIntervalUnion_two {N : ℕ} {a b c d : ℤ}
    (hdis : Disjoint (Finset.Icc a b) (Finset.Icc c d)) (h1 : N ≤ (Finset.Icc a b).card)
    (h2 : N ≤ (Finset.Icc c d).card) :
    Statements.IsIntervalUnion N (Finset.Icc a b ∪ Finset.Icc c d) := by
  refine ⟨2, ![a, c], ![b, d], by norm_num, ?_, ?_, ?_⟩
  · ext x
    simp [Fin.exists_fin_two]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdis
    · exact hdis.symm
    · exact absurd rfl hij
  · intro j
    fin_cases j
    · exact h1
    · exact h2

/-- An origin-symmetric union of two integer intervals that misses `[-N, N]`
and has at least `2N ≥ 2` elements is a disjoint union of two intervals of
cardinality at least `N` each (TeX 533-534 versus TeX 1235-1236). -/
theorem isIntervalUnion_of_twoIntervals {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hsymm : ∀ x ∈ S, -x ∈ S) (h2 : IsTwoIntervals S) (hcard : 2 * N ≤ S.card)
    (hmiss : ∀ x ∈ S, x ∉ Finset.Icc (-(N : ℤ)) N) : Statements.IsIntervalUnion N S := by
  obtain ⟨a, b, c, d, rfl⟩ := h2
  have hmem : ∀ x, x ∈ Finset.Icc a b ∪ Finset.Icc c d ↔ (a ≤ x ∧ x ≤ b) ∨ (c ≤ x ∧ x ≤ d) :=
    fun x => by rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
  have h0 : ¬((a ≤ 0 ∧ 0 ≤ b) ∨ (c ≤ 0 ∧ 0 ≤ d)) := fun h =>
    hmiss 0 ((hmem 0).mpr h) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hne : (Finset.Icc a b ∪ Finset.Icc c d).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀' := (hmem (-x₀)).mp (hsymm x₀ hx₀)
  have hx₀'' := (hmem x₀).mp hx₀
  have hab : a ≤ b := by omega
  have hcd : c ≤ d := by omega
  have ha' := (hmem (-a)).mp (hsymm a ((hmem a).mpr (Or.inl ⟨le_rfl, hab⟩)))
  have hb' := (hmem (-b)).mp (hsymm b ((hmem b).mpr (Or.inl ⟨hab, le_rfl⟩)))
  have hc' := (hmem (-c)).mp (hsymm c ((hmem c).mpr (Or.inr ⟨le_rfl, hcd⟩)))
  have hd' := (hmem (-d)).mp (hsymm d ((hmem d).mpr (Or.inr ⟨hcd, le_rfl⟩)))
  have hd_eq : d = -a := by omega
  have hc_eq : c = -b := by omega
  subst hd_eq hc_eq
  have hdis : Disjoint (Finset.Icc a b) (Finset.Icc (-b) (-a)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_Icc] at hx hx'
    omega
  have hcardeq : (Finset.Icc (-b) (-a)).card = (Finset.Icc a b).card := by
    rw [Int.card_Icc, Int.card_Icc]
    congr 1
    ring
  rw [Finset.card_union_of_disjoint hdis, hcardeq] at hcard
  exact isIntervalUnion_two hdis (by omega) (by omega)

/-- Every factor of an admissible set (`N ≥ 1`) is a disjoint union of integer
intervals of cardinality at least `N` each. -/
theorem isIntervalUnion_of_admissible {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) (hN : 1 ≤ N) (i : Fin n) :
    Statements.IsIntervalUnion N (A i) := by
  rcases lt_or_ge (δ * n) ((i : ℝ) + 1) with h | h
  · obtain ⟨⟨a, b, hab⟩, hc⟩ := hA.interval i h
    rw [hab] at hc ⊢
    exact isIntervalUnion_one (by omega)
  · obtain ⟨h2, hc, hm⟩ := hA.twoIntervals i h
    exact isIntervalUnion_of_twoIntervals hN (hA.symm i) h2 hc hm

theorem nonempty_of_admissible {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) (hN : 1 ≤ N) (i : Fin n) : (A i).Nonempty := by
  rcases lt_or_ge (δ * n) ((i : ℝ) + 1) with h | h
  · have hc := (hA.interval i h).2
    exact Finset.card_pos.mp (by omega)
  · have hc := (hA.twoIntervals i h).2.1
    exact Finset.card_pos.mp (by omega)

theorem isLaw_unif_factor {n : ℕ} {A : Fin n → Finset ℤ} (hne : ∀ i, (A i).Nonempty)
    (i : Fin n) : IsLaw (unif ↥(A i)) := by
  have : Nonempty ↥(A i) := (hne i).to_subtype
  exact isLaw_unif _

/-! ## One block -/

/-- **The conditioning step for one block** (TeX 1508-1515). Let `i + r ≤ n`.
Suppose that for every outcome `X` with `‖f_{𝒜,p,i}‖_∞ ≤ T`, the probability
over independent `Y_k` uniform on `A_{i+k}` (`k < r`) that
`‖E_b f_{𝒜,p,i}(· + ∑ b_k Y_k)‖_∞ > T'` is at most `c`. Then
`P{‖f_{𝒜,p,i}‖_∞ ≤ T and ‖f_{𝒜,p,i+r}‖_∞ > T'} ≤ c`. -/
theorem refine_step (p : ℝ) {n : ℕ} {A : Fin n → Finset ℤ} (hne : ∀ j, (A j).Nonempty)
    (f : ℤ → ℝ) {i r : ℕ} (h : i + r ≤ n) {T T' c : ℝ} (hc0 : 0 ≤ c)
    (hstep : ∀ X : ∀ j, ↥(A j),
      linfNorm (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h)) ≤ T →
        prob (unifBox fun k : Fin r => A (blockIdx i r h k))
            (fun Y => T' < linfNorm (bernAvg p
              (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h))
              fun k => (Y k : ℤ)))
          ≤ c) :
    prob (unifBox A)
        (fun X =>
          linfNorm (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h)) ≤ T ∧
          T' < linfNorm (fAvg p f (fun j => (X j : ℤ)) (i + r) h))
      ≤ c := by
  have hi : i ≤ n := le_trans (Nat.le_add_right i r) h
  have hlow : ∀ (X : ∀ j, ↥(A j)) (Y : ∀ k, ↥(A (blockIdx i r h k))),
      fAvg p f (fun j => ((overwrite (blockIdx i r h) X Y j : ↥(A j)) : ℤ)) i hi =
        fAvg p f (fun j => (X j : ℤ)) i hi := by
    intro X Y
    refine Averaging.fAvg_congr p f hi fun j hj => ?_
    have hnot : ¬∃ k, blockIdx i r h k = j := by
      rintro ⟨k, rfl⟩
      exact absurd hj (Nat.not_lt.mpr (Nat.le_add_right i k))
    exact congrArg Subtype.val (overwrite_of_not X Y hnot)
  have hhigh : ∀ (X : ∀ j, ↥(A j)) (Y : ∀ k, ↥(A (blockIdx i r h k))),
      fAvg p f (fun j => ((overwrite (blockIdx i r h) X Y j : ↥(A j)) : ℤ)) (i + r) h =
        bernAvg p (fAvg p f (fun j => (X j : ℤ)) i hi) (fun k => (Y k : ℤ)) := by
    intro X Y
    have hfun : (fun k : Fin r =>
        ((overwrite (blockIdx i r h) X Y (blockIdx i r h k) : ↥(A (blockIdx i r h k))) : ℤ)) =
        fun k => (Y k : ℤ) :=
      funext fun k => congrArg Subtype.val (overwrite_apply blockIdx_injective X Y k)
    have hadd := fAvg_add p f (fun j => ((overwrite (blockIdx i r h) X Y j : ↥(A j)) : ℤ)) i r h
    rw [hlow X Y] at hadd
    exact hadd.trans (congrArg (bernAvg p (fAvg p f (fun j => (X j : ℤ)) i hi)) hfun)
  refine prob_and_le_of_block (μ := fun j => unif ↥(A j)) (fun j => isLaw_unif_factor hne j)
    (blockIdx_injective (i := i) (r := r) (h := h))
    (fun X => linfNorm (fAvg p f (fun j => (X j : ℤ)) i hi) ≤ T)
    (fun X => T' < linfNorm (fAvg p f (fun j => (X j : ℤ)) (i + r) h))
    (fun X Y => Iff.of_eq (congrArg (fun g => linfNorm g ≤ T) (hlow X Y))) hc0 fun X hX => ?_
  have hEq : prob (piW fun k : Fin r => unif ↥(A (blockIdx i r h k)))
        (fun Y => T' < linfNorm (fAvg p f
          (fun j => ((overwrite (blockIdx i r h) X Y j : ↥(A j)) : ℤ)) (i + r) h)) =
      prob (unifBox fun k : Fin r => A (blockIdx i r h k))
        (fun Y => T' < linfNorm (bernAvg p (fAvg p f (fun j => (X j : ℤ)) i hi)
          fun k => (Y k : ℤ))) :=
    prob_congr _ fun Y => Iff.of_eq (congrArg (fun g => T' < linfNorm g) (hhigh X Y))
  exact hEq.le.trans (hstep X hX)

/-- **One application of Proposition 4.10 to a block** (TeX 1508-1515). `hRef`
is the conclusion of Proposition 4.10 for the given `n`, `N` and `r` block
coordinates, with probability bound `c`; `hsum` is the deterministic bound of
Lemma 4.4 for `f_{𝒜,p,i}`. Then
`P{‖f_{𝒜,p,i}‖_∞ ≤ L/(N√n) and ‖f_{𝒜,p,i+r}‖_∞ > ρ L/(N√n)} ≤ c`. -/
theorem refine_block {p R L₀ L c η : ℝ} {n N r : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c)
    (hRef : ∀ L : ℝ, 16 * R ≤ L → L ≤ L₀ →
      ∀ g : ℤ → ℝ, IsL1Density g → LogLipschitz η g →
        (∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g t ≤ R / Real.sqrt n) →
        (∀ t, g t ≤ L / (N * Real.sqrt n)) →
      ∀ B : Fin r → Finset ℤ, (∀ i, Statements.IsIntervalUnion N (B i)) →
        prob (unifBox B)
            (fun X => rho p * L / (N * Real.sqrt n) < linfNorm (bernAvg p g fun i => (X i : ℤ)))
          ≤ c)
    (hL1 : 16 * R ≤ L) (hL2 : L ≤ L₀) (hN1 : 1 ≤ N) {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : Admissible N n K δ A) {f : ℤ → ℝ} (hf : IsL1Density f) (hlip : LogLipschitz η f)
    {i : ℕ} (h : i + r ≤ n)
    (hsum : ∀ X : ∀ j, ↥(A j), ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N),
      fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h) t ≤ R / Real.sqrt n) :
    prob (unifBox A)
        (fun X =>
          linfNorm (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h))
            ≤ L / (N * Real.sqrt n) ∧
          rho p * L / (N * Real.sqrt n) < linfNorm (fAvg p f (fun j => (X j : ℤ)) (i + r) h))
      ≤ c := by
  refine refine_step p (fun j => nonempty_of_admissible hA hN1 j) f h hc0 fun X hX => ?_
  have hgd : IsL1Density (fAvg p f (fun j => (X j : ℤ)) i (le_trans (Nat.le_add_right i r) h)) :=
    hf.fAvg hp0 hp1 _ _ _
  exact hRef L hL1 hL2 _ hgd (hlip.fAvg hp0 hp1 _ _ _) (hsum X)
    (fun t => (Averaging.le_linfNorm hgd.bddAbove t).trans hX) _
    fun k => isIntervalUnion_of_admissible hA hN1 _

end

end Tikhomirov.Theorem42
