module

public import FiniteMath.ChangingBlocks.ReportsThrough
public import FiniteMath.ChangingBlocks.Enough
public import FiniteMath.ChangingBlocks.Needed

@[expose] public section

/-!
# The group sizes when the lost block changes from group to group

The four theorems here need two facts about finite sets of points: the least size of a
paired set, and a pair of families of that size in total that no report tells apart.
Both are hypotheses in this file.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

/-- The common form of the four theorems. The blocks in O occur, and the reports show the
integrals of the polynomials in the coordinates outside each block in O'. Nonempty paired
sets for O' have at least N points, and an invisible pair for O has at most N points. -/
theorem threshold {R : Kind ι} {O O' : Set (Finset ι)} {w : Finset ι → ℝ} (hw : isDraw O w)
    (hι : 2 ≤ Fintype.card ι) (cover : ∃ a, ∀ i ≠ a, ∃ B ∈ O', i ∉ B) {n h N k : ℕ} (hh : 0 < h)
    (shown : ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → sameReports R w n μ ν →
      ∀ B ∈ O', agreeFree n B μ ν)
    (card : ∀ (Z P : Finset (ι → ℝ)) (s : ℝ), (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty →
      paired O' Z → N ≤ Z.card ∧ (P ⊆ Z → meets O' Z P → N ≤ 2 * P.card))
    (hk : 0 < k) (hN : 2*k ≤ N) (pair : invisible R O n k) :
    (tellMixtures R w n h ↔ 2*h < N ∧ 2*h-1 ≤ n) ∧ (tellLaws R w n h ↔ 2*h < N ∧ 2*h ≤ n) := by
  have few (t : tellMixtures R w n h) : 2*h < N := by
    have := types_need hw hk pair t
    omega
  refine ⟨⟨fun t => ⟨few t, mixtures_need hι hh t⟩, ?_⟩,
    ⟨fun t => ⟨few t.mixtures, laws_need hι hh t⟩, ?_⟩⟩
  · rintro ⟨h1, h2⟩ μ ν hμ hν aμ aν e
    exact mixtures_enough (fun Z sums ne p => (card Z Z 1 sums ne p).1) h1 h2 hμ hν aμ aν
      (shown μ ν hμ hν e)
  · rintro ⟨h1, h2⟩ μ ν hμ hν aμ e
    exact laws_enough cover (fun Z P sums ne p => (card Z P 1 sums ne p).2) h1 h2 hμ hν aμ
      (shown μ ν hμ hν e)

/-- Every slot except a lies outside some block of b slots that contains a. -/
theorem cover_through (a : ι) {b : ℕ} (hb : 0 < b) (hm : b < Fintype.card ι) :
    ∀ i ≠ a, ∃ B ∈ blocksThrough a b, i ∉ B := by
  intro i hi
  obtain ⟨B, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (s := {a}) (t := univ.erase i)
    (n := b) (by simpa using hi.symm) (by rw [Finset.card_singleton]; exact hb)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
  exact ⟨B, ⟨h3, h1 (Finset.mem_singleton_self a)⟩, fun k => Finset.notMem_erase i _ (h2 k)⟩

theorem cover_all {b : ℕ} (hb : 0 < b) (hm : b < Fintype.card ι) :
    ∃ a : ι, ∀ i ≠ a, ∃ B ∈ allBlocks ι b, i ∉ B := by
  obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨B, hB, out⟩ := cover_through a hb hm i hi
  exact ⟨B, hB.1, out⟩

/-- The bound is at least 2, because its largest part is at least 2. -/
theorem two_le_bound {m b : ℕ} (hb : 2 ≤ b) (hm : b ≤ m) : 2 ≤ bound m b := by
  have mem : b-2 ∈ Finset.range (b-1) := Finset.mem_range.mpr (by omega)
  have part : 2 ≤ (m+(b-2))/(b-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have fac : 2 ≤ ((m+(b-2))/(b-1)).factorial := Nat.factorial_le part
  refine fac.trans (Nat.le_of_dvd (Finset.prod_pos fun j _ => Nat.factorial_pos _) ?_)
  exact Finset.dvd_prod_of_mem (fun j => ((m+j)/(b-1)).factorial) mem

/-- Labels lost, and every block of b slots occurs: the group sizes 2h-1 and 2h, for
h < F(m, b)/2. -/
theorem lost_threshold_of (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (allBlocks ι b) w) (n h : ℕ) (hh : 0 < h)
    (card : ∀ (Z P : Finset (ι → ℝ)) (s : ℝ), (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty →
      paired (allBlocks ι b) Z → bound (Fintype.card ι) b ≤ Z.card ∧
        (P ⊆ Z → meets (allBlocks ι b) Z P → bound (Fintype.card ι) b ≤ 2 * P.card))
    (pair : ∃ p q : Fin (bound (Fintype.card ι) b / 2) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ allBlocks ι b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance lost B x (p i) = ∑ i, chance lost B x (q i) ∧
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i)) :
    (tellMixtures lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h-1 ≤ n) ∧
    (tellLaws lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h ≤ n) := by
  obtain ⟨p, q, hp, hq, _, _, d, e⟩ := pair
  have two := two_le_bound hb hm.le
  exact threshold hw (by omega) (cover_all (by omega) hm) hh
    (fun μ ν hμ hν r B hB => (lost_agree hμ hν (r.chances hw hB)).free) card
    (Nat.div_pos two two_pos) (Nat.mul_div_le _ 2) ⟨p, q, hp, hq, d, fun B hB x => (e B hB n x).1⟩

/-- The same for pooled blocks. -/
theorem pooled_threshold_of (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (allBlocks ι b) w) (n h : ℕ) (hh : 0 < h)
    (card : ∀ (Z P : Finset (ι → ℝ)) (s : ℝ), (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty →
      paired (allBlocks ι b) Z → bound (Fintype.card ι) b ≤ Z.card ∧
        (P ⊆ Z → meets (allBlocks ι b) Z P → bound (Fintype.card ι) b ≤ 2 * P.card))
    (pair : ∃ p q : Fin (bound (Fintype.card ι) b / 2) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ allBlocks ι b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance lost B x (p i) = ∑ i, chance lost B x (q i) ∧
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i)) :
    (tellMixtures pooled w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h-1 ≤ n) ∧
    (tellLaws pooled w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h ≤ n) := by
  obtain ⟨p, q, hp, hq, _, _, d, e⟩ := pair
  have two := two_le_bound hb hm.le
  exact threshold hw (by omega) (cover_all (by omega) hm) hh
    (fun μ ν hμ hν r B hB => pooled_agree hμ hν (r.chances hw hB)) card
    (Nat.div_pos two two_pos) (Nat.mul_div_le _ 2) ⟨p, q, hp, hq, d, fun B hB x => (e B hB n x).2⟩

/-- Labels lost, and only the blocks through one slot occur: the same bound, because these
blocks show the integrals for all blocks of b slots. -/
theorem lost_threshold_through_of (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι)
    (w : Finset ι → ℝ) (hw : isDraw (blocksThrough i b) w) (n h : ℕ) (hh : 0 < h)
    (card : ∀ (Z P : Finset (ι → ℝ)) (s : ℝ), (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty →
      paired (allBlocks ι b) Z → bound (Fintype.card ι) b ≤ Z.card ∧
        (P ⊆ Z → meets (allBlocks ι b) Z P → bound (Fintype.card ι) b ≤ 2 * P.card))
    (pair : ∃ p q : Fin (bound (Fintype.card ι) b / 2) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ allBlocks ι b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance lost B x (p i) = ∑ i, chance lost B x (q i) ∧
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i)) :
    (tellMixtures lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h-1 ≤ n) ∧
    (tellLaws lost w n h ↔ 2*h < bound (Fintype.card ι) b ∧ 2*h ≤ n) := by
  obtain ⟨p, q, hp, hq, _, _, d, e⟩ := pair
  have two := two_le_bound hb hm.le
  exact threshold hw (by omega) (cover_all (by omega) hm) hh
    (fun μ ν hμ hν r B hB => (agree_through (by omega) hμ hν
      (fun C hC => lost_agree hμ hν (r.chances hw hC)) hB).free) card
    (Nat.div_pos two two_pos) (Nat.mul_div_le _ 2)
    ⟨p, q, hp, hq, d, fun B hB x => (e B hB.1 n x).1⟩

/-- Pooled blocks, and only those through one slot occur: the bound is 2^(m-b). -/
theorem pooled_threshold_through_of (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι)
    (w : Finset ι → ℝ) (hw : isDraw (blocksThrough i b) w) (n h : ℕ) (hh : 0 < h)
    (card : ∀ (Z P : Finset (ι → ℝ)) (s : ℝ), (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty →
      paired (blocksThrough i b) Z → 2^(Fintype.card ι - b + 1) ≤ Z.card ∧
        (P ⊆ Z → meets (blocksThrough i b) Z P → 2^(Fintype.card ι - b + 1) ≤ 2 * P.card))
    (pair : ∃ p q : Fin (2^(Fintype.card ι - b)) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ blocksThrough i b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i)) :
    (tellMixtures pooled w n h ↔ 2*h < 2^(Fintype.card ι - b + 1) ∧ 2*h-1 ≤ n) ∧
    (tellLaws pooled w n h ↔ 2*h < 2^(Fintype.card ι - b + 1) ∧ 2*h ≤ n) := by
  obtain ⟨p, q, hp, hq, _, _, d, e⟩ := pair
  exact threshold hw (by omega) ⟨i, cover_through i (by omega) hm⟩ hh
    (fun μ ν hμ hν r B hB => pooled_agree hμ hν (r.chances hw hB)) card
    (Nat.two_pow_pos _) (by rw [pow_succ, mul_comm]) ⟨p, q, hp, hq, d, fun B hB x => e B hB n x⟩

end ChangingBlocks
