module

public import FiniteMath.Corank.Events
public import FiniteMath.Corank.Block
public import FiniteMath.Corank.Reduction

@[expose] public section

/-!
# From fixed layouts to the nonsparse corank event

For each matrix with no short mod-two kernel vector, choose a sorted
dyadic lift before sampling the layout. Apply the block estimate to all
nonzero parameters killed by 2^L. The resulting event for a fixed layout
may use any lift. Averaging loses a factor two, and the union over the
sorted pivot sets loses at most n choose k.
-/

noncomputable section
namespace Regime
open Equiv Finset Matrix SignRank
open scoped Classical

variable {n k : ℕ} {δ τ : ℝ} (p : Regime n k δ τ)

private theorem middleFits : p.m ≤ n - k := by
  have := p.hsize
  omega

/-- This parameter set depends only on the regime, not on the selected lift. -/
private def lowParams : Finset p.Host :=
  univ.filter fun z => z ≠ 0 ∧ (2 ^ p.L : ℕ) • z = 0

private theorem mem_lowParams {z : p.Host} :
    z ∈ p.lowParams ↔ z ≠ 0 ∧ (2 ^ p.L : ℕ) • z = 0 := by
  simp [lowParams]

private theorem card_lowParams : #p.lowParams ≤ 2 ^ (p.L * k) := by
  have h := Witness.card_low (fun _ : Fin k => p.J) (AddEquiv.refl p.Host) (fun _ => p.hJ)
  rw [Fintype.card_fin, ← pow_mul] at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_le_card fun z hz =>
    mem_filter.mpr ⟨mem_univ _, (p.mem_lowParams.mp hz).2⟩

/-- Each nonzero entry gives one contraction by q. Every T contractions
are worth a factor 1/2, uniformly for parameters of order dividing 2^L. -/
theorem low_product (x : Fin p.m → ZMod (2 ^ p.J))
    (hlow : ∀ i, (2 ^ p.L : ℕ) • x i = 0)
    (hmany : τ / 8 * p.m ≤ (#{i | x i ≠ 0} : ℝ)) :
    ∏ i, Grid.b (x i) ≤ 1 / 2 ^ p.r := by
  have hcard : p.T * p.r ≤ #{i | x i ≠ 0} := by
    rw [mul_comm]
    exact (Nat.cast_le (α := ℝ)).mp (p.hlow.trans hmany)
  calc
    ∏ i, Grid.b (x i) ≤ ∏ i, if x i ≠ 0 then Grid.q p.L else 1 := by
      apply prod_le_prod₀ (fun _ _ => Grid.b_nonneg _)
      intro i _
      by_cases hi : x i ≠ 0
      · rw [ite_eq_left hi]
        exact Grid.b_le_q hi (hlow i)
      · rw [ite_eq_right hi]
        exact Grid.b_le_one _
    _ = Grid.q p.L ^ #{i | x i ≠ 0} := by rw [← prod_filter, prod_const]
    _ ≤ Grid.q p.L ^ (p.T * p.r) :=
      pow_le_pow_of_le_one (Grid.q_nonneg _) (Grid.q_lt_one _).le hcard
    _ ≤ 1 / 2 ^ p.r := by
      rw [pow_mul, ← one_pow p.r (M := ℝ), ← div_pow]
      exact pow_le_pow_left₀ (pow_nonneg (Grid.q_nonneg _) _) p.hpow' p.r

private def nonpivot (I : Corner.Positions n k) (V : p.Lifted) (z : p.Host) :=
  univ.filter fun i => V z (Corner.rest I i) ≠ 0

/-- Half the permutations give the required support simultaneously for
all low-order parameters of this particular lift. -/
private theorem many_hits (I : Corner.Positions n k) (V : p.Lifted) (W : Square n)
    (hp : ∀ z i, V z (Corner.pick I i) = z i)
    (hV : ∀ z, Lift.bits (ZMod (2 ^ p.J)) W *ᵥ V z = 0)
    (hs : ∀ v ∈ Sparse.short n τ, ¬ Sparse.Kills W v) :
    Fintype.card (Perm (Fin (n-k))) ≤
      2 * #{σ : Perm (Fin (n-k)) | ∀ z ∈ p.lowParams, τ / 8 * p.m ≤
        (#{i : Fin p.m | V z (Corner.rest I (σ (Fin.castLE p.middleFits i))) ≠ 0} : ℝ)} := by
  have hd : ∀ z ∈ p.lowParams,
      τ / 2 * Fintype.card (Fin (n-k)) ≤ (#(p.nonpivot I V z) : ℝ) := by
    intro z hz
    have hne : V z ≠ 0 := by
      intro h
      apply (p.mem_lowParams.mp hz).1
      funext i
      rw [← hp z i, h]
      rfl
    exact Reduction.rest_support_bound I hs p.hτ.le p.hpivot hne (hV z)
  have h := Block.half_indexed (Block.first p.middleFits) p.lowParams (p.nonpivot I V)
    (p.hτ'.le.trans (by norm_num)) p.card_lowParams hd (by simpa using p.hmany)
  simpa [Block.hits_first, nonpivot] using h

/-- Double counting on the actual uniform array space. -/
private theorem average_prob {Y : Type*} [Fintype Y] [Nonempty Y]
    (Q : Square n → Prop) (event : Y → Square n → Prop)
    (h : ∀ W, Q W → Fintype.card Y ≤ 2 * #{y | event y W}) :
    ∃ y, Sparse.prob Q ≤ 2 * Sparse.prob (event y) := by
  have hp (W : Square n) (hW : W ∈ univ.filter Q) :
      Fintype.card Y ≤ 2 * #{y | W ∈ univ.filter (event y)} := by
    simpa using h W (mem_filter.mp hW).2
  obtain ⟨y, hy⟩ := Block.averaging (univ.filter Q) (fun y => univ.filter (event y)) hp
  refine ⟨y, ?_⟩
  simp only [Sparse.prob, proportion, Rat.cast_div, Rat.cast_natCast, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hy) (Nat.cast_nonneg _)

/-- Every candidate lift uses the same permutation of the nonpivot positions.
For a fixed permutation the only remaining choice of layout is the pivot set. -/
private theorem eligible_half (K : Type*) [Field K] [CharZero K]
    (E : Corner.Positions n k → Perm (Fin (n-k)) → p.Layout)
    (hp : ∀ I σ i, (E I σ).symm (.inl i) = Corner.pick I i)
    (hm : ∀ I σ j, (E I σ).symm (.inr (.inr (.inl j))) =
      Corner.rest I (σ (Fin.castLE p.middleFits j)))
    (W : Square n) (hw : k ≤ n - (bits K W).rank ∧
      ∀ v ∈ Sparse.short n τ, ¬ Sparse.Kills W v) :
    Fintype.card (Perm (Fin (n-k))) ≤ 2 * #{σ | ∃ I, p.eligible (E I σ) W} := by
  have hr : (bits K W).rank ≤ n-k := by
    have := p.hk
    omega
  obtain ⟨I, V, hI, hV⟩ := Lift.kernel_graph_sorted K W p.hkn hr p.J
  refine (p.many_hits I V W hI hV hw.2).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro σ hσ
  refine mem_filter.mpr ⟨mem_univ _, I, V, ?_, hV, ?_⟩
  · intro z i
    rw [hp, hI]
  · intro z hz hl
    apply p.low_product
    · have h : (2 ^ p.L : ℕ) • V z = 0 := by rw [← map_nsmul, hl, map_zero]
      exact fun i => congrFun h ((E I σ).symm (.inr (.inr (.inl i))))
    · have hh := (mem_filter.mp hσ).2 z (p.mem_lowParams.mpr ⟨hz, hl⟩)
      simpa only [middle, hm] using hh

/-- Average over the common permutation, then union-bound over sorted pivot sets.
The fixed-layout estimate can be any real bound B. -/
theorem avoiding_choose_le (K : Type*) [Field K] [CharZero K] {n k : ℕ} {δ τ : ℝ}
    (p : Regime n k δ τ) {B : ℝ} (h : ∀ E : p.Layout, Sparse.prob (p.eligible E) ≤ B) :
    Sparse.avoiding K n k (Sparse.short n τ) ≤ 2 * (n.choose k : ℝ) * B := by
  have he : n-k = p.a + p.m + p.m := by
    unfold a
    have := p.hsize
    omega
  choose E hp hm using fun (I : Corner.Positions n k) (σ : Perm (Fin (n-k))) =>
    Reduction.ordering I σ p.middleFits he p.hkn
  let event := fun σ W => ∃ I, p.eligible (E I σ) W
  obtain ⟨σ, hσ⟩ := average_prob (fun W : Square n => k ≤ n - (bits K W).rank ∧
    ∀ v ∈ Sparse.short n τ, ¬ Sparse.Kills W v) event (by
    intro W hw
    convert! p.eligible_half K E hp hm W hw using 3
    ext σ
    simp [event])
  refine hσ.trans ?_
  rw [GraphLaw.prob_eq_pr, mul_assoc, ← Corner.card_positions]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Smooth.pr_union (fun W I => p.eligible (E I σ) W)
  intro I
  rw [← GraphLaw.prob_eq_pr]
  exact h _

/-- The nonsparse cost used by the small-corank regime. -/
theorem avoiding_le (K : Type*) [Field K] [CharZero K] {n k : ℕ} {δ τ : ℝ}
    (p : Regime n k δ τ) (h : ∀ E : p.Layout, Sparse.prob (p.eligible E) ≤ p.fixed) :
    Sparse.avoiding K n k (Sparse.short n τ) ≤ p.bound := by
  have hf : 0 ≤ p.fixed := by
    unfold fixed
    have := p.hδ
    positivity
  apply (avoiding_choose_le K p h).trans
  unfold bound
  apply mul_le_mul_of_nonneg_right _ hf
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact_mod_cast Nat.choose_le_pow n k

end Regime
