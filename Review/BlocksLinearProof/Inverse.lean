module

public import Review.BlocksLinearProof.Tied
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Labelled probabilities as linear combinations of incomplete ones -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- The functions spanned by the probabilities of the reports. -/
def seenSpan (R : Kind ι) (b n : ℕ) : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun z : {B : Finset ι // B.card = b} × (Fin n → ι) =>
    fun p => chance R z.1.1 z.2 p)

theorem kept_symm {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : kept B n x y) : kept B n y x :=
  fun i => (h i).symm

theorem chance_kept {n : ℕ} (B : Finset ι) (x : Fin n → ι) (p : ι → ℝ) :
    chance kept B x p = ((univ.filter fun y : Fin n → ι => kept B n x y).card : ℝ) *
      mon (count x) p := by
  unfold chance
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [prod_count, show count y = count x from funext fun i => ((Finset.mem_filter.mp hy).2 i).symm]

theorem size_kept {n : ℕ} (B : Finset ι) (x : Fin n → ι) :
    ((univ.filter fun y : Fin n → ι => kept B n x y).card : ℝ) ≠ 0 := by
  have : 0 < (univ.filter fun y : Fin n → ι => kept B n x y).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
  exact_mod_cast this.ne'

/-- With lost labels a tie gives the monomial at once. -/
theorem mon_lost {b n : ℕ} (hb : 2 ≤ b) (hn : n < degree (Fintype.card ι) b) {a : ι → ℕ}
    (ha : ∑ i, a i = n) : mon a ∈ seenSpan lost b n := by
  obtain ⟨B, hB, t, ht⟩ := exists_tie hb hn ha
  obtain ⟨x, hx⟩ := exists_count n a ha
  have e : (fun p => chance lost B x p) =
      ((univ.filter fun y : Fin n → ι => kept B n x y).card : ℝ) • mon a := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, ← hx, ← chance_kept]
    unfold chance
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact ⟨fun h i => congrFun (lost_tie h (hx ▸ ht)) i, lost_of_kept⟩
  rw [← Submodule.smul_mem_iff _ (size_kept B x), ← e]
  exact Submodule.subset_span ⟨(⟨B, hB⟩, x), rfl⟩

/-- The pooled probability as a combination of monomials. -/
theorem mon_spread (B : Finset ι) (g : ι → ℕ) (p : ι → ℝ) :
    mon g (spread B p) = ∑ a ∈ piAntidiag B (∑ i ∈ B, g i),
      (Nat.multinomial B a : ℝ) * mon (fun i => if i ∈ B then a i else g i) p := by
  have split : ∀ f : ι → ℝ, ∏ i, f i = (∏ i ∈ B, f i) * ∏ i ∈ Bᶜ, f i :=
    fun f => (Finset.prod_mul_prod_compl B f).symm
  have h1 : mon g (spread B p) = (∑ i ∈ B, p i) ^ (∑ i ∈ B, g i) * ∏ i ∈ Bᶜ, p i ^ g i := by
    unfold mon
    rw [split]
    congr 1
    · rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i hi => by rw [spread, ite_eq_left hi]
    · exact Finset.prod_congr rfl fun i hi => by
        rw [spread, ite_eq_right (Finset.mem_compl.mp hi)]
  rw [h1, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold mon
  rw [split, mul_assoc]
  congr 2
  · exact Finset.prod_congr rfl fun i hi => by simp only [ite_eq_left hi]
  · exact Finset.prod_congr rfl fun i hi => by simp only [ite_eq_right (Finset.mem_compl.mp hi)]

/-- With pooled blocks the monomials come in order of decreasing sums of squares. -/
theorem mon_pooled {b n : ℕ} (hb : 2 ≤ b) (hn : n < degree (Fintype.card ι) b) :
    ∀ (k : ℕ) (g : ι → ℕ), ∑ i, g i = n → n * n < squares g + k →
      mon g ∈ seenSpan pooled b n := by
  intro k
  induction k with
  | zero =>
    intro g hg h
    have := squares_le_sq g
    rw [hg] at this; omega
  | succ k ih =>
    intro g hg h
    obtain ⟨B, hB, t, ht⟩ := exists_tie hb hn hg
    obtain ⟨x, hx⟩ := exists_count n g hg
    set S := piAntidiag B (∑ i ∈ B, g i) with hS
    let ext : (ι → ℕ) → ι → ℕ := fun a i => if i ∈ B then a i else g i
    let a0 : ι → ℕ := fun i => if i ∈ B then g i else 0
    have a0mem : a0 ∈ S := by
      rw [hS, Finset.mem_piAntidiag]
      exact ⟨Finset.sum_congr rfl fun i hi => ite_eq_left hi,
        fun i hi => by by_contra h; exact hi (ite_eq_right h)⟩
    have ext0 : ext a0 = g := funext fun i => by
      by_cases hi : i ∈ B
      · simp only [ext, a0, ite_eq_left hi]
      · simp only [ext, ite_eq_right hi]
    have whole : mon g ∘ spread B ∈ seenSpan pooled b n := by
      have e : (fun p => chance pooled B x p) =
          ((LostLabels.size id fun j => merge B (x j) : ℕ) : ℝ) • (mon g ∘ spread B) := by
        funext p
        rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hx, ← pooled_event]
        rfl
      have pos : ((LostLabels.size id fun j => merge B (x j) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (LostLabels.size_pos _ _).ne'
      rw [← Submodule.smul_mem_iff _ pos, ← e]
      exact Submodule.subset_span ⟨(⟨B, hB⟩, x), rfl⟩
    have others : ∀ a ∈ S.erase a0, mon (ext a) ∈ seenSpan pooled b n := by
      intro a ha
      obtain ⟨ne, ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨h1, h2⟩ := Finset.mem_piAntidiag.mp ha
      have sums : ∀ f : ι → ℕ, ∑ i, f i = ∑ i ∈ B, f i + ∑ i ∈ Bᶜ, f i :=
        fun f => (Finset.sum_add_sum_compl B f).symm
      have out : ∀ F : ℕ → ℕ, ∑ i ∈ Bᶜ, F (ext a i) = ∑ i ∈ Bᶜ, F (g i) := fun F =>
        Finset.sum_congr rfl fun i hi => by simp only [ext, ite_eq_right (Finset.mem_compl.mp hi)]
      have ins : ∀ F : ℕ → ℕ, ∑ i ∈ B, F (ext a i) = ∑ i ∈ B, F (a i) := fun F =>
        Finset.sum_congr rfl fun i hi => by simp only [ext, ite_eq_left hi]
      refine ih _ ?_ ?_
      · have i1 := ins id
        have i2 := out id
        simp only [id] at i1 i2
        rw [sums, i1, i2, h1, ← hg, sums g]
      · have : squares g < squares (ext a) := by
          unfold squares
          rw [sums, sums (fun i => ext a i ^ 2), ins (· ^ 2), out (· ^ 2)]
          refine Nat.add_lt_add_right ?_ _
          obtain ⟨i, hi, hne⟩ : ∃ i ∈ B, a i ≠ t := by
            by_contra no
            push Not at no
            refine ne (funext fun i => ?_)
            by_cases hi : i ∈ B
            · simp only [a0, ite_eq_left hi]; rw [no i hi, ht i hi]
            · simp only [a0, ite_eq_right hi]
              by_contra h; exact hi (h2 i h)
          have key : ∑ i ∈ B, ((a i : ℤ) - t) ^ 2 = ∑ i ∈ B, (a i : ℤ) ^ 2 - ∑ i ∈ B, (g i : ℤ) ^ 2 := by
            have e1 : ∑ i ∈ B, (g i : ℤ) ^ 2 = B.card * (t:ℤ) ^ 2 := by
              rw [Finset.sum_congr rfl fun i hi => show (g i : ℤ) ^ 2 = (t:ℤ) ^ 2 by rw [ht i hi],
                Finset.sum_const, nsmul_eq_mul]
            have e2 : ∑ i ∈ B, (a i : ℤ) = B.card * (t:ℤ) := by
              have : ∑ i ∈ B, a i = B.card * t := by
                rw [h1, Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
              exact_mod_cast this
            simp only [sub_sq]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_mul,
              ← Finset.mul_sum, e1, e2, nsmul_eq_mul]
            ring
          have pos : 0 < ∑ i ∈ B, ((a i : ℤ) - t) ^ 2 :=
            Finset.sum_pos' (fun _ _ => sq_nonneg _)
              ⟨i, hi, sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))⟩
          rw [key] at pos
          zify
          linarith
        omega
    have sum : (Nat.multinomial B a0 : ℝ) • mon g =
        mon g ∘ spread B - ∑ a ∈ S.erase a0, (Nat.multinomial B a : ℝ) • mon (ext a) := by
      funext p
      have := mon_spread B g p
      rw [← hS, ← Finset.add_sum_erase _ _ a0mem] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.sum_apply]
      rw [this]
      change _ = (_ * mon (ext a0) p + _) - _
      rw [ext0]
      exact (add_sub_cancel_right _ _).symm
    have pos : (Nat.multinomial B a0 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.multinomial_pos (s := B) (f := a0)).ne'
    rw [← Submodule.smul_mem_iff _ pos, sum]
    exact Submodule.sub_mem _ whole (Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (others a ha))

theorem mon_seen {R : Kind ι} (hR : R = lost ∨ R = pooled) {b n : ℕ} (hb : 2 ≤ b)
    (hn : n < degree (Fintype.card ι) b) {a : ι → ℕ} (ha : ∑ i, a i = n) :
    mon a ∈ seenSpan R b n := by
  rcases hR with rfl | rfl
  · exact mon_lost hb hn ha
  · exact mon_pooled hb hn (n*n+1) a ha (by omega)

/-- A linear inverse exists below d(m, b) trials. -/
theorem linear_inverse (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (hn : n < degree (Fintype.card ι) b) (R : Kind ι) (hR : R = lost ∨ R = pooled) :
    ∃ A : (Fin n → ι) → Finset ι → (Fin n → ι) → ℝ, ∀ x : Fin n → ι, ∀ μ : Measure (ι → ℝ),
      isLaw μ → ∫ p, chance kept ∅ x p ∂μ =
        ∑ B ∈ univ.powersetCard b, ∑ y : Fin n → ι, A x B y * ∫ p, chance R B y p ∂μ := by
  have each : ∀ x : Fin n → ι, ∃ c : {B : Finset ι // B.card = b} × (Fin n → ι) → ℝ,
      ∑ z, c z • (fun p => chance R z.1.1 z.2 p) = fun p => chance kept ∅ x p := by
    intro x
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mp ?_
    have e : (fun p => chance kept ∅ x p) =
      ((univ.filter fun y : Fin n → ι => kept ∅ n x y).card : ℝ) • mon (count x) :=
        funext fun p => chance_kept ∅ x p
    rw [e]
    exact Submodule.smul_mem _ _ (mon_seen hR hb hn (sum_count x))
  choose c hc using each
  refine ⟨fun x B y => if h : B.card = b then c x (⟨B, h⟩, y) else 0, fun x μ hμ => ?_⟩
  have cont : ∀ (B : Finset ι) (y : Fin n → ι), Continuous fun p => chance R B y p := by
    intro B y; unfold chance; fun_prop
  have hx : ∀ p, chance kept ∅ x p = ∑ z, c x z * chance R z.1.1 z.2 p := fun p => by
    have := congrFun (hc x) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  simp only [hx]
  rw [integral_finsetSum _ fun z _ => (hμ.integrable (cont _ _)).const_mul _,
    Fintype.sum_prod_type]
  simp only [integral_const_mul]
  symm
  refine Finset.sum_bij' (fun B hB => ⟨B, (Finset.mem_powersetCard.mp hB).2⟩) (fun B _ => B.1)
    (fun _ _ => mem_univ _) (fun B _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun B hB => ?_
  exact Finset.sum_congr rfl fun y _ => by rw [dite_eq_left (Finset.mem_powersetCard.mp hB).2]

end ChangingBlocks
