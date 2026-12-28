module

public import FiniteMath.ChangingBlocks.Bound
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option linter.unusedSectionVars false
@[expose] public section

/-! # A coordinate with a minimal polynomial of large degree -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks
namespace Algebras

variable {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The largest ideal on which the functional is zero. -/
def rad (L : A →ₗ[ℝ] ℝ) : Ideal A where
  carrier := {a | ∀ y, L (a * y) = 0}
  zero_mem' := fun y => by rw [zero_mul, map_zero]
  add_mem' := fun {a c} ha hc y => by rw [add_mul, map_add, ha, hc, add_zero]
  smul_mem' := fun c a ha y => by
    rw [smul_eq_mul, mul_comm c a, mul_assoc]; exact ha _

theorem rad_zero {L : A →ₗ[ℝ] ℝ} {a : A} (ha : a ∈ rad L) : L a = 0 := by
  have := ha 1; rwa [mul_one] at this

/-- The hypotheses on a functional, for the coordinates in T, up to the ideal rad L. -/
structure Good (b : ℕ) (x : ι → A) (T : Finset ι) (L : A →ₗ[ℝ] ℝ) : Prop where
  gen : ∀ a, ∃ s ∈ Algebra.adjoin ℝ (x '' T), a - s ∈ rad L
  sum : ∃ c : ℝ, ∑ i ∈ T, x i - algebraMap ℝ A c ∈ rad L
  vis : ∀ B ⊆ T, B.card = b → ∀ a ∈ Algebra.adjoin ℝ (x '' (T \ B : Finset ι)), L a = 0
  nz : L ≠ 0

/-- A product of powers. -/
def pw (x : ι → A) (a : ι → ℕ) : A := ∏ i, x i ^ a i

theorem pw_add (x : ι → A) (a c : ι → ℕ) : pw x (a + c) = pw x a * pw x c := by
  unfold pw
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]

theorem pw_single (x : ι → A) (j : ι) (k : ℕ) : pw x (Pi.single j k) = x j ^ k := by
  unfold pw
  rw [Finset.prod_eq_single j (fun i _ ne => by rw [Pi.single_eq_of_ne ne, pow_zero])
    fun h => absurd (mem_univ j) h, Pi.single_eq_same]

theorem pw_mem (x : ι → A) {T : Finset ι} {a : ι → ℕ} (h : ∀ i ∉ T, a i = 0) :
    pw x a ∈ Algebra.adjoin ℝ (x '' T) := by
  refine Subalgebra.prod_mem _ fun i _ => ?_
  by_cases hi : i ∈ T
  · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem x (Finset.mem_coe.mpr hi))) _
  · rw [h i hi, pow_zero]; exact Subalgebra.one_mem _

/-- A functional that is zero on the monomials is zero on the algebra. -/
theorem zero_adjoin (x : ι → A) (T : Finset ι) (L : A →ₗ[ℝ] ℝ)
    (h : ∀ a : ι → ℕ, (∀ i ∉ T, a i = 0) → L (pw x a) = 0) {s : A}
    (hs : s ∈ Algebra.adjoin ℝ (x '' T)) : L s = 0 := by
  have key : ∀ s ∈ Algebra.adjoin ℝ (x '' T),
      s ∈ Submodule.span ℝ {y | ∃ a : ι → ℕ, (∀ i ∉ T, a i = 0) ∧ y = pw x a} := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      refine Submodule.subset_span ⟨Pi.single i 1, fun j hj => ?_, by rw [pw_single, pow_one]⟩
      exact Pi.single_eq_of_ne (fun e : j = i => hj (by rw [e]; exact hi)) _
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, fun _ _ => rfl, by simp [pw]⟩)
    | add y z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | mul y z _ _ h1 h2 =>
      have : Submodule.span ℝ {y | ∃ a : ι → ℕ, (∀ i ∉ T, a i = 0) ∧ y = pw x a} *
          Submodule.span ℝ {y | ∃ a : ι → ℕ, (∀ i ∉ T, a i = 0) ∧ y = pw x a} ≤
          Submodule.span ℝ {y | ∃ a : ι → ℕ, (∀ i ∉ T, a i = 0) ∧ y = pw x a} := by
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨a + c, fun i hi => ?_, (pw_add x a c).symm⟩
        rw [Pi.add_apply, ha i hi, hc i hi]
      exact this (Submodule.mul_mem_mul h1 h2)
  have := key s hs
  have le : Submodule.span ℝ {y | ∃ a : ι → ℕ, (∀ i ∉ T, a i = 0) ∧ y = pw x a} ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact le this

/-- Sum of squares. -/
def sqs (a : ι → ℕ) : ℕ := ∑ i, a i ^ 2

/-- If for each coordinate a monic polynomial of small degree vanishes modulo the ideal, the
functional is zero. -/
theorem exists_large {b : ℕ} (hb : 2 ≤ b) {x : ι → A} {T : Finset ι} {L : A →ₗ[ℝ] ℝ}
    (hL : Good b x T L) (hT : b ≤ T.card) (f : ι → Polynomial ℝ) (mon : ∀ i, (f i).Monic)
    (hf : ∀ i, Polynomial.aeval (x i) (f i) ∈ rad L) :
    ∃ i ∈ T, T.card ≤ (b-1) * (f i).natDegree := by
  by_contra no
  push Not at no
  refine hL.nz (LinearMap.ext fun a => ?_)
  obtain ⟨s, hs, js⟩ := hL.gen a
  have split : L a = L s := by
    have := rad_zero js; rw [map_sub] at this; exact sub_eq_zero.mp this
  rw [split, LinearMap.zero_apply]
  refine zero_adjoin x T L ?_ hs
  -- induction on the degree, and downwards on the sum of squares
  have main : ∀ D N : ℕ, ∀ a : ι → ℕ, (∀ i ∉ T, a i = 0) → ∑ i, a i = D → D^2 ≤ N + sqs a →
      L (pw x a) = 0 := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ihD =>
    have low : ∀ a : ι → ℕ, (∀ i ∉ T, a i = 0) → ∑ i, a i < D → L (pw x a) = 0 := fun a ha lt =>
      ihD _ lt ((∑ i, a i)^2) a ha rfl (Nat.le_add_right _ _)
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
    intro a ha sa hN
    by_cases big : ∃ i ∈ T, (f i).natDegree ≤ a i
    · obtain ⟨i, hi, le⟩ := big
      set r := (f i).natDegree with hr
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + Pi.single i r := ⟨a - Pi.single i r, by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        split_ifs with k
        · subst k; omega
        · omega⟩
      have ha' : ∀ j ∉ T, a' j = 0 := fun j hj => by
        have := ha j hj; simp only [Pi.add_apply] at this; omega
      simp only [Pi.add_apply, Finset.sum_add_distrib] at sa
      have ss : ∀ k, ∑ j, (Pi.single i k : ι → ℕ) j = k := fun k => by simp [Pi.single_apply]
      rw [ss] at sa
      have e : x i ^ r = Polynomial.aeval (x i) (f i) -
          ∑ k ∈ range r, (f i).coeff k • x i ^ k := by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hr,
          show (f i).coeff r = 1 from (mon i), one_smul]
        abel
      rw [pw_add, pw_single, e, mul_sub, map_sub, mul_comm (pw x a') (Polynomial.aeval _ _), hf i,
        zero_sub, neg_eq_zero, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [mul_smul_comm, map_smul, ← pw_single, ← pw_add, low, smul_zero]
      · intro j hj
        rw [Pi.add_apply, ha' j hj, Pi.single_eq_of_ne fun e : j = i => hj (by rw [e]; exact hi), add_zero]
      · simp only [Pi.add_apply, Finset.sum_add_distrib, ss]
        have := Finset.mem_range.mp hk
        omega
    · push Not at big
      -- some value occurs b times
      obtain ⟨k, hk⟩ : ∃ k, b - 1 < (T.filter fun i => a i = k).card := by
        obtain ⟨i, hi, top⟩ := T.exists_max_image (fun i => (f i).natDegree)
          (Finset.card_pos.mp (by omega))
        obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (s := T) (t := range (f i).natDegree) (f := a) (n := b-1)
          (fun j hj => Finset.mem_range.mpr (lt_of_lt_of_le (big j hj) (top j hj)))
          (by rw [card_range, mul_comm]; exact no i hi)
        exact ⟨k, hk⟩
      obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq
        (show b ≤ (T.filter fun i => a i = k).card by omega)
      have BT : B ⊆ T := hB.trans (Finset.filter_subset _ _)
      have val : ∀ i ∈ B, a i = k := fun i hi => (Finset.mem_filter.mp (hB hi)).2
      let o : ι → ℕ := fun i => if i ∈ B then 0 else a i
      obtain ⟨c, hc⟩ := hL.sum
      set s0 : A := algebraMap ℝ A c - ∑ i ∈ T \ B, x i with hs0
      have hS : ∑ i ∈ B, x i - s0 ∈ rad L := by
        have : ∑ i ∈ B, x i - s0 = ∑ i ∈ T, x i - algebraMap ℝ A c := by
          rw [hs0, ← Finset.sum_sdiff BT]; ring
        rw [this]; exact hc
      have o0 : ∀ i ∉ T \ B, o i = 0 := fun i hi => by
        by_cases h : i ∈ B
        · simp only [o, ite_eq_left h]
        · simp only [o, ite_eq_right h]
          exact ha i fun k => hi (Finset.mem_sdiff.mpr ⟨k, h⟩)
      have zero : L ((∑ i ∈ B, x i) ^ (b*k) * pw x o) = 0 := by
        have h1 : (∑ i ∈ B, x i) ^ (b*k) - s0 ^ (b*k) ∈ rad L :=
          Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) hS
        have h2 := h1 (pw x o)
        rw [sub_mul, map_sub, sub_eq_zero] at h2
        rw [h2]
        refine hL.vis B BT cB _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sub_mem _
          (Subalgebra.algebraMap_mem _ c) (Subalgebra.sum_mem _ fun i hi =>
            Algebra.subset_adjoin (Set.mem_image_of_mem x (Finset.mem_coe.mpr hi)))) _) (pw_mem x o0))
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul, map_sum] at zero
      let g : ι → ℕ := fun i => if i ∈ B then k else 0
      have go : a = g + o := by
        ext i
        by_cases h : i ∈ B
        · simp only [Pi.add_apply, g, o, ite_eq_left h, val i h, add_zero]
        · simp only [Pi.add_apply, g, o, ite_eq_right h, zero_add]
      have gm : g ∈ piAntidiag B (b*k) := by
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun i hi => ?_⟩
        · rw [Finset.sum_congr rfl fun i hi => (ite_eq_left hi : g i = k), Finset.sum_const, cB,
            smul_eq_mul]
        · by_contra h; exact hi (ite_eq_right h)
      have term : ∀ e ∈ piAntidiag B (b*k), L ((Nat.multinomial B e : A) * (∏ i ∈ B, x i ^ e i) * pw x o) =
          (Nat.multinomial B e : ℝ) * L (pw x (e + o)) := by
        intro e he
        have p : ∏ i ∈ B, x i ^ e i = pw x e := by
          unfold pw
          refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
          have : e i = 0 := by
            by_contra h; exact hi ((Finset.mem_piAntidiag.mp he).2 i h)
          rw [this, pow_zero]
        rw [p, mul_assoc, ← pw_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [Finset.sum_congr rfl term, Finset.sum_eq_single_of_mem g gm] at zero
      · rw [go]
        refine (mul_eq_zero.mp zero).resolve_left ?_
        exact_mod_cast (Nat.multinomial_pos _ _).ne'
      · intro e he ne
        obtain ⟨se, supp⟩ := Finset.mem_piAntidiag.mp he
        have eT : ∀ i ∉ T, (e + o) i = 0 := fun i hi => by
          have h1 : e i = 0 := by by_contra h; exact hi (BT (supp i h))
          have h2 : o i = 0 := o0 i fun h => hi (Finset.mem_sdiff.mp h).1
          rw [Pi.add_apply, h1, h2]
        have onB : ∀ (F : ℕ → ℕ), F 0 = 0 → ∀ e : ι → ℕ, (∀ i, e i ≠ 0 → i ∈ B) →
            ∑ i, F (e i) = ∑ i ∈ B, F (e i) := fun F F0 e he =>
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            have : e i = 0 := by by_contra h; exact hi (he i h)
            rw [this, F0]).symm
        have se' : ∑ i, (e + o) i = D := by
          have h1 := onB id rfl e supp
          have h2 := onB id rfl g fun i h => by by_contra k; exact h (ite_eq_right k)
          have h3 : ∑ i ∈ B, g i = b*k := (Finset.mem_piAntidiag.mp gm).1
          have h4 : ∑ i ∈ B, e i = b*k := se
          rw [go] at sa
          simp only [Pi.add_apply, Finset.sum_add_distrib, id] at sa h1 h2 ⊢
          omega
        have sq : sqs a < sqs (e + o) := by
          have sp : ∀ e : ι → ℕ, (∀ i, e i ≠ 0 → i ∈ B) → sqs (e + o) = ∑ i ∈ B, e i ^ 2 + sqs o := by
            intro e he
            unfold sqs
            rw [← onB (fun n => n^2) rfl e he, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : i ∈ B
            · have : o i = 0 := ite_eq_left h
              rw [Pi.add_apply, this]; ring
            · have : e i = 0 := by by_contra k; exact h (he i k)
              rw [Pi.add_apply, this]; ring
          rw [go, sp e supp, sp g fun i h => by by_contra k; exact h (ite_eq_right k)]
          refine Nat.add_lt_add_right ?_ _
          rw [Finset.sum_congr rfl fun i hi => (by rw [show g i = k from ite_eq_left hi] :
            g i ^ 2 = k^2), Finset.sum_const, cB, smul_eq_mul]
          -- the equal split has the least sum of squares
          obtain ⟨i, hi, ne⟩ : ∃ i ∈ B, e i ≠ k := by
            by_contra all
            push Not at all
            refine ne (funext fun i => ?_)
            by_cases h : i ∈ B
            · rw [all i h]; exact (ite_eq_left h).symm
            · have : e i = 0 := by by_contra k; exact h (supp i k)
              rw [this]; exact (ite_eq_right h).symm
          have pos : (0:ℤ) < ∑ i ∈ B, ((e i : ℤ) - k)^2 :=
            Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, by
              have : (e i : ℤ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
              positivity⟩
          have ex : ∑ i ∈ B, ((e i : ℤ) - k)^2 = ∑ i ∈ B, (e i : ℤ)^2 - 2 * k * ∑ i ∈ B, (e i : ℤ) +
              B.card * (k:ℤ)^2 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          have se2 : ∑ i ∈ B, (e i : ℤ) = b * k := by exact_mod_cast se
          rw [ex, se2, cB] at pos
          zify
          nlinarith
        have bound : sqs (e + o) ≤ D^2 := by
          rw [← se', _root_.sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [_root_.sq]
          exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := (e + o)) (fun _ _ => Nat.zero_le _)
            (mem_univ i))
        rw [ihN (D^2 - sqs (e+o)) (by omega) (e+o) eT se' (by omega), mul_zero]
  exact fun a ha => main _ _ a ha rfl (Nat.le_add_right _ _)

end Algebras
end ChangingBlocks
