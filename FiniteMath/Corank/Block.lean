module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous hits in a random block

Section 2 of the dyadic argument. For a uniform permutation σ, count how
many positions of T land in a prescribed set S. Swapping the image of
one new position gives the probability bound for missing S on all of U.
Summing over U ⊆ T controls the moment of two to the number of misses.
-/

noncomputable section
namespace Block
open Finset Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Permutations missing S on every position in U. -/
def misses (U S : Finset α) : Finset (Perm α) :=
  univ.filter fun σ => ∀ i ∈ U, σ i ∉ S

theorem mem_misses {U S : Finset α} {σ : Perm α} :
    σ ∈ misses U S ↔ ∀ i ∈ U, σ i ∉ S := by
  simp [misses]

/-- Exchange σ a with the additional label y. -/
private def exchange (a : α) (p : Perm α × α) : Perm α × α :=
  (p.1.trans (swap (p.1 a) p.2), p.1 a)

omit [Fintype α] in
private theorem involutive_exchange (a : α) : Function.Involutive (exchange a) := by
  rintro ⟨σ, y⟩
  simp only [exchange, trans_apply, swap_apply_left, trans_assoc]
  rw [swap_comm y, swap_swap, trans_refl]

/-- A new prescribed miss costs at most the fraction outside S.
The injection keeps all previous misses, even if their images change. -/
theorem misses_insert {a : α} {U : Finset α} (ha : a ∉ U) (S : Finset α) :
    #(misses (insert a U) S) * Fintype.card α ≤ #(misses U S) * #Sᶜ := by
  rw [← card_univ, ← card_product, ← card_product]
  apply card_le_card_of_injOn (exchange a) _ (involutive_exchange a).injective.injOn
  rintro ⟨σ, y⟩ h
  have hm := mem_misses.mp (mem_product.mp h).1
  have hs : σ a ∉ S := hm a (mem_insert_self _ _)
  refine mem_product.mpr ⟨mem_misses.mpr ?_, mem_compl.mpr hs⟩
  intro i hi
  change swap (σ a) y (σ i) ∉ S
  by_cases hy : σ i = y
  · rw [hy, swap_apply_right]
    exact hs
  · have hia : σ i ≠ σ a := σ.injective.ne (by rintro rfl; contradiction)
    rw [swap_apply_of_ne_of_ne hia hy]
    exact hm i (mem_insert_of_mem hi)

/-- Sampling without replacement only reduces the prescribed-miss bound. -/
theorem misses_bound (U S : Finset α) {τ : ℝ} (ht : τ ≤ 2)
    (hd : τ / 2 * Fintype.card α ≤ (#S : ℝ)) :
    (#(misses U S) : ℝ) ≤ (1 - τ / 2) ^ #U * Fintype.card (Perm α) := by
  induction U using Finset.induction_on with
  | empty => simp [misses]
  | @insert a U ha ih =>
    have hn : (0 : ℝ) < Fintype.card α :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
    have hc : (#Sᶜ : ℝ) ≤ (1 - τ / 2) * Fintype.card α := by
      rw [card_compl, Nat.cast_sub (card_le_univ S)]
      linarith
    have h := (Nat.cast_le (α := ℝ)).mpr (misses_insert ha S)
    rw [Nat.cast_mul, Nat.cast_mul] at h
    apply (mul_le_mul_iff_left₀ hn).mp
    refine h.trans ((mul_le_mul ih hc (Nat.cast_nonneg _) ?_).trans (le_of_eq ?_))
    · exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    · rw [card_insert_of_notMem ha, pow_succ]
      ring

def hits (T S : Finset α) (σ : Perm α) : ℕ := #{i ∈ T | σ i ∈ S}

def missed (T S : Finset α) (σ : Perm α) : Finset α := T.filter fun i => σ i ∉ S

omit [Fintype α] in
theorem hits_add_missed (T S : Finset α) (σ : Perm α) :
    hits T S σ + #(missed T S σ) = #T :=
  card_filter_add_card_filter_not (fun i => σ i ∈ S)

private theorem missed_powerset (T S : Finset α) (σ : Perm α) :
    (missed T S σ).powerset = T.powerset.filter fun U => σ ∈ misses U S := by
  ext U
  rw [mem_powerset, mem_filter, mem_powerset, mem_misses]
  exact ⟨fun h => ⟨fun _ hi => (mem_filter.mp (h hi)).1,
    fun _ hi => (mem_filter.mp (h hi)).2⟩,
    fun h _ hi => mem_filter.mpr ⟨h.1 hi, h.2 _ hi⟩⟩

/-- Count pairs of a permutation and a subset of its missed positions. -/
theorem moment_identity (T S : Finset α) :
    ∑ σ : Perm α, (2 : ℝ) ^ #(missed T S σ) =
      ∑ U ∈ T.powerset, (#(misses U S) : ℝ) := by
  have h (σ : Perm α) :
      (2 : ℝ) ^ #(missed T S σ) = ∑ U ∈ T.powerset, if σ ∈ misses U S then 1 else 0 := by
    rw [sum_boole, ← missed_powerset, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem moment_bound (T S : Finset α) {τ : ℝ} (ht : τ ≤ 2)
    (hd : τ / 2 * Fintype.card α ≤ (#S : ℝ)) :
    ∑ σ : Perm α, (2 : ℝ) ^ #(missed T S σ) ≤
      (2 - τ / 2) ^ #T * Fintype.card (Perm α) := by
  rw [moment_identity]
  apply (sum_le_sum fun U _ => misses_bound U S ht hd).trans
  rw [← sum_mul]
  have h := sum_pow_mul_eq_add_pow (1 - τ / 2) 1 T
  simp only [one_pow, mul_one, show 1 - τ / 2 + 1 = 2 - τ / 2 by ring] at h
  rw [h]

private theorem pow_two_le_exp (j : ℕ) : (2 : ℝ) ^ j ≤ Real.exp j := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_natCast_mul, mul_one] using pow_le_pow_left₀ zero_le_two h j

private theorem decay (m : ℕ) {τ : ℝ} (ht : τ ≤ 2) :
    Real.exp (τ / 4 * m) * (2 - τ / 2) ^ m ≤ 2 ^ m := by
  have h : 2 - τ / 2 ≤ 2 * Real.exp (-(τ / 4)) := by
    linarith [Real.add_one_le_exp (-(τ / 4))]
  rw [mul_comm (τ / 4), Real.exp_natCast_mul, ← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The bad event for one target. -/
def few (T S : Finset α) (τ : ℝ) : Finset (Perm α) :=
  univ.filter fun σ => (hits T S σ : ℝ) < τ / 8 * #T

theorem mem_few {T S : Finset α} {τ : ℝ} {σ : Perm α} :
    σ ∈ few T S τ ↔ (hits T S σ : ℝ) < τ / 8 * #T := by
  simp [few]

/-- If k+1 ≤ τm/8 then one target of density at least τ/2 has failure
probability at most 2^(-(k+1)). -/
theorem few_bound (T S : Finset α) {τ : ℝ} {k : ℕ} (ht : τ ≤ 2)
    (hd : τ / 2 * Fintype.card α ≤ (#S : ℝ)) (hk : (k : ℝ) + 1 ≤ τ / 8 * #T) :
    2 ^ (k + 1) * #(few T S τ) ≤ Fintype.card (Perm α) := by
  have hi (σ : Perm α) (hσ : σ ∈ few T S τ) :
      (2 : ℝ) ^ (k + 1) * 2 ^ #T ≤ Real.exp (τ / 4 * #T) * 2 ^ #(missed T S σ) := by
    have h : ((k + 1 + hits T S σ : ℕ) : ℝ) ≤ τ / 4 * #T := by
      push_cast
      linarith [mem_few.mp hσ]
    rw [← hits_add_missed T S σ, pow_add 2 (hits T S σ), ← mul_assoc, ← pow_add,
      hits_add_missed T S σ]
    exact mul_le_mul_of_nonneg_right
      ((pow_two_le_exp _).trans (Real.exp_le_exp.mpr h)) (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 ^ #T)).mp
  calc
    (2 : ℝ) ^ (k + 1) * #(few T S τ) * 2 ^ #T
        = ∑ _σ ∈ few T S τ, (2 : ℝ) ^ (k + 1) * 2 ^ #T := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ σ ∈ few T S τ, Real.exp (τ / 4 * #T) * 2 ^ #(missed T S σ) := sum_le_sum hi
    _ ≤ ∑ σ : Perm α, Real.exp (τ / 4 * #T) * 2 ^ #(missed T S σ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ Real.exp (τ / 4 * #T) * ((2 - τ / 2) ^ #T * Fintype.card (Perm α)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment_bound T S ht hd) (Real.exp_pos _).le
    _ ≤ Fintype.card (Perm α) * (2 : ℝ) ^ #T := by
      rw [← mul_assoc, mul_comm (Fintype.card (Perm α) : ℝ)]
      exact mul_le_mul_of_nonneg_right (decay #T ht) (Nat.cast_nonneg _)

/-- A permutation is good if every target has enough hits in the block. -/
def good (T : Finset α) (F : Finset (Finset α)) (τ : ℝ) : Finset (Perm α) :=
  univ.filter fun σ => ∀ S ∈ F, τ / 8 * #T ≤ (hits T S σ : ℝ)

theorem mem_good {T : Finset α} {F : Finset (Finset α)} {τ : ℝ} {σ : Perm α} :
    σ ∈ good T F τ ↔ ∀ S ∈ F, τ / 8 * #T ≤ (hits T S σ : ℝ) := by
  simp [good]

/-- At least half the permutations simultaneously hit every target.
The positions T can be any fixed block and the family can be empty. -/
theorem at_least_half (T : Finset α) (F : Finset (Finset α)) {τ : ℝ} {k : ℕ}
    (ht : τ ≤ 2) (hF : #F ≤ 2 ^ k)
    (hd : ∀ S ∈ F, τ / 2 * Fintype.card α ≤ (#S : ℝ)) (hk : (k : ℝ) + 1 ≤ τ / 8 * #T) :
    Fintype.card (Perm α) ≤ 2 * #(good T F τ) := by
  classical
  have hc : (good T F τ)ᶜ = F.biUnion (fun S => few T S τ) := by
    ext σ
    simp only [mem_compl, mem_good, mem_biUnion, mem_few, not_forall, not_le, exists_prop]
  have hf : 2 * #(good T F τ)ᶜ ≤ Fintype.card (Perm α) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2 ^ k)).mp
    rw [← mul_assoc, ← pow_succ, hc]
    calc
      2 ^ (k + 1) * #(F.biUnion fun S => few T S τ)
          ≤ 2 ^ (k + 1) * ∑ S ∈ F, #(few T S τ) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ S ∈ F, 2 ^ (k + 1) * #(few T S τ) := mul_sum _ _ _
      _ ≤ ∑ _S ∈ F, Fintype.card (Perm α) :=
        sum_le_sum fun S hS => few_bound T S ht (hd S hS) hk
      _ ≤ 2 ^ k * Fintype.card (Perm α) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hF
  rw [card_compl] at hf
  omega

variable {N m k : ℕ} {τ : ℝ}

/-- The first m positions of a permutation of N labels. -/
def first (hm : m ≤ N) : Finset (Fin N) := univ.map (Fin.castLEEmb hm)

@[simp] theorem card_first (hm : m ≤ N) : #(first hm) = m := by
  simp [first]

theorem hits_first (hm : m ≤ N) (S : Finset (Fin N)) (σ : Perm (Fin N)) :
    hits (first hm) S σ = #{i : Fin m | σ (Fin.castLE hm i) ∈ S} := by
  rw [hits, first, filter_map, card_map]
  rfl

theorem mem_good_first (hm : m ≤ N) {F : Finset (Finset (Fin N))} {σ : Perm (Fin N)} :
    σ ∈ good (first hm) F τ ↔
      ∀ S ∈ F, τ / 8 * m ≤ (#{i : Fin m | σ (Fin.castLE hm i) ∈ S} : ℝ) := by
  simp only [mem_good, card_first, hits_first]

/-- The exact sufficient condition on the block length is k + 1 ≤ τm/8. -/
theorem half_first (hm : m ≤ N) (F : Finset (Finset (Fin N)))
    (ht : τ ≤ 2) (hF : #F ≤ 2 ^ k)
    (hd : ∀ S ∈ F, τ / 2 * N ≤ (#S : ℝ)) (hk : (k : ℝ) + 1 ≤ τ / 8 * m) :
    Fintype.card (Perm (Fin N)) ≤ 2 * #(good (first hm) F τ) :=
  at_least_half (first hm) F ht hF (by simpa using hd) (by simpa using hk)

/-- Separate sufficient thresholds for m and k/m, depending only on τ. -/
theorem half_large (hm : m ≤ N) (F : Finset (Finset (Fin N)))
    (ht₀ : 0 < τ) (ht : τ ≤ 2) (hF : #F ≤ 2 ^ k)
    (hd : ∀ S ∈ F, τ / 2 * N ≤ (#S : ℝ))
    (hl : 16 / τ ≤ (m : ℝ)) (hk : (k : ℝ) ≤ τ / 16 * m) :
    Fintype.card (Perm (Fin N)) ≤ 2 * #(good (first hm) F τ) := by
  apply half_first hm F ht hF hd
  linarith [(div_le_iff₀ ht₀).mp hl]

/-- Indexed families need no injectivity assumption on the target list. -/
theorem half_indexed {ι : Type*} (T : Finset α) (I : Finset ι) (S : ι → Finset α)
    (ht : τ ≤ 2) (hI : #I ≤ 2 ^ k)
    (hd : ∀ i ∈ I, τ / 2 * Fintype.card α ≤ (#(S i) : ℝ))
    (hk : (k : ℝ) + 1 ≤ τ / 8 * #T) :
    Fintype.card (Perm α) ≤
      2 * #{σ : Perm α | ∀ i ∈ I, τ / 8 * #T ≤ (hits T (S i) σ : ℝ)} := by
  have hd' : ∀ s ∈ I.image S, τ / 2 * Fintype.card α ≤ (#s : ℝ) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact hd i hi
  simpa [good] using at_least_half T (I.image S) ht (card_image_le.trans hI) hd' hk

section Averaging
variable {X Y : Type*} [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Double-count successful pairs. The events may also contain points outside E. -/
theorem averaging (E : Finset X) (event : Y → Finset X)
    (h : ∀ x ∈ E, Fintype.card Y ≤ 2 * #{y | x ∈ event y}) :
    ∃ y, #E ≤ 2 * #(event y) := by
  have hs : ∑ _y : Y, #E ≤ ∑ y : Y, 2 * #(event y) := by
    calc
      ∑ _y : Y, #E = ∑ _x ∈ E, Fintype.card Y := by simp [mul_comm]
      _ ≤ ∑ x ∈ E, 2 * #{y | x ∈ event y} := sum_le_sum h
      _ = ∑ y : Y, 2 * #{x ∈ E | x ∈ event y} := by
        simp only [card_filter, ← mul_sum]
        rw [sum_comm]
      _ ≤ ∑ y : Y, 2 * #(event y) := by
        apply sum_le_sum
        intro y _
        exact Nat.mul_le_mul_left _ (card_le_card fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨y, hy⟩

/-- For each eligible source point choose a family before sampling σ.
It suffices that success for that family implies membership in the event
for σ. The event may quantify over other possible witnesses. -/
theorem select (T : Finset α) (E : Finset X) (event : Perm α → Finset X)
    (ht : τ ≤ 2) (hk : (k : ℝ) + 1 ≤ τ / 8 * #T)
    (hchoose : ∀ x ∈ E, ∃ F : Finset (Finset α), #F ≤ 2 ^ k ∧
      (∀ S ∈ F, τ / 2 * Fintype.card α ≤ (#S : ℝ)) ∧
      ∀ σ ∈ good T F τ, x ∈ event σ) :
    ∃ σ, #E ≤ 2 * #(event σ) := by
  apply averaging
  intro x hx
  obtain ⟨F, hF, hd, hgood⟩ := hchoose x hx
  refine (at_least_half T F ht hF hd hk).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact fun σ hσ => mem_filter.mpr ⟨mem_univ _, hgood σ hσ⟩

/-- A uniform bound on the count for each fixed permutation loses only a factor two. -/
theorem fixed_bound (T : Finset α) (E : Finset X) (event : Perm α → Finset X)
    (ht : τ ≤ 2) (hk : (k : ℝ) + 1 ≤ τ / 8 * #T)
    (hchoose : ∀ x ∈ E, ∃ F : Finset (Finset α), #F ≤ 2 ^ k ∧
      (∀ S ∈ F, τ / 2 * Fintype.card α ≤ (#S : ℝ)) ∧
      ∀ σ ∈ good T F τ, x ∈ event σ)
    {B : ℝ} (hfixed : ∀ σ, (#(event σ) : ℝ) ≤ B) :
    (#E : ℝ) ≤ 2 * B := by
  obtain ⟨σ, hσ⟩ := select T E event ht hk hchoose
  have h := (Nat.cast_le (α := ℝ)).mpr hσ
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hfixed σ) zero_le_two)
end Averaging

end Block
