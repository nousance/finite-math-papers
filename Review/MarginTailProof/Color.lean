module

public import Review.MarginTailProof.Odd

@[expose] public section

/-! # Passing from a partition of the admitted words to a fixed-phase tail -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginCost
open scoped Classical

variable {n d s h k m c J : ℕ} {M τ : ℝ}

def lifts (s d : ℕ) (v : Point n h) := cell (∅ : Finset (Point n (s + 1))) d v

/-- Crude lift bound. The one extra factor 2^(k+1) will be absorbed into the
constant in the growing moment. -/
lemma lifts_count (d : ℕ) (hk : h + (k + 1) = s + 1) (v : Point n h) :
    #(lifts s d v) ≤ (2 ^ (k + 1)) ^ (n + 1) := by
  have hs : h ≤ s + 1 := by omega
  let high (x : ZMod (2 ^ (s + 1))) : Fin (2 ^ (k + 1)) :=
    ⟨x.val / 2 ^ h, (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      rw [mul_comm, ← pow_add, hk]; exact x.val_lt)⟩
  let f : Point n (s + 1) → Option (Fin n) → Fin (2 ^ (k + 1)) := fun u i => high (u i)
  have sz : #(univ : Finset (Option (Fin n) → Fin (2 ^ (k + 1)))) =
      (2 ^ (k + 1)) ^ (n + 1) := by simp
  rw [← sz]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro a ha b hb e
  funext i
  have val (u : Point n (s + 1)) (hu : u ∈ lifts s d v) :
      (u i).val % 2 ^ h = (v i).val := by
    rw [← (mem_filter.1 hu).2]
    change _ = (ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ h)) (u i)).val
    conv_rhs => rw [← ZMod.natCast_zmod_val (u i), map_natCast, ZMod.val_natCast]
  have low := (val a ha).trans (val b hb).symm
  have hi : (a i).val / 2 ^ h = (b i).val / 2 ^ h := congrArg Fin.val (congrFun e i)
  apply ZMod.val_injective
  exact (Nat.mod_add_div _ (2 ^ h)).symm.trans
    ((congrArg₂ (· + ·) low (congrArg ((2 ^ h) * ·) hi)).trans (Nat.mod_add_div _ _))

/-- Lists containing more than m+J different words have no surviving signed odd term. -/
def NoOdd (d k m J : ℕ) (T : Finset (Word n)) : Prop :=
  ∀ x : Slots m → T, m + J < #(@image _ _ (fun _ _ => Classical.propDecidable _) x univ) →
      ∀ z : Slots m → OddIndex k,
    ∃ w : Lift n, Balanced d w ∧ test (fun i => x i) z w ≠ 0

def Split (d k m c J : ℕ) (v : Point n h) : Prop :=
  ∃ A : Fin c → Finset (Word n), (↑(univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint A ∧
    univ.biUnion A = words d v ∧ ∀ i, NoOdd d k m J (A i)

def amount (n m J k c : ℕ) (M : ℝ) : ℝ :=
  (c : ℝ) ^ (2 * m + 1) * (2 ^ (2 * m) * ((2 * M) ^ (m + J) *
    (n : ℝ) ^ (m - J)) * (((2 : ℝ) ^ k) ^ (2 * m) * (2 ^ (k + 1)) ^ (n + 1)))

def classSum (k : ℕ) (T : Finset (Word n)) (y : Fin n → MarginCost.T) (u : Point n s) : ℂ :=
  ∑ x ∈ T, amplitude k u y x

lemma one_color (hk : h + (k + 1) = s + 1) (v : Point n h) (T : Finset (Word n))
    (hT : (#T : ℝ) ≤ 2 * M) (hm : 2 * m ≤ n) (hj : J ≤ m)
    (no : NoOdd d k m J T) (y : Fin n → MarginCost.T) :
    ∑ u ∈ lifts s d v, ‖classSum k T y u‖ ^ (2 * m) ≤
      2 ^ (2 * m) * ((2 * M) ^ (m + J) * (n : ℝ) ^ (m - J)) *
        (((2 : ℝ) ^ k) ^ (2 * m) * (2 ^ (k + 1)) ^ (n + 1)) := by
  let word : T → Word n := Subtype.val
  let f : Point n (s + 1) → T → OddIndex k → ℂ := summand word y
  have cancel : ∀ x : Slots m → T, m + J < #(@image _ _ (fun _ _ => Classical.propDecidable _) x univ) →
      ∀ z : Slots m → OddIndex k,
      ∑ u ∈ lifts s d v, term f x z u = 0 := by
    intro x lx z
    obtain ⟨w, hw, ne⟩ := no x lx z
    exact Tail.orthogonal word y hk v x z w hw ne
  have step := growing_moment (lifts s d v) f (summand_norm word y)
    (by omega : m + J ≤ 2 * m) cancel
  have eq (u : Point n (s + 1)) : classSum k T y u = ∑ a, ∑ b, f u a b :=
    (sum_coe_sort T (amplitude k u y)).symm
  simp_rw [eq]
  refine step.trans ?_
  rw [Fintype.card_coe, show 2 * m - (m + J) = m - J by omega, Fintype.card_fin]
  have a : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
  have b : (#(lifts s d v) : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (n + 1) := by
    exact_mod_cast lifts_count d hk v
  have e : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
  rw [e]
  have m0 := (Nat.cast_nonneg _).trans hT
  gcongr

lemma sum_norm_power (c j : ℕ) (f : Fin c → ℂ) (hc : 0 < c) :
    ‖∑ i, f i‖ ^ j ≤ (c : ℝ) ^ j * ∑ i, ‖f i‖ ^ j := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖f i‖) ⟨⟨0, hc⟩, mem_univ _⟩
  have mx : ‖∑ i, f i‖ ≤ c * ‖f i‖ := by
    refine (norm_sum_le _ _).trans ?_
    simpa [nsmul_eq_mul] using (sum_le_card_nsmul univ (fun i => ‖f i‖) _ hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) mx j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ‖f i‖ ^ j)
    (fun _ _ => by positivity) (mem_univ _)) (by positivity)

/-- A finite fixed-phase estimate before choosing the length of the moment. -/
theorem split_bound (hk : h + (k + 1) = s + 1) (dn : d ≤ n) (v : Point n h)
    (hc : 0 < c) (hm : 2 * m ≤ n) (hj : J ≤ m)
    (mass : height d v 0 ≤ 2) (split : Split d k m c J v)
    (hM : M = n.choose d / (2 : ℝ) ^ h) (hτ : 0 ≤ τ) (y : Fin n → MarginCost.T) :
    (#(largeOdd (lifts s d v) d τ y) : ℝ) * (M * τ) ^ (2 * m) ≤ amount n m J k c M := by
  obtain ⟨A, dis, cover, no⟩ := split
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  have m0 : 0 < M := by rw [hM]; positivity
  have size : (#(words d v) : ℝ) ≤ 2 * M := by
    rw [height_at_zero, div_le_iff₀ b0] at mass
    rw [hM, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mass
  have bd (i : Fin c) : (#(A i) : ℝ) ≤ 2 * M := by
    refine le_trans (Nat.cast_le.2 (card_le_card ?_)) size
    rw [← cover]
    exact fun _ hx => mem_biUnion.2 ⟨i, mem_univ _, hx⟩
  let S := lifts s d v
  have localBound (u : Point n (s + 1)) (hu : u ∈ largeOdd S d τ y) :
      M * τ ≤ ‖∑ i, classSum k (A i) y u‖ := by
    have cutEq : cut h u = v := (mem_filter.1 (mem_filter.1 hu).1).2
    have a := odd_identity u d hk y dn
    rw [cutEq, ← cover, sum_biUnion dis, ← hM] at a
    exact (mul_le_mul_of_nonneg_left (mem_filter.1 hu).2.le m0.le).trans a.ge
  rw [← nsmul_eq_mul, ← sum_const]
  calc _ ≤ ∑ u ∈ largeOdd S d τ y, ‖∑ i, classSum k (A i) y u‖ ^ (2 * m) :=
          sum_le_sum fun u hu => pow_le_pow_left₀ (by positivity) (localBound u hu) _
    _ ≤ ∑ u ∈ S, ‖∑ i, classSum k (A i) y u‖ ^ (2 * m) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ ∑ u ∈ S, (c : ℝ) ^ (2 * m) * ∑ i, ‖classSum k (A i) y u‖ ^ (2 * m) :=
          sum_le_sum fun u _ => sum_norm_power c _ _ hc
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      have z := sum_le_sum (s := univ) fun i _ => one_color hk v (A i) (bd i) hm hj (no i) y
      refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (c : ℝ) ^ (2 * m))).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, amount, pow_succ]
      ring

end MarginPoly.Tail
