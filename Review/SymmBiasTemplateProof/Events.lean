module

public import Review.SymmBiasProof.Expose
public import Review.SymmBiasTemplateProof.Costs

@[expose] public section

/-! # Probability and rank of the two dense templates -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Matrix
open scoped Classical

/-- Vertices `a, a+1, …` in turn to the `h` parts. -/
def part (a h i : ℕ) : ℕ := (i - a) % h

/-- The first template: the first `a` vertices are joined to all others. -/
def twEvent (n a h : ℕ) (ω : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i < j → a ≤ (j:ℕ) →
    ω i j = decide ((i:ℕ) < a ∨ part a h i ≠ part a h j)

/-- The second template: the edges at the first `a` vertices are free. -/
def indEvent (n a h : ℕ) (ω : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i < j → a ≤ (i:ℕ) → ω i j = decide (part a h i ≠ part a h j)

/-- Number of `i < m` congruent to `m`. -/
theorem count_mod (h : ℕ) (hh : 1 ≤ h) (m : ℕ) :
    ((range m).filter fun i => i % h = m % h).card = m / h := by
  have e : ((range m).filter fun i => i % h = m % h) =
      (range (m/h)).image fun q => m % h + h*q := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    have dm := Nat.div_add_mod m h
    constructor
    · rintro ⟨h1, h2⟩
      have di := Nat.div_add_mod i h
      refine ⟨i/h, ?_, by omega⟩
      by_contra hcon
      have := Nat.mul_le_mul_left h (not_lt.1 hcon)
      omega
    · rintro ⟨q, h1, rfl⟩
      have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at this
      exact ⟨by omega, by simp⟩
  rw [e, card_image_of_injective _ fun q q' h' => Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel h'),
    card_range]

/-- Pairs of equal class. -/
def same (h m : ℕ) : ℕ := ∑ j ∈ range m, ((range j).filter fun i => i % h = j % h).card

theorem same_eq (h : ℕ) (hh : 1 ≤ h) (m : ℕ) : (same h m : ℝ) = missing m h := by
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  induction m with
  | zero => simp [same, missing]
  | succ m ih =>
    have e : same h (m+1) = same h m + m/h := by
      rw [same, sum_range_succ, count_mod h hh]; rfl
    rw [e, Nat.cast_add, ih]
    have dm : (m:ℝ) = h*((m/h : ℕ):ℝ) + ((m%h : ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod m h).symm
    unfold missing
    have hr := Nat.mod_lt m hh
    by_cases hc : m%h + 1 = h
    · have e1 : (m+1)%h = 0 := by
        rw [Nat.add_mod]
        rcases Nat.lt_or_ge 1 h with h1 | h1
        · rw [Nat.mod_eq_of_lt h1, hc, Nat.mod_self]
        · obtain rfl : h = 1 := by omega
          simp [Nat.mod_one]
      have e2 : ((m%h : ℕ):ℝ) = h - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast hc
      rw [e2] at dm
      rw [e1, e2]
      push_cast
      rw [dm]; field_simp; ring
    · have e1 : (m+1)%h = m%h + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h), Nat.mod_eq_of_lt (by omega)]
      rw [e1]
      push_cast
      rw [dm]; field_simp; ring

/-- Rank at most the number of distinct rows. -/
theorem rank_le_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℕ) (h : ℕ)
    (hf : ∀ i, f i < h) (hA : ∀ i i', f i = f i' → A i = A i') : A.rank ≤ h := by
  let S : Matrix (Fin n) (Fin h) ℝ := Matrix.of fun i k => if f i = k then 1 else 0
  let T : Matrix (Fin h) (Fin n) ℝ := Matrix.of fun k j =>
    if hk : ∃ i, f i = k then A hk.choose j else 0
  have : A = S * T := by
    ext i j
    rw [Matrix.mul_apply, sum_eq_single ⟨f i, hf i⟩]
    · have hk : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [S, T, of_apply, if_true, one_mul]
      rw [dif_pos hk, hA _ _ hk.choose_spec]
    · intro k _ hk
      simp only [S, of_apply]
      rw [ite_eq_right (fun e => hk (Fin.ext e.symm)), zero_mul]
    · intro hk; exact absurd (mem_univ _) hk
  rw [this]
  exact (rank_mul_le_left _ _).trans (by simpa using S.rank_le_width)

theorem tw_rank {n a h : ℕ} (hh : 1 ≤ h) {ω : Fin n → Fin n → Bool} (hω : twEvent n a h ω) :
    (hollow ω).rank ≤ a + h := by
  refine rank_le_rows _ (fun i => if (i:ℕ) < a then i else a + part a h i) (a+h) (fun i => ?_) ?_
  · have := Nat.mod_lt (i-a:ℕ) hh
    simp only [part]; split <;> omega
  · intro i i' e
    by_cases hi : (i:ℕ) < a <;> by_cases hi' : (i':ℕ) < a <;> simp only [hi, hi', if_true, if_false] at e
    · rw [Fin.ext e]
    · omega
    · omega
    · have e' : part a h i = part a h i' := by omega
      funext j
      have key : ∀ k : Fin n, ¬ (k:ℕ) < a → hollow ω k j =
          if (j:ℕ) < a ∨ part a h k ≠ part a h j then 1 else 0 := by
        intro k hk
        simp only [hollow, of_apply]
        rcases lt_trichotomy k j with hkj | rfl | hkj
        · have hj : a ≤ (j:ℕ) := by have : (k:ℕ) < j := hkj; omega
          rw [hω k j hkj hj]
          simp [hkj, hkj.not_gt, hk, not_lt.2 hj]
        · simp [hk]
        · rw [hω j k hkj (by omega)]
          simp [hkj, hkj.not_gt, ne_comm]
      rw [key i hi, key i' hi', e']

theorem ind_rank {n a h : ℕ} (hh : 1 ≤ h) {ω : Fin n → Fin n → Bool} (hω : indEvent n a h ω) :
    (hollow ω).rank ≤ 2*a + h := by
  let R : Finset (Fin n) := univ.filter fun i => (i:ℕ) < a
  have hR : R.card ≤ a := by
    calc R.card ≤ (range a).card := card_le_card_of_injOn (fun i => (i:ℕ))
          (fun i hi => mem_coe.2 (mem_range.2 (mem_filter.1 hi).2)) (fun i _ j _ e => Fin.ext e)
      _ = a := card_range a
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if part a h i ≠ part a h j then 1 else 0
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (i:ℕ) < a then hollow ω i j - C i j else 0
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if (i:ℕ) < a then 0 else if (j:ℕ) < a then hollow ω i j - C i j else 0
  have e : hollow ω = X + Y + C := by
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply]
    by_cases hi : (i:ℕ) < a
    · simp [X, Y, hi]
    · by_cases hj : (j:ℕ) < a
      · simp [X, Y, hi, hj]
      · simp only [X, Y, C, of_apply, hi, hj, if_false, zero_add, hollow]
        rcases lt_trichotomy i j with hij | rfl | hij
        · rw [hω i j hij (by omega)]; simp [hij, hij.not_gt]
        · simp
        · rw [hω j i hij (by omega)]; simp [hij, hij.not_gt, ne_comm]
  have rX : X.rank ≤ a := (rank_le_card_of_support_subset X R fun i hi => by
    by_contra hn
    refine hi (funext fun j => ?_)
    exact ite_eq_right fun h' => hn (mem_coe.2 (mem_filter.2 ⟨mem_univ _, h'⟩))).trans hR
  have rY : Y.rank ≤ a := by
    rw [← rank_transpose]
    refine (rank_le_card_of_support_subset Yᵀ R fun j hj => ?_).trans hR
    by_contra hn
    refine hj (funext fun i => ?_)
    have hj' : ¬ (j:ℕ) < a := fun h' => hn (mem_coe.2 (mem_filter.2 ⟨mem_univ _, h'⟩))
    change Y i j = 0
    simp [Y, hj']
  have rC : C.rank ≤ h := rank_le_rows C (fun i => part a h i) h
    (fun i => Nat.mod_lt _ hh) (fun i i' e => by funext j; simp only [C, of_apply, e])
  have add : ∀ U V : Matrix (Fin n) (Fin n) ℝ, (U+V).rank ≤ U.rank + V.rank := by
    intro U V
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin U, ← finrank_range_mulVecLin V,
      mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [e]
  have := (add (X+Y) C)
  have := add X Y
  omega

end FiniteMath.SymmBias
