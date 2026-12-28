module

public import Review.MarginMatchProof.Rows

@[expose] public section

/-! # The overlap of independent uniform rows of a given weight -/

noncomputable section
namespace MarginMatch
open Finset
open scoped Classical

/-- The words of weight a. -/
def words (n a : ℕ) : Finset (Fin n → Bool) := {x | #{j | x j = true} = a}

lemma card_words (n a : ℕ) : #(words n a) = n.choose a := by
  rw [← MarginLowRank.card_rows n a]
  congr 1; ext x; simp [words, MarginPairs.ones]

/-- A centered bit. -/
def bit (p : ℝ) (b : Bool) : ℝ := (b.toNat : ℝ) - p

/-- The overlap of two words. -/
def lap {n : ℕ} (p : ℝ) (x y : Fin n → Bool) : ℝ := ∑ j, bit p (x j) * bit p (y j)

lemma lap_comm {n : ℕ} (p : ℝ) (x y : Fin n → Bool) : lap p x y = lap p y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma bit_sum {n a : ℕ} {p : ℝ} (ha : (a : ℝ) = p * n) {x : Fin n → Bool} (hx : x ∈ words n a) :
    ∑ j, bit p (x j) = 0 := by
  unfold bit
  rw [sum_sub_distrib, MarginPairs.real_ones (mem_filter.1 hx).2, ha]; simp [mul_comm]

lemma words_perm {n a : ℕ} (e : Equiv.Perm (Fin n)) (F : (Fin n → Bool) → ℝ) :
    ∑ x ∈ words n a, F (x ∘ e) = ∑ x ∈ words n a, F x := by
  refine sum_bij' (fun x _ => x ∘ e) (fun x _ => x ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.1 hx).2]
    exact card_equiv e fun j => by simp
  · intro x hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.1 hx).2]
    exact card_equiv e.symm fun j => by simp
  · intro x _; funext j; simp
  · intro x _; funext j; simp
  · intro x _; rfl

/-- The covariance of two places. -/
def cov (n a : ℕ) (p : ℝ) (i j : Fin n) : ℝ := ∑ x ∈ words n a, bit p (x i) * bit p (x j)

lemma cov_perm {n a : ℕ} (p : ℝ) (e : Equiv.Perm (Fin n)) (i j : Fin n) : cov n a p (e i) (e j) = cov n a p i j :=
  words_perm (a := a) e fun x => bit p (x i) * bit p (x j)

lemma cov_diag {n a : ℕ} (p : ℝ) (i j : Fin n) : cov n a p i i = cov n a p j j := by
  have := cov_perm (a := a) p (Equiv.swap i j) i i
  rw [Equiv.swap_apply_left] at this; exact this.symm

lemma cov_off {n a : ℕ} (p : ℝ) {i j k l : Fin n} (h : i ≠ j) (h' : k ≠ l) : cov n a p i j = cov n a p k l := by
  obtain ⟨e, e1, e2⟩ : ∃ e : Equiv.Perm (Fin n), e k = i ∧ e l = j := by
    refine ⟨(Equiv.swap k i).trans (Equiv.swap (Equiv.swap k i l) j), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ h]
      intro e
      have : Equiv.swap k i k = Equiv.swap k i l := by rw [Equiv.swap_apply_left]; exact e
      exact h' ((Equiv.swap k i).injective this)
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  rw [← e1, ← e2, cov_perm]

lemma bit_sq {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) : bit p b ^ 2 ≤ 1 := by
  cases b <;> simp only [bit, Bool.toNat_true, Bool.toNat_false] <;> push_cast <;> nlinarith

/-- The overlap with a fixed centered vector has second moment at most twice its square. -/
lemma second {n a : ℕ} {p : ℝ} (hn : 2 ≤ n) (p0 : 0 ≤ p) (p1 : p ≤ 1) (ha : (a : ℝ) = p * n)
    (v : Fin n → ℝ) (v0 : ∑ j, v j = 0) :
    ∑ x ∈ words n a, (∑ j, bit p (x j) * v j) ^ 2 ≤ 2 * n.choose a * ∑ j, v j ^ 2 := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨d, hd⟩ : ∃ d, d = cov n a p i₀ i₀ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = cov n a p i₀ i₁ := ⟨_, rfl⟩
  have val : ∀ i j, cov n a p i j = e + if i = j then d - e else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, hd, cov_diag p i i₀]; ring
    · rw [ite_eq_right h, he, add_zero]; exact cov_off p h ne
  have d0 : d ≤ n.choose a := by
    rw [hd, ← card_words, cov]
    refine (sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans (by simp)
    have := bit_sq p0 p1 (x i₀); rwa [sq] at this
  have d1 : 0 ≤ d := by rw [hd]; exact sum_nonneg fun x _ => mul_self_nonneg _
  have tot : d + (n - 1) * e = 0 := by
    have h : ∑ j, cov n a p i₀ j = 0 := by
      unfold cov; rw [sum_comm]
      refine sum_eq_zero fun x hx => ?_
      rw [← mul_sum, bit_sum ha hx, mul_zero]
    simp only [val] at h
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have e1 : -d ≤ e := by nlinarith
  have ex : ∑ x ∈ words n a, (∑ j, bit p (x j) * v j) ^ 2 = ∑ i, ∑ j, cov n a p i j * (v i * v j) := by
    have : ∀ x : Fin n → Bool, (∑ j, bit p (x j) * v j) ^ 2 =
        ∑ i, ∑ j, bit p (x i) * bit p (x j) * (v i * v j) := by
      intro x
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [cov, sum_mul]
  rw [ex]
  have : ∑ i, ∑ j, cov n a p i j * (v i * v j) = (d - e) * ∑ j, v j ^ 2 := by
    simp only [val, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [← mul_sum]
    have : ∑ i, ∑ j, e * (v i * v j) = e * ((∑ i, v i) * ∑ j, v j) := by
      rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    rw [this, v0]
    simp only [sq]; ring
  rw [this]
  gcongr
  linarith

lemma sum_sq_bit {n : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : Fin n → Bool) : ∑ j, bit p (x j) ^ 2 ≤ n := by
  refine (sum_le_card_nsmul _ _ 1 fun j _ => bit_sq p0 p1 _).trans ?_
  simp

/-- The lists of k words. -/
def lists (k n a : ℕ) : Finset (Fin k → Fin n → Bool) := Fintype.piFinset fun _ => words n a

lemma card_lists (k n a : ℕ) : #(lists k n a) = n.choose a ^ k := by
  unfold lists; rw [Fintype.card_piFinset]; simp [card_words]

/-- A sum over lists in which one word is averaged first. -/
lemma lists_split {k n a : ℕ} (i : Fin k) (F : (Fin k → Fin n → Bool) → ℝ) :
    ∑ z ∈ lists k n a, F z * n.choose a = ∑ z ∈ lists k n a, ∑ x ∈ words n a, F (Function.update z i x) := by
  have h : ∀ z ∈ lists k n a, F z * n.choose a = ∑ _x ∈ words n a, F z := by
    intro z _; rw [sum_const, card_words, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl h, ← sum_product', ← sum_product']
  refine sum_bij' (fun q _ => (Function.update q.1 i q.2, q.1 i)) (fun q _ => (Function.update q.1 i q.2, q.1 i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z, x⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 h
    have h1 := Fintype.mem_piFinset.1 h1
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, h1 i⟩
    by_cases e : j = i
    · subst e; simpa using h2
    · simpa [e] using h1 j
  · rintro ⟨z, x⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 h
    have h1 := Fintype.mem_piFinset.1 h1
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, h1 i⟩
    by_cases e : j = i
    · subst e; simpa using h2
    · simpa [e] using h1 j
  · rintro ⟨z, x⟩ _; simp
  · rintro ⟨z, x⟩ _; simp
  · rintro ⟨z, x⟩ _; simp

lemma lap_mean {k n a : ℕ} {p : ℝ} (hb : 0 < n.choose a) (ha : (a : ℝ) = p * n) (hn : 2 ≤ n)
    {i i' : Fin k} (h : i ≠ i') : ∑ z ∈ lists k n a, lap p (z i) (z i') = 0 := by
  have b0 : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have := lists_split (n := n) (a := a) i fun z => lap p (z i) (z i')
  rw [← sum_mul] at this
  have z0 : ∑ z ∈ lists k n a, ∑ x ∈ words n a, lap p (Function.update z i x i) (Function.update z i x i') = 0 := by
    refine sum_eq_zero fun z hz => ?_
    simp only [Function.update_self, Function.update_of_ne h.symm, lap]
    rw [sum_comm]
    -- the mean of every place is zero
    let i₀ : Fin n := ⟨0, by omega⟩
    have mean : ∀ j, ∑ x ∈ words n a, bit p (x j) = ∑ x ∈ words n a, bit p (x i₀) := by
      intro j
      have := words_perm (a := a) (Equiv.swap i₀ j) fun x => bit p (x i₀)
      simpa using this
    have zero : ∑ x ∈ words n a, bit p (x i₀) = 0 := by
      have h1 : ∑ j : Fin n, ∑ x ∈ words n a, bit p (x j) = 0 := by
        rw [sum_comm]; exact sum_eq_zero fun x hx => bit_sum ha hx
      simp only [mean] at h1
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (mul_eq_zero.1 h1).resolve_left this
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul, mean, zero, zero_mul]
  rw [z0] at this
  exact (mul_eq_zero.1 this).resolve_right b0

lemma lap_second {k n a : ℕ} {p : ℝ} (hb : 0 < n.choose a) (p0 : 0 ≤ p) (p1 : p ≤ 1) (ha : (a : ℝ) = p * n)
    (hn : 2 ≤ n) {i i' : Fin k} (h : i ≠ i') : ∑ z ∈ lists k n a, lap p (z i) (z i') ^ 2 ≤ 2 * n * n.choose a ^ k := by
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast hb
  have := lists_split (n := n) (a := a) i fun z => lap p (z i) (z i') ^ 2
  rw [← sum_mul] at this
  have z0 : ∑ z ∈ lists k n a, ∑ x ∈ words n a, lap p (Function.update z i x i) (Function.update z i x i') ^ 2 ≤
      ∑ z ∈ lists k n a, 2 * n.choose a * (n : ℝ) := by
    refine sum_le_sum fun z hz => ?_
    simp only [Function.update_self, Function.update_of_ne h.symm, lap]
    refine (second hn p0 p1 ha _ (bit_sum ha (Fintype.mem_piFinset.1 hz i'))).trans ?_
    gcongr
    exact sum_sq_bit p0 p1 _
  rw [← this, sum_const, card_lists, nsmul_eq_mul] at z0
  push_cast at z0
  refine le_of_mul_le_mul_right (z0.trans (le_of_eq ?_)) b0
  ring

end MarginMatch
