module

public import Review.ExpansionSecondProof.MeanBase

@[expose] public section

/-! # Rows, signed triples and the remaining sign words -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

/-- The labels of single rows and of signed triples. -/
def J (r : ℕ) : Finset (Lab r) := Q r 1 ∪ Q r 3

/-- The labels whose combination is a sign word. -/
def good (A : Fin r → Fin n → Fin 3) : Finset (Lab r) := (J r).filter fun q => Suc (lv q) A

/-- The word is plus or minus a labelled combination. -/
def Cov (A : Fin r → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  ∃ q ∈ J r, ∃ s : ℤ, |s| = 1 ∧ ∀ j, letter3 (y j) = s * comb (lv q) A j

/-- A sign word of the span that is neither a row nor a signed triple up to sign. -/
def Rest (A : Fin r → Fin n → Fin 3) (y : Fin n → Fin 3) : Prop :=
  (∀ j, y j ≠ 0) ∧ InSpan A y ∧ ¬ Cov A y

theorem first_J {q : Lab r} (hq : q ∈ J r) : ∃ j ∈ q.1, lv q j = 1 := by
  rcases mem_union.mp hq with h | h
  · obtain ⟨j, h₁, h₂, _⟩ := first_mem (by norm_num) h; exact ⟨j, h₁, h₂⟩
  · obtain ⟨j, h₁, h₂, _⟩ := first_mem (by norm_num) h; exact ⟨j, h₁, h₂⟩

theorem lv_eq_J {q q' : Lab r} (hq : q ∈ J r) (hq' : q' ∈ J r) {j : Fin r} (hj : lv q j ≠ 0)
    (h : ∀ i, lv q j * lv q' i = lv q' j * lv q i) : q = q' := by
  rcases mem_union.mp hq with h₁ | h₁ <;> rcases mem_union.mp hq' with h₂ | h₂ <;>
    exact lv_eq (by norm_num) (by norm_num) h₁ h₂ hj h

theorem bv_injective : Injective bv := by decide

/-- At full row rank the labelled combinations and signs give distinct words. -/
theorem word_injective {A : Fin r → Fin n → Fin 3} (hA : ¬ rk A < r) {q q' : Lab r} (hq : q ∈ J r)
    (hq' : q' ∈ J r) {b b' : Bool}
    (h : ∀ j, bv b * comb (lv q) A j = bv b' * comb (lv q') A j) : q = q' ∧ b = b' := by
  let z (i : Fin r) : ℤ := bv b * lv q i - bv b' * lv q' i
  have hz : z = 0 := by
    by_contra hz
    refine hA (rk_lt_rows.mpr ⟨z, hz, fun j => ?_⟩)
    have h₁ := h j
    unfold comb dot3 at h₁
    unfold dot3
    simp only [z, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    exact sub_eq_zero.mpr h₁
  have hz' (i) : bv b * lv q i = bv b' * lv q' i := sub_eq_zero.mp (congrFun hz i)
  have hbb (b : Bool) : bv b * bv b = 1 := by cases b <;> rfl
  obtain ⟨j, hj, hj1⟩ := first_J hq
  have hne : lv q j ≠ 0 := by rw [hj1]; norm_num
  have he : q = q' := lv_eq_J hq hq' hne fun i => by
    have h₁ := hz' i
    have h₂ := hz' j
    have h₃ : lv q' i = bv b' * bv b * lv q i := by linear_combination -bv b' * h₁ - lv q' i * hbb b'
    have h₄ : lv q' j = bv b' * bv b * lv q j := by linear_combination -bv b' * h₂ - lv q' j * hbb b'
    rw [h₃, h₄]; ring
  subst he
  refine ⟨rfl, bv_injective ?_⟩
  have := hz' j
  rwa [hj1, mul_one, mul_one] at this

/-- The number of covered words. -/
theorem card_cov {A : Fin r → Fin n → Fin 3} (hA : ¬ rk A < r) :
    (univ.filter fun y : Fin n → Fin 3 => (∀ j, y j ≠ 0) ∧ Cov A y).card = 2 * (good A).card := by
  have h₁ : (good A ×ˢ (univ : Finset Bool)).card = 2 * (good A).card := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [← h₁]
  symm
  refine card_bij (fun p _ => wordOf (bv p.2) (lv p.1) A) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    fun y hy => ?_
  · obtain ⟨hq, hs⟩ := mem_filter.mp (mem_product.mp hp).1
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_, p.1, hq, bv p.2, bv_abs _,
      wordOf_spec (bv_abs _) hs⟩
    unfold wordOf; split <;> decide
  · obtain ⟨hq, hs⟩ := mem_filter.mp (mem_product.mp hp).1
    obtain ⟨hq', hs'⟩ := mem_filter.mp (mem_product.mp hp').1
    obtain ⟨h₁, h₂⟩ := word_injective hA hq hq' (b := p.2) (b' := p'.2) fun j => by
      rw [← wordOf_spec (bv_abs _) hs, ← wordOf_spec (bv_abs _) hs']
      exact congrArg letter3 (congrFun h j)
    exact Prod.ext h₁ h₂
  · obtain ⟨h₀, q, hq, s, hs, h⟩ := (mem_filter.mp hy).2
    obtain ⟨b, rfl⟩ := exists_bv hs
    have hsuc : Suc (lv q) A := fun j => by
      have h₁ := congrArg abs (h j)
      rw [abs_mul, hs, one_mul] at h₁
      refine Eq.trans h₁.symm ?_
      have := h₀ j
      revert this
      generalize y j = a
      fin_cases a <;> simp [letter3]
    refine ⟨(q, b), mem_product.mpr ⟨mem_filter.mpr ⟨hq, hsuc⟩, mem_univ _⟩, funext fun j => ?_⟩
    exact letter3_injective ((wordOf_spec hs hsuc j).trans (h j).symm)

/-- The sign words in the span at full row rank. -/
theorem card_signs_full {A : Fin r → Fin n → Fin 3} (hA : ¬ rk A < r) :
    (signs A).card = 2 * (good A).card + (univ.filter (Rest A)).card := by
  rw [← card_cov hA, ← card_union_of_disjoint]
  · congr 1
    ext y
    simp only [signs, mem_filter, mem_univ, true_and, mem_union, Rest]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases h : Cov A y
      · exact Or.inl ⟨h₁, h⟩
      · exact Or.inr ⟨h₁, h₂, h⟩
    · rintro (⟨h₁, q, _, s, _, h⟩ | ⟨h₁, h₂, _⟩)
      · exact ⟨h₁, suc_inSpan h⟩
      · exact ⟨h₁, h₂⟩
  · rw [disjoint_left]
    intro y h₁ h₂
    exact (mem_filter.mp h₂).2.2.2 (mem_filter.mp h₁).2.2

/-! ## The appended square -/

theorem sz_succAbove (z : Fin (m+1) → ℤ) (hz : z (Fin.last m) ≠ 0) :
    sz (fun a => z ((Fin.last m).succAbove a)) + 1 = sz z := by
  unfold sz
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ (Fin.last m), ite_eq_left hz, add_comm]

/-- A remaining word gives a singular square outside pairs and fours. -/
theorem rest_square {M : Fin (m+1) → Fin (m+1) → Fin 3} (hA : ¬ rk (ini M) < m)
    (hN : ¬ ∃ q ∈ Q (m+1) 2 ∪ Q (m+1) 4, Rel (ini M) (lv q)) (h : Rest (ini M) (M (Fin.last m))) :
    rk M < m+1 ∧ ¬ Hits (Q (m+1) 2 ∪ Q (m+1) 4) M := by
  obtain ⟨_, hspan, hcov⟩ := h
  refine ⟨((rk_ini hspan).trans (rk_le_rows _)).trans_lt (Nat.lt_succ_self m), ?_⟩
  rintro ⟨q, hq, h | h⟩
  · exact hN ⟨q, hq, fun a => h _⟩
  let z (a : Fin m) : ℤ := lv q ((Fin.last m).succAbove a)
  have hsum (j) : lv q (Fin.last m) * letter3 (M (Fin.last m) j) + comb z (ini M) j = 0 := by
    have h₁ := h j
    unfold dot3 at h₁
    rw [Fin.sum_univ_succAbove _ (Fin.last m)] at h₁
    exact h₁
  by_cases hl : lv q (Fin.last m) = 0
  · refine hA (rk_lt_rows.mpr ⟨z, fun h0 => lv_ne_zero' hq (funext fun k => ?_), fun j => ?_⟩)
    · rcases Fin.eq_self_or_eq_succAbove (Fin.last m) k with rfl | ⟨a, rfl⟩
      · exact hl
      · exact congrFun h0 a
    · have := hsum j
      rwa [hl, zero_mul, zero_add] at this
  · have hsz := sz_succAbove (lv q) hl
    have hzabs (i) (hi : z i ≠ 0) : |z i| = 1 := by
      rcases lv_values (lv_ne.mp hi) with h | h
      · change |lv q _| = 1; rw [h]; norm_num
      · change |lv q _| = 1; rw [h]; norm_num
    obtain ⟨q', hq', a, ha, hqa⟩ : ∃ q' ∈ J m, ∃ a : ℤ, a ≠ 0 ∧ ∀ j, z j = a * lv q' j := by
      rcases mem_union.mp hq with hq | hq
      · rw [sz_lv hq] at hsz
        obtain ⟨q', h₁, h₂⟩ := exists_lab (k := 1) (by norm_num) (z := z)
          (by change sz (fun a => lv q ((Fin.last m).succAbove a)) = 1; omega) one_pos hzabs
        exact ⟨q', mem_union_left _ h₁, h₂⟩
      · rw [sz_lv hq] at hsz
        obtain ⟨q', h₁, h₂⟩ := exists_lab (k := 3) (by norm_num) (z := z)
          (by change sz (fun a => lv q ((Fin.last m).succAbove a)) = 3; omega) one_pos hzabs
        exact ⟨q', mem_union_right _ h₁, h₂⟩
    have ha1 : |a| = 1 := by
      obtain ⟨j, hj, hj1⟩ := first_J hq'
      have h₁ := hqa j
      rw [hj1, mul_one] at h₁
      rw [← h₁]
      exact hzabs j (by rw [h₁]; exact ha)
    have hlv := lv_values (lv_ne.mp hl)
    have hll : lv q (Fin.last m) * lv q (Fin.last m) = 1 := by
      rcases hlv with h | h <;> rw [h] <;> norm_num
    refine hcov ⟨q', hq', -lv q (Fin.last m) * a, ?_, fun j => ?_⟩
    · rw [abs_mul, ha1, abs_neg]
      rcases hlv with h | h <;> rw [h] <;> norm_num
    · have h₁ := hsum j
      have h₂ : comb z (ini M) j = a * comb (lv q') (ini M) j := by
        unfold comb dot3
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [hqa]; ring
      rw [h₂] at h₁
      linear_combination (lv q (Fin.last m)) * h₁ - letter3 (M (Fin.last m) j) * hll

/-! ## A prescription together with a rank failure -/

/-- A column prescription and dependent rows: one pivot column is prescribed and the square of
the other columns is singular. -/
theorem mass_rel_def {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c)
    {q : Lab (m+1)} (hq : lv q ≠ 0) :
    mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => l)
      (fun A => Rel A (lv q) ∧ rk A < m) ≤
      c^m * mass (weight fun _ : Fin m => weight fun _ : Fin m => l) (fun M => rk M < m) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hq
  have hk : lv q k ≠ 0 := hk
  have hcol := Law.weight (ι := Fin m) fun _ => hl
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hcol
  have e₁ := mass_flip3 (m := m) (n := m+1) l (fun A => Rel A (lv q) ∧ rk A < m)
  rw [← e₁, ← mass_drop hcol k (fun M => rk M < m)]
  have h := mass_fresh (fun _ : Fin (m+1) => hcol) k
    (fun X : Fin (m+1) → Fin m → Fin 3 => rk (fun a => X (k.succAbove a)) < m)
    (fun X y => Rel (flip3 (update X k y)) (lv q))
    (fun X y => by
      have : (fun a => update X k y (k.succAbove a)) = fun a => X (k.succAbove a) :=
        funext fun a => update_of_ne (Fin.succAbove_ne _ _) _ _
      rw [this])
    (fun X y => by funext y'; rw [update_idem]) (c := c^m) fun X _ =>
      mass_unique (weight_word_le hl hc) (by positivity) _ fun y y' hy hy' => by
        funext j
        have h₁ := hy j
        have h₂ := hy' j
        have e (y : Fin m → Fin 3) : flip3 (update X k y) j = update (flip3 X j) k (y j) := by
          funext i
          unfold flip3
          by_cases hi : i = k
          · rw [hi, update_self, update_self]
          · rw [update_of_ne hi, update_of_ne hi]
        rw [e, dot3_update] at h₁ h₂
        have : lv q k * (letter3 (y j) - letter3 (y' j)) = 0 := by linear_combination h₁ - h₂
        exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hk))
  simp only [update_eq_self] at h
  refine (mass_mono hlaw.nonneg fun X hX => ⟨?_, hX.1⟩).trans h
  obtain ⟨z, hz, hr⟩ := rk_lt_rows.mp hX.2
  exact rk_lt_iff.mpr ⟨z, hz, fun a => hr _⟩

end FiniteMath.SecondTerm
end
