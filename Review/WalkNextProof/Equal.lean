module

public import Review.WalkNextProof.Parts

@[expose] public section

/-!
# The least cost for equal probabilities

For 0 < p < 1/3, the cost q^j + 2p^j is strictly log-convex in the size j.
So the least product has sizes as equal as possible. Comparing consecutive sizes with α also gives α^(j−1) ≤ q^j + 2p^j,
strictly for j ≥ 3.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset
open scoped Classical

variable {I : Type} [Fintype I] {p : ℝ}

/-- The cost of j equal steps. -/
def same (p : ℝ) (j : ℕ) : ℝ := (1 - 2*p)^j + 2 * p^j

def alpha (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

theorem same_pos_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) (j : ℕ) : 0 < same p j := by
  have h : 0 < 1 - 2*p := by linarith
  unfold same; positivity

theorem same_one (p : ℝ) : same p 1 = 1 := by unfold same; ring

theorem same_two (p : ℝ) : same p 2 = alpha p := by unfold same alpha; ring

theorem alpha_pos (p : ℝ) : 0 < alpha p := by unfold alpha; nlinarith [sq_nonneg (3*p-1)]

theorem same_step_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) (j : ℕ) :
    alpha p * same p (j+1) ≤ same p (j+2) ∧
      (0 < p → 1 ≤ j → alpha p * same p (j+1) < same p (j+2)) := by
  have h : 0 < 1 - 2*p := by linarith
  have h3 : 0 < 1 - 3*p := by linarith
  have key : same p (j+2) - alpha p * same p (j+1) =
      2 * p * (1 - 2*p) * (1 - 3*p) * ((1 - 2*p)^j - p^j) := by
    unfold same alpha; ring
  have hj : p^j ≤ (1 - 2*p)^j := pow_le_pow_left₀ h0 (by linarith) j
  refine ⟨?_, fun hp hj1 => ?_⟩
  · have : 0 ≤ 2 * p * (1 - 2*p) * (1 - 3*p) * ((1 - 2*p)^j - p^j) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hj)
    linarith
  · have hj : p^j < (1 - 2*p)^j := pow_lt_pow_left₀ (by linarith) h0 (by omega)
    have : 0 < 2 * p * (1 - 2*p) * (1 - 3*p) * ((1 - 2*p)^j - p^j) :=
      mul_pos (by positivity) (sub_pos.mpr hj)
    linarith

theorem alpha_pow_le_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) (j : ℕ) :
    alpha p ^ j ≤ same p (j+1) ∧ (0 < p → 2 ≤ j → alpha p ^ j < same p (j+1)) := by
  have ha := alpha_pos p
  induction j with
  | zero => exact ⟨by rw [zero_add, same_one, pow_zero], fun _ h => by omega⟩
  | succ j ih =>
    have hs := same_step_of_lt_third h0 h1 j
    have h2 := mul_le_mul_of_nonneg_left ih.1 ha.le
    rw [pow_succ']
    exact ⟨h2.trans hs.1, fun hp hj => h2.trans_lt (hs.2 hp (by omega))⟩

theorem total_same (p : ℝ) (P : Finpartition (univ : Finset I)) :
    total (fun _ => p) P = ∏ B ∈ P.parts, same p B.card := by
  simp only [total, cost, same, prod_const]

theorem sizes_sum (P : Finpartition (univ : Finset I)) :
    ∑ B ∈ P.parts, B.card = Fintype.card I := P.sum_card_parts

theorem size_pos (P : Finpartition (univ : Finset I)) {B : Finset I} (hB : B ∈ P.parts) :
    1 ≤ B.card := card_pos.mpr (P.nonempty_of_mem_parts hB)

/-! ### Log-convexity -/

section Line

variable {l : ℕ → ℝ}

theorem line_below (h : ∀ j, 2 * l (j+1) < l j + l (j+2)) (m j : ℕ) :
    l m + ((j:ℝ) - m) * (l (m+1) - l m) ≤ l j ∧
      (j ≠ m → j ≠ m+1 → l m + ((j:ℝ) - m) * (l (m+1) - l m) < l j) := by
  have hmono : StrictMono fun j => l (j+1) - l j :=
    strictMono_nat_of_lt_succ fun j => by have := h j; linarith
  have up (d : ℕ) : l m + d * (l (m+1) - l m) ≤ l (m+d) ∧
      (2 ≤ d → l m + d * (l (m+1) - l m) < l (m+d)) := by
    induction d with
    | zero => exact ⟨by simp, fun h => by omega⟩
    | succ d ih =>
      have h1 : l (m+1) - l m ≤ l (m+d+1) - l (m+d) := hmono.monotone (Nat.le_add_right m d)
      push_cast
      rw [← add_assoc]
      refine ⟨by linarith [ih.1], fun hd => ?_⟩
      have h2 : l (m+1) - l m < l (m+d+1) - l (m+d) :=
        hmono (show m < m + d by omega)
      linarith [ih.1]
  have down (d : ℕ) : ∀ j, j + d = m → l m - d * (l (m+1) - l m) ≤ l j ∧
      (1 ≤ d → l m - d * (l (m+1) - l m) < l j) := by
    induction d with
    | zero => intro j hj; rw [add_zero] at hj; subst hj; exact ⟨by simp, fun h => by omega⟩
    | succ d ih =>
      intro j hj
      have h1 := (ih (j+1) (by omega)).1
      have h2 : l (j+1) - l j < l (m+1) - l m := hmono (show j < m by omega)
      push_cast
      constructor
      · linarith
      · intro _; linarith
  rcases le_total m j with hj | hj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : ((m + d : ℕ) : ℝ) - m = d := by push_cast; ring
    rw [he]
    exact ⟨(up d).1, fun h1 h2 => (up d).2 (by omega)⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (j : ℝ) - ((j + d : ℕ) : ℝ) = -d := by push_cast; ring
    have hd := down d j rfl
    rw [he, neg_mul, ← sub_eq_add_neg]
    exact ⟨hd.1, fun h1 _ => hd.2 (by omega)⟩

end Line

theorem same_convex_of_lt_third (h0 : 0 < p) (h1 : p < 1/3) (j : ℕ) :
    2 * Real.log (same p (j+1)) < Real.log (same p j) + Real.log (same p (j+2)) := by
  have h : 0 < 1 - 2*p := by linarith
  have hs := same_pos_of_lt_third h0.le h1
  rw [← Real.log_mul (hs j).ne' (hs (j+2)).ne', show (2:ℝ) = (2:ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_lt_log (pow_pos (hs _) 2) ?_
  have key : same p j * same p (j+2) - same p (j+1)^2 =
      2 * ((1 - 2*p)^j * p^j) * (1 - 3*p)^2 := by unfold same; ring
  have : 0 < 2 * ((1 - 2*p)^j * p^j) * (1 - 3*p)^2 := by
    have h3 : 0 < 1 - 3*p := by linarith
    positivity
  linarith

/-- The product with n mod a blocks of size n/a + 1 and the others of size n/a. -/
def even (p : ℝ) (n a : ℕ) : ℝ := same p (n / a) ^ (a - n % a) * same p (n / a + 1) ^ (n % a)

theorem even_log_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) {n a : ℕ} (ha : 0 < a) :
    Real.log (even p n a) = a * Real.log (same p (n/a)) +
      (n - a * (n/a : ℕ)) * (Real.log (same p (n/a+1)) - Real.log (same p (n/a))) := by
  have hs := same_pos_of_lt_third h0 h1
  rw [even, Real.log_mul (pow_pos (hs _) _).ne' (pow_pos (hs _) _).ne', Real.log_pow, Real.log_pow,
    Nat.cast_sub (Nat.mod_lt n ha).le]
  have h2 : (n:ℝ) = a * (n/a : ℕ) + (n % a : ℕ) := by exact_mod_cast (Nat.div_add_mod n a).symm
  have h3 : (n:ℝ) - a * (n/a : ℕ) = (n % a : ℕ) := by linarith
  rw [h3]; ring

theorem total_even_of_lt_third (h0 : 0 < p) (h1 : p < 1/3) (P : Finpartition (univ : Finset I))
    {a : ℕ} (ha : 0 < a) (hP : P.parts.card = a) :
    even p (Fintype.card I) a ≤ total (fun _ => p) P ∧
      (total (fun _ => p) P = even p (Fintype.card I) a ↔
        ∀ B ∈ P.parts, B.card = Fintype.card I / a ∨ B.card = Fintype.card I / a + 1) := by
  have hs := same_pos_of_lt_third h0.le h1
  let l : ℕ → ℝ := fun j => Real.log (same p j)
  let m := Fintype.card I / a
  have hl := line_below (l := l) (same_convex_of_lt_third h0 h1) m
  have hT : 0 < total (fun _ : I => p) P := by
    rw [total_same]; exact prod_pos fun B _ => hs _
  have hE : 0 < even p (Fintype.card I) a := mul_pos (pow_pos (hs _) _) (pow_pos (hs _) _)
  have hlog : Real.log (total (fun _ : I => p) P) = ∑ B ∈ P.parts, l B.card := by
    rw [total_same, Real.log_prod fun B _ => (hs _).ne']
  have hsum : ∑ B ∈ P.parts, (l m + ((B.card:ℝ) - m) * (l (m+1) - l m)) =
      Real.log (even p (Fintype.card I) a) := by
    rw [even_log_of_lt_third h0.le h1 ha, sum_add_distrib, sum_const, ← sum_mul, sum_sub_distrib, sum_const,
      hP, nsmul_eq_mul, nsmul_eq_mul]
    have : (∑ B ∈ P.parts, (B.card:ℝ)) = Fintype.card I := by exact_mod_cast sizes_sum P
    rw [this]
  have hle : Real.log (even p (Fintype.card I) a) ≤ Real.log (total (fun _ : I => p) P) := by
    rw [hlog, ← hsum]
    exact sum_le_sum fun B _ => (hl B.card).1
  refine ⟨(Real.log_le_log_iff hE hT).mp hle, ⟨fun h B hB => ?_, fun h => ?_⟩⟩
  · by_contra! hne
    have : Real.log (even p (Fintype.card I) a) < Real.log (total (fun _ : I => p) P) := by
      rw [hlog, ← hsum]
      exact sum_lt_sum (fun B _ => (hl B.card).1) ⟨B, hB, (hl B.card).2 hne.1 hne.2⟩
    rw [h] at this
    exact lt_irrefl _ this
  · apply Real.log_injOn_pos hT hE
    rw [hlog, ← hsum]
    refine sum_congr rfl fun B hB => ?_
    rcases h B hB with h | h
    · rw [h]; simp [m]
    · rw [h]; push_cast; simp [m]

def Balanced (P : Finpartition (univ : Finset I)) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, B.card ≤ C.card + 1

theorem balanced_sizes (P : Finpartition (univ : Finset I)) {a : ℕ} (ha : 0 < a)
    (hP : P.parts.card = a) :
    Balanced P ↔ ∀ B ∈ P.parts, B.card = Fintype.card I / a ∨ B.card = Fintype.card I / a + 1 := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨B, hB, h1, h2⟩ := hbad
    have hsum := sizes_sum P
    have hd := Nat.div_add_mod (Fintype.card I) a
    have hr := Nat.mod_lt (Fintype.card I) ha
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have h3 : ∑ C ∈ P.parts, C.card < ∑ _C ∈ P.parts, Fintype.card I / a :=
        sum_lt_sum (fun C hC => by have := h C hC B hB; omega) ⟨B, hB, hlt⟩
      rw [sum_const, hP, smul_eq_mul] at h3
      omega
    · have h3 : ∑ _C ∈ P.parts, (Fintype.card I / a + 1) < ∑ C ∈ P.parts, C.card :=
        sum_lt_sum (fun C hC => by have := h B hB C hC; omega) ⟨B, hB, by omega⟩
      rw [sum_const, hP, smul_eq_mul, mul_add, mul_one] at h3
      omega
  · intro h B hB C hC
    have := h B hB
    have := h C hC
    omega

theorem balanced_exists {a : ℕ} (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    ∃ P : Finpartition (univ : Finset I), P.parts.card = a ∧ Balanced P := by
  let r := Fintype.card I % a
  let m := Fintype.card I / a
  have hr : r < a := Nat.mod_lt _ ha
  have hm : 1 ≤ m := (Nat.one_le_div_iff ha).mpr hn
  let L := Fin r ⊕ Fin (a - r)
  let s : L → ℕ := Sum.elim (fun _ => m + 1) fun _ => m
  have hc : Fintype.card I = Fintype.card (Σ c : L, Fin (s c)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, L, s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
    have hd : a * m + r = Fintype.card I := Nat.div_add_mod (Fintype.card I) a
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr.le
    rw [show a - r = t by omega, ← hd]
    nth_rewrite 1 [ht]
    ring
  let E : I ≃ Σ c : L, Fin (s c) := Fintype.equivOfCardEq hc
  have hs1 (c : L) : 1 ≤ s c := by rcases c with c | c <;> simp only [s, Sum.elim_inl, Sum.elim_inr] <;> omega
  let f : I → L := fun i => (E i).1
  have hf : Function.Surjective f := fun c => ⟨E.symm ⟨c, ⟨0, hs1 c⟩⟩, by simp [f]⟩
  have hcard (c : L) : (univ.filter fun i => f i = c).card = s c := by
    have : (univ.filter fun i => f i = c) = univ.image fun j : Fin (s c) => E.symm ⟨c, j⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro rfl
        exact ⟨(E i).2, by simp [f]⟩
      · rintro ⟨j, rfl⟩
        simp [f]
    rw [this, card_image_of_injective _ fun j j' h => by simpa using E.symm.injective h,
      card_univ, Fintype.card_fin]
  refine ⟨ofLabel f hf, ?_, ?_⟩
  · rw [ofLabel_card]
    simp only [L, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro B hB C hC
    obtain ⟨c, _, rfl⟩ := mem_image.mp (ofLabel_parts hf ▸ hB)
    obtain ⟨c', _, rfl⟩ := mem_image.mp (ofLabel_parts hf ▸ hC)
    refine le_of_eq_of_le (b := s c) (by convert hcard c)
      (le_of_le_of_eq (b := s c' + 1) ?_ (congrArg (· + 1) (by convert (hcard c').symm)))
    rcases c with c | c <;> rcases c' with c' | c' <;> simp only [s, Sum.elim_inl, Sum.elim_inr] <;>
      omega

theorem total_zero (P : Finpartition (univ : Finset I)) : total (fun _ : I => (0:ℝ)) P = 1 := by
  rw [total_same]
  refine prod_eq_one fun B hB => ?_
  have := size_pos P hB
  simp [same, show B.card ≠ 0 by omega]

theorem equal_least_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) {a : ℕ} (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    least (fun _ : I => p) a = even p (Fintype.card I) a := by
  have hL := least_isLeast (fun _ : I => p) ha hn
  rcases h0.eq_or_lt with rfl | h0
  · obtain ⟨⟨P, _, h⟩, _⟩ := hL
    rw [← h, total_zero]
    have hm : 1 ≤ Fintype.card I / a := (Nat.one_le_div_iff ha).mpr hn
    simp [even, same, show Fintype.card I / a ≠ 0 by omega]
  · refine hL.unique ⟨?_, ?_⟩
    · obtain ⟨P, hP, hb⟩ := balanced_exists ha hn
      exact ⟨P, hP, (total_even_of_lt_third h0 h1 P ha hP).2.mpr ((balanced_sizes P ha hP).mp hb)⟩
    · rintro _ ⟨P, hP, rfl⟩
      exact (total_even_of_lt_third h0 h1 P ha hP).1

theorem balanced_minimising_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) {a : ℕ} (ha : 0 < a)
    (P : Finpartition (univ : Finset I)) (hP : P.parts.card = a) :
    (Balanced P → total (fun _ => p) P = least (fun _ : I => p) a) ∧
      (0 < p → total (fun _ => p) P = least (fun _ : I => p) a → Balanced P) := by
  have hn : a ≤ Fintype.card I := by
    rw [← hP]; exact P.card_parts_le_card
  rw [equal_least_of_lt_third h0 h1 ha hn]
  refine ⟨fun hb => ?_, fun hp h => ?_⟩
  · rcases h0.eq_or_lt with rfl | h0
    · rw [total_zero, ← equal_least_of_lt_third (I := I) le_rfl h1 ha hn]
      obtain ⟨⟨P', _, h⟩, _⟩ := least_isLeast (fun _ : I => (0:ℝ)) ha hn
      rw [← h, total_zero]
    · exact (total_even_of_lt_third h0 h1 P ha hP).2.mpr ((balanced_sizes P ha hP).mp hb)
  · exact (balanced_sizes P ha hP).mpr ((total_even_of_lt_third hp h1 P ha hP).2.mp h)

theorem long_length_of_lt_third (h0 : 0 ≤ p) (h1 : p < 1/3) {k : ℕ}
    (hk : k < Fintype.card I) (hn : 2 * k ≤ Fintype.card I) :
    least (fun _ : I => p) (Fintype.card I - k) = alpha p ^ k := by
  have ha : 0 < Fintype.card I - k := by omega
  rw [equal_least_of_lt_third h0 h1 ha (Nat.sub_le _ _), even]
  generalize hA : Fintype.card I - k = a at *
  have hc : Fintype.card I = a + k := by omega
  rw [hc]
  have hka : k ≤ a := by omega
  rcases hka.eq_or_lt with rfl | hlt
  · rw [Nat.add_mod_left, Nat.mod_self, Nat.add_div_left _ ha, Nat.div_self ha, Nat.sub_zero,
      pow_zero, mul_one, same_two]
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.add_div_left _ ha, Nat.div_eq_of_lt hlt]
    rw [zero_add, same_one, one_pow, one_mul, same_two]

theorem short_length_of_lt_third (h0 : 0 < p) (h1 : p < 1/3) {k : ℕ}
    (hk : k ≤ Fintype.card I) (hn : Fintype.card I < 2 * k) :
    alpha p ^ k < least (fun _ : I => p) (Fintype.card I - k) := by
  rcases Nat.eq_zero_or_pos (Fintype.card I - k) with ha | ha
  · rw [ha, least, ite_eq_left rfl, prod_const, card_univ, show Fintype.card I = k by omega]
    refine pow_lt_pow_left₀ ?_ (alpha_pos p).le (by omega)
    unfold alpha; nlinarith
  · obtain ⟨⟨P, hP, h⟩, _⟩ := least_isLeast (fun _ : I => p) ha (Nat.sub_le _ _)
    rw [← h, total_same]
    have hsum := sizes_sum P
    have hpow : alpha p ^ k = ∏ B ∈ P.parts, alpha p ^ (B.card - 1) := by
      rw [prod_pow_eq_pow_sum]
      congr 1
      have : ∑ B ∈ P.parts, (B.card - 1) + ∑ _B ∈ P.parts, 1 = Fintype.card I := by
        rw [← sum_add_distrib, ← hsum]
        exact sum_congr rfl fun B hB => by have := size_pos P hB; omega
      rw [sum_const, hP, smul_eq_mul, mul_one] at this
      omega
    rw [hpow]
    have hB1 (B) (hB : B ∈ P.parts) : B.card = B.card - 1 + 1 := by
      have := size_pos P hB; omega
    refine prod_lt_prod₀ (fun B _ => pow_pos (alpha_pos p) _) (fun B hB => ?_) ?_
    · conv_rhs => rw [hB1 B hB]
      exact (alpha_pow_le_of_lt_third h0.le h1 _).1
    · obtain ⟨B, hB, h3⟩ : ∃ B ∈ P.parts, 3 ≤ B.card := by
        by_contra! hall
        have := sum_le_card_nsmul P.parts card 2 fun B hB => by have := hall B hB; omega
        rw [hsum, hP, smul_eq_mul] at this
        omega
      refine ⟨B, hB, ?_⟩
      conv_rhs => rw [hB1 B hB]
      exact (alpha_pow_le_of_lt_third h0.le h1 _).2 h0 (by omega)

/-! ### Specialisations for existing callers -/

theorem same_pos (h0 : 0 ≤ p) (h1 : p ≤ 1/32) (j : ℕ) : 0 < same p j :=
  same_pos_of_lt_third h0 (by linarith) j

theorem same_step (h0 : 0 ≤ p) (h1 : p ≤ 1/32) (j : ℕ) :
    alpha p * same p (j+1) ≤ same p (j+2) ∧
      (0 < p → 1 ≤ j → alpha p * same p (j+1) < same p (j+2)) :=
  same_step_of_lt_third h0 (by linarith) j

theorem alpha_pow_le (h0 : 0 ≤ p) (h1 : p ≤ 1/32) (j : ℕ) :
    alpha p ^ j ≤ same p (j+1) ∧ (0 < p → 2 ≤ j → alpha p ^ j < same p (j+1)) :=
  alpha_pow_le_of_lt_third h0 (by linarith) j

theorem same_convex (h0 : 0 < p) (h1 : p ≤ 1/32) (j : ℕ) :
    2 * Real.log (same p (j+1)) < Real.log (same p j) + Real.log (same p (j+2)) :=
  same_convex_of_lt_third h0 (by linarith) j

theorem even_log (h0 : 0 ≤ p) (h1 : p ≤ 1/32) {n a : ℕ} (ha : 0 < a) :
    Real.log (even p n a) = a * Real.log (same p (n/a)) +
      (n - a * (n/a : ℕ)) * (Real.log (same p (n/a+1)) - Real.log (same p (n/a))) :=
  even_log_of_lt_third h0 (by linarith) ha

theorem total_even (h0 : 0 < p) (h1 : p ≤ 1/32) (P : Finpartition (univ : Finset I))
    {a : ℕ} (ha : 0 < a) (hP : P.parts.card = a) :
    even p (Fintype.card I) a ≤ total (fun _ => p) P ∧
      (total (fun _ => p) P = even p (Fintype.card I) a ↔
        ∀ B ∈ P.parts, B.card = Fintype.card I / a ∨ B.card = Fintype.card I / a + 1) :=
  total_even_of_lt_third h0 (by linarith) P ha hP

theorem equal_least (h0 : 0 ≤ p) (h1 : p ≤ 1/32) {a : ℕ} (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    least (fun _ : I => p) a = even p (Fintype.card I) a :=
  equal_least_of_lt_third h0 (by linarith) ha hn

theorem balanced_minimising (h0 : 0 ≤ p) (h1 : p ≤ 1/32) {a : ℕ} (ha : 0 < a)
    (P : Finpartition (univ : Finset I)) (hP : P.parts.card = a) :
    (Balanced P → total (fun _ => p) P = least (fun _ : I => p) a) ∧
      (0 < p → total (fun _ => p) P = least (fun _ : I => p) a → Balanced P) :=
  balanced_minimising_of_lt_third h0 (by linarith) ha P hP

theorem long_length (h0 : 0 ≤ p) (h1 : p ≤ 1/32) {k : ℕ}
    (hk : k < Fintype.card I) (hn : 2 * k ≤ Fintype.card I) :
    least (fun _ : I => p) (Fintype.card I - k) = alpha p ^ k :=
  long_length_of_lt_third h0 (by linarith) hk hn

theorem short_length (h0 : 0 < p) (h1 : p ≤ 1/32) {k : ℕ}
    (hk : k ≤ Fintype.card I) (hn : Fintype.card I < 2 * k) :
    alpha p ^ k < least (fun _ : I => p) (Fintype.card I - k) :=
  short_length_of_lt_third h0 (by linarith) hk hn

end FiniteMath.WalkNext
