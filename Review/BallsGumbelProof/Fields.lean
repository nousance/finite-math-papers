module

public import Review.BallsGumbelProof.Forms

@[expose] public section

/-! # The Gaussian field on tuples without overlaps, and with one extra index -/

noncomputable section
namespace BallsGumbel
open Finset MeasureTheory ProbabilityTheory
open scoped Classical

abbrev Index (n : ℕ) := Bool × Finset (Fin n)

/-- The number of lines two indices share. -/
def shared {n : ℕ} (I J : Index n) : ℕ := if I.1 = J.1 then #(I.2 ∩ J.2) else 0

variable {n h k : ℕ} {p : ℝ} {f : ℕ → ℝ}

def weight (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (A : Index n) : ℝ := BallsNormal.coef h p (BallsNormal.res h p f) #A.2
def supp (I : Index n) : Finset (Index n) := univ.filter fun A => A.1 = I.1 ∧ A.2 ⊆ I.2 ∧ 2 ≤ #A.2

lemma field_eq (ξ : Index n → ℝ) (I : Index n) :
    BallsNormal.field h p f ξ I = ∑ A ∈ supp I, weight h p f A * ξ A := by
  unfold BallsNormal.field
  refine sum_bij' (fun A _ => (I.1, A)) (fun A _ => A.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA; simp only [mem_filter, mem_powerset] at hA; simp [supp, hA]
  · intro A hA; simp only [supp, mem_filter, mem_univ, true_and] at hA; simp [hA]
  · intro A _; rfl
  · intro A hA; simp only [supp, mem_filter, mem_univ, true_and] at hA; exact Prod.ext hA.1.symm rfl
  · intro A _; rfl

def full (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (I : Index n) (A : Index n) : ℝ := if A ∈ supp I then weight h p f A else 0

lemma field_full (ξ : Index n → ℝ) (I : Index n) : BallsNormal.field h p f ξ I = ∑ A, full h p f I A * ξ A := by
  rw [field_eq]; unfold full; simp only [ite_mul, zero_mul]; rw [sum_ite_mem, univ_inter]

/-- The covariance for l common lines. -/
def rho (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ Icc 2 l, (l.choose j : ℝ) * BallsNormal.coef h p (BallsNormal.res h p f) j ^ 2

lemma rho_zero : rho h p f 0 = 0 := by unfold rho; simp
lemma rho_nonneg (l : ℕ) : 0 ≤ rho h p f l := sum_nonneg fun _ _ => by positivity

lemma full_cov (I J : Index n) : ∑ A, full h p f I A * full h p f J A = rho h p f (shared I J) := by
  rw [← form_cov]
  simp only [← field_full]
  rw [BallsNormal.covariance]
  unfold shared
  split_ifs
  · rfl
  · rw [rho_zero]

lemma rho_full (p0 : 0 < p) (p1 : p < 1) (hf : BallsNormal.Nonaffine h f) : rho h p f h = 1 := BallsNormal.unit_variance p0 p1 hf

lemma shared_self {I : Index n} (hI : #I.2 = h) : shared I I = h := by simp [shared, hI]

theorem disjoint_tail (p0 : 0 < p) (p1 : p < 1) (hf : BallsNormal.Nonaffine h f) (L : Fin k → Index n)
    (hL : ∀ i, #(L i).2 = h) (d : ∀ i j, i ≠ j → shared (L i) (L j) = 0) (t : Fin k → ℝ) :
    (BallsNormal.gauss (Index n)).real {ξ | ∀ a, t a < BallsNormal.field h p f ξ (L a)} = ∏ a, Q (t a) := by
  have := forms_tail univ (fun a => supp (L a)) (fun _ => weight h p f) t fun a _ b _ hab => by
    rw [disjoint_left]
    intro A hA hB
    simp only [supp, mem_filter, mem_univ, true_and] at hA hB
    have q := d a b hab
    unfold shared at q
    rw [ite_eq_left (hA.1.symm.trans hB.1), card_eq_zero] at q
    have := card_le_card (subset_inter hA.2.1 hB.2.1)
    rw [q, card_empty] at this; omega
  simp only [mem_univ, true_implies, ← field_eq] at this
  rw [this]
  refine prod_congr rfl fun a _ => ?_
  simp only [field_eq]
  refine form_tail _ _ ?_ _
  have q := full_cov (h := h) (p := p) (f := f) (L a) (L a)
  rw [shared_self (hL a), rho_full p0 p1 hf] at q
  rw [← q]; unfold full
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun A hA => by rw [ite_eq_left hA, sq]

lemma choose_two (l h j : ℕ) (hl : l ≤ h) (hj : 2 ≤ j) : l.choose j * (h * (h - 1)) ≤ h.choose j * (l * (l - 1)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rcases Nat.lt_or_ge l 2 with q | q
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (q.trans hl)
  have e : ∀ a : ℕ, (a + 2).choose (i + 2) * ((i + 2) * (i + 1)) = (a + 2) * (a + 1) * a.choose i := fun a => by
    have h1 := Nat.add_one_mul_choose_eq (a + 1) (i + 1)
    have h2 := Nat.add_one_mul_choose_eq a i
    simp only [add_assoc, Nat.reduceAdd] at h1 h2
    calc _ = ((a + 2).choose (i + 2) * (i + 2)) * (i + 1) := by ring
      _ = (a + 2) * ((a + 1).choose (i + 1) * (i + 1)) := by rw [← h1]; ring
      _ = _ := by rw [← h2]; ring
  have m : a.choose i ≤ b.choose i := Nat.choose_le_choose i (by omega)
  refine Nat.le_of_mul_le_mul_right (c := (i + 2) * (i + 1)) ?_ (by positivity)
  simp only [show a + 2 - 1 = a + 1 by omega, show b + 2 - 1 = b + 1 by omega]
  calc _ = ((a + 2).choose (i + 2) * ((i + 2) * (i + 1))) * ((b + 2) * (b + 1)) := by ring
    _ = (a + 2) * (a + 1) * ((b + 2) * (b + 1)) * a.choose i := by rw [e]; ring
    _ ≤ (a + 2) * (a + 1) * ((b + 2) * (b + 1)) * b.choose i := Nat.mul_le_mul_left _ m
    _ = ((b + 2).choose (i + 2) * ((i + 2) * (i + 1))) * ((a + 2) * (a + 1)) := by rw [e]; ring
    _ = _ := by ring

/-- The inequality for the covariances. -/
lemma rho_le (p0 : 0 < p) (p1 : p < 1) (hf : BallsNormal.Nonaffine h f) {l : ℕ} (hl : l ≤ h) :
    rho h p f l * (h * (h - 1)) ≤ l * (l - 1) := by
  have c : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) = m * (m - 1) := fun m => by
    rcases m with _ | m
    · simp
    · push_cast [Nat.succ_sub_one]; ring
  have one := rho_full p0 p1 hf
  rw [← c, ← c]
  calc _ = ∑ j ∈ Icc 2 l, ((l.choose j * (h * (h - 1)) : ℕ) : ℝ) * BallsNormal.coef h p (BallsNormal.res h p f) j ^ 2 := by
        unfold rho; rw [sum_mul]; exact sum_congr rfl fun j _ => by push_cast; ring
    _ ≤ ∑ j ∈ Icc 2 l, ((h.choose j * (l * (l - 1)) : ℕ) : ℝ) * BallsNormal.coef h p (BallsNormal.res h p f) j ^ 2 :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (by exact_mod_cast choose_two l h j hl (mem_Icc.1 hj).1) (sq_nonneg _)
    _ ≤ ∑ j ∈ Icc 2 h, ((h.choose j * (l * (l - 1)) : ℕ) : ℝ) * BallsNormal.coef h p (BallsNormal.res h p f) j ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hl) fun _ _ _ => by positivity
    _ = rho h p f h * ((l * (l - 1) : ℕ) : ℝ) := by
        unfold rho; rw [sum_mul]; exact sum_congr rfl fun j _ => by push_cast; ring
    _ = _ := by rw [one, one_mul]

/-- The strict bound for one shared set, with a margin. -/
lemma strict (p0 : 0 < p) (p1 : p < 1) (hf : BallsNormal.Nonaffine h f) {l : ℕ} (hl : l < h) :
    2 * rho h p f l / (1 + rho h p f l) ≤ l / h - (if l = 0 then 0 else 1 / (h : ℝ) ^ 2) := by
  split_ifs with q
  · subst q; rw [rho_zero]; simp
  have r0 := rho_nonneg (h := h) (p := p) (f := f) l
  have r1 := rho_le p0 p1 hf hl.le
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero q
  have hl' : (l : ℝ) + 1 ≤ h := by exact_mod_cast hl
  set r := rho h p f l
  have h1 : (0 : ℝ) < h - 1 := by linarith
  have h0 : (0 : ℝ) < h := by linarith
  have s1 : 2 * r / (1 + r) ≤ (l - 1) / (h - 1) := by
    rw [div_le_div_iff₀ (by linarith) h1]
    have a : r * (h * (h - 1)) * (2 * (h - 1) - (l - 1)) ≤ l * (l - 1) * (2 * (h - 1) - (l - 1)) :=
      mul_le_mul_of_nonneg_right r1 (by linarith)
    have b : (l : ℝ) * (l - 1) * (2 * (h - 1) - (l - 1)) ≤ (l - 1) * (h * (h - 1)) := by
      have : 0 ≤ ((l : ℝ) - 1) * ((h - l) * (h - l - 1)) := by
        apply mul_nonneg (by linarith); apply mul_nonneg <;> linarith
      nlinarith
    have c : r * (2 * (h - 1) - (l - 1)) * (h * (h - 1)) ≤ (l - 1) * (h * (h - 1)) := by linarith
    have := le_of_mul_le_mul_right c (by positivity)
    linarith
  refine s1.trans ?_
  rw [div_le_iff₀ h1]
  have : ((l : ℝ) / h - 1 / h ^ 2) * (h - 1) = l - l / h - 1 / h + 1 / h ^ 2 := by field_simp; ring
  rw [this]
  have : (l : ℝ) / h + 1 / h ≤ 1 := by rw [← add_div, div_le_one h0]; exact hl'
  have : 0 < 1 / (h : ℝ) ^ 2 := by positivity
  linarith

/-- The loss in the exponent for the coefficients of the paper. -/
lemma loss {c : Fin k → ℝ} (c0 : ∀ i, 0 ≤ c i) {m : Fin k} (hm : ∀ i, c i ≤ c m) :
    (1 - 1 / (1 + c m)) ^ 2 + ∑ i, (2 * (1 / (1 + c m)) * c i - (1 / (1 + c m)) ^ 2 * c i ^ 2) ≤ ∑ i, 2 * c i / (1 + c i) := by
  rw [← add_sum_erase _ _ (mem_univ m), ← add_sum_erase univ (fun i => 2 * c i / (1 + c i)) (mem_univ m), ← add_assoc]
  have M := c0 m
  refine add_le_add (le_of_eq ?_) (sum_le_sum fun i _ => ?_)
  · field_simp; ring
  · have a : 1 / (1 + c m) * c i ≤ c i / (1 + c i) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (c0 i) (by linarith [c0 i]) (by linarith [hm i])
    have b : 2 * c i / (1 + c i) = 2 * (c i / (1 + c i)) := by ring
    rw [b]; nlinarith [sq_nonneg (1 / (1 + c m) * c i)]

/-- One extra index: coefficients in the unit interval whose combination has a small tail. -/
theorem extra (p0 : 0 < p) (p1 : p < 1) (hf : BallsNormal.Nonaffine h f) (L : Fin k → Index n)
    (hL : ∀ i, #(L i).2 = h) (d : ∀ i j, i ≠ j → shared (L i) (L j) = 0) (J : Index n) (hJ : #J.2 = h)
    (s : ∀ i, shared J (L i) < h) (hs : ∃ i, shared J (L i) ≠ 0) :
    ∃ c : Fin (k + 1) → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ 0 < ∑ i, c i ∧ ∀ u v : ℝ, 0 ≤ u →
      (BallsNormal.gauss (Index n)).real {ξ | u * ∑ i, c i - v < ∑ i, c i * BallsNormal.field h p f ξ ((Fin.cons J L : Fin (k + 1) → Index n) i)} ≤
        Real.exp (u * v) * Real.exp (-(u ^ 2 / 2)) ^ ((k : ℝ) + 1 - (∑ i, shared J (L i) : ℕ) / h + 1 / (h : ℝ) ^ 2) := by
  obtain ⟨i0, hi0⟩ := hs
  set r : Fin k → ℝ := fun i => rho h p f (shared J (L i)) with hr
  have r0 : ∀ i, 0 ≤ r i := fun i => rho_nonneg _
  obtain ⟨m, _, hm⟩ := exists_max_image univ r ⟨i0, mem_univ _⟩
  have hm : ∀ i, r i ≤ r m := fun i => hm i (mem_univ _)
  set t := 1 / (1 + r m) with ht
  have M := r0 m
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
  have tr : ∀ i, t * r i ≤ 1 := fun i => by
    rw [ht, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith [hm i]
  set c : Fin (k + 1) → ℝ := Fin.cons t fun i => 1 - t * r i with hc
  have c1 : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := by
    refine Fin.cases ⟨t0.le, t1⟩ fun i => ?_
    simp only [hc, Fin.cons_succ]
    exact ⟨by linarith [tr i], by linarith [mul_nonneg t0.le (r0 i)]⟩
  refine ⟨c, c1, ?_, fun u v hu => ?_⟩
  · rw [Fin.sum_univ_succ]
    exact add_pos_of_pos_of_nonneg t0 (sum_nonneg fun i _ => (c1 _).1)
  set L' : Fin (k + 1) → Index n := Fin.cons J L with hL'
  have e1 : ∀ ξ, ∑ i, c i * BallsNormal.field h p f ξ (L' i) = ∑ A, (∑ i, c i * full h p f (L' i) A) * ξ A := fun ξ => by
    simp only [field_full, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun A _ => sum_congr rfl fun i _ => by ring
  simp only [e1]
  refine (form_chernoff _ _ u hu).trans ?_
  have var : ∑ A, (∑ i, c i * full h p f (L' i) A) ^ 2 = ∑ i, ∑ j, c i * c j * rho h p f (shared (L' i) (L' j)) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← full_cov, mul_sum]; exact sum_congr rfl fun A _ => by ring
  have sym : ∀ I J : Index n, shared I J = shared J I := fun I J => by
    unfold shared; rw [inter_comm]; simp only [eq_comm]
  have var2 : ∑ i, ∑ j, c i * c j * rho h p f (shared (L' i) (L' j)) =
      t ^ 2 + 2 * t * ∑ i, (1 - t * r i) * r i + ∑ i, (1 - t * r i) ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := k), hc, hL', Fin.cons_zero, Fin.cons_succ]
    rw [shared_self hJ, rho_full p0 p1 hf, sum_add_distrib]
    have a1 : ∀ i, ∑ j, (1 - t * r i) * (1 - t * r j) * rho h p f (shared (L i) (L j)) = (1 - t * r i) ^ 2 := fun i => by
      rw [sum_eq_single i]
      · rw [shared_self (hL i), rho_full p0 p1 hf]; ring
      · intro j _ hj; rw [d i j hj.symm, rho_zero, mul_zero]
      · simp
    simp only [a1]
    have a2 : ∑ i, t * (1 - t * r i) * rho h p f (shared J (L i)) = t * ∑ i, (1 - t * r i) * r i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [hr]; ring
    have a3 : ∑ i, (1 - t * r i) * t * rho h p f (shared (L i) J) = t * ∑ i, (1 - t * r i) * r i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [hr, sym (L i) J]; ring
    rw [a2, a3]; ring
  have cs : ∑ i, c i = t + ∑ i, (1 - t * r i) := by rw [Fin.sum_univ_succ]; simp only [hc, Fin.cons_zero, Fin.cons_succ]
  have total : 2 * ∑ i, c i - ∑ i, ∑ j, c i * c j * rho h p f (shared (L' i) (L' j)) =
      k + 1 - ((1 - t) ^ 2 + ∑ i, (2 * t * r i - t ^ 2 * r i ^ 2)) := by
    rw [cs, var2]
    have : ∑ i, (2 * t * r i - t ^ 2 * r i ^ 2) = k - (2 * ∑ i, (1 - t * r i) - 2 * t * ∑ i, (1 - t * r i) * r i - ∑ i, (1 - t * r i) ^ 2) := by
      have : (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      rw [this, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have ls := loss r0 hm
  have st : ∑ i, 2 * r i / (1 + r i) ≤ (∑ i, shared J (L i) : ℕ) / h - 1 / (h : ℝ) ^ 2 := by
    refine (sum_le_sum fun i _ => strict p0 p1 hf (s i)).trans ?_
    rw [sum_sub_distrib]; push_cast; rw [sum_div]
    refine sub_le_sub_left ?_ _
    refine le_trans ?_ (single_le_sum (fun i _ => ?_) (mem_univ i0))
    · rw [ite_eq_right hi0]
    · split_ifs <;> positivity
  rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp, var]
  have fin : (k : ℝ) + 1 - (∑ i, shared J (L i) : ℕ) / h + 1 / (h : ℝ) ^ 2 ≤
      2 * ∑ i, c i - ∑ i, ∑ j, c i * c j * rho h p f (shared (L' i) (L' j)) := by rw [total]; linarith
  have := mul_le_mul_of_nonneg_left fin (by positivity : 0 ≤ u ^ 2 / 2)
  nlinarith

end BallsGumbel
