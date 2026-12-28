module

public import Review.MarginCostProof.Exact
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! # Completing column sums with few distinct rows

One split removes a short block of c rows and duplicates a table of half the
remaining height. The block corrects the parities. The demands stay close to
proportional, so the split can be repeated. -/

noncomputable section
namespace MarginLowRank
open Finset
open scoped Classical

abbrev Row (n : ℕ) := Fin n → Bool

/-- A list of rows with all row sums a and column sums t. -/
def Fills {n : ℕ} (L : List (Row n)) (a : ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ x ∈ L, ∑ j, (x j).toNat = a) ∧ ∀ j, (L.map fun x => (x j).toNat).sum = t j

/-- Any legal demands can be met. This follows from the exact lower count. -/
lemma fill {n a c : ℕ} (ha : 0 < a) (han : a < n) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ c)
    (hs : ∑ j, t j = a * c) : ∃ L : List (Row n), L.length = c ∧ Fills L a t := by
  have h := MarginCost.count_lower ha han c t ht hs
  have pos : 0 < MarginCost.central n a ^ c * ∏ j, ((c.choose (t j) : ℕ) : ℝ) := by
    apply mul_pos
    · apply pow_pos
      have : 0 < n.choose a := Nat.choose_pos han.le
      have : 0 < n - a := by omega
      have : 0 < n := by omega
      unfold MarginCost.central; positivity
    · exact prod_pos fun j _ => by exact_mod_cast Nat.choose_pos (ht j)
  have nz : MarginCost.count c a t ≠ 0 := (pos.trans_le h).ne'
  unfold MarginCost.count at nz
  obtain ⟨Y, -, hY⟩ := exists_ne_zero_of_sum_ne_zero nz
  have hY' : MarginCost.HasSums Y (fun _ => a) t := by
    by_contra h; exact hY (ite_eq_right h)
  refine ⟨List.ofFn Y, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact hY'.1 i
  · intro j
    rw [List.map_ofFn, List.sum_ofFn]
    exact hY'.2 j

/-- A partial sum of prescribed size. -/
lemma partial_sum {n : ℕ} (d : Fin n → ℕ) (D : ℕ) (h : D ≤ ∑ j, d j) :
    ∃ e : Fin n → ℕ, (∀ j, e j ≤ d j) ∧ ∑ j, e j = D := by
  induction n generalizing D with
  | zero => exact ⟨d, fun _ => le_rfl, by simp at h; simp [h]⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨e, he, hs⟩ := ih (fun j => d j.succ) (D - min D (d 0)) (by omega)
    refine ⟨Fin.cons (min D (d 0)) e, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simpa using he j
    · rw [Fin.sum_univ_succ]
      simp [hs]

/-- The smallest and largest admissible sums of one column of the short block. -/
def lo (M c t : ℕ) : ℕ := max (t % 2) (t - (M - c))
def hi (M c t : ℕ) : ℕ := c - lo M c (M - t)

lemma near {M c t : ℕ} (hM : 0 < M) (c0 : 0 < c) (hc : 2 * c ≤ M) (par : 2 ∣ M - c) (ht : t ≤ M) :
    ∃ r, lo M c t ≤ r ∧ r ≤ hi M c t ∧ r % 2 = t % 2 ∧
      c * t ≤ (r + 1) * M ∧ r * M ≤ c * t + M := by
  obtain ⟨d, hd⟩ := par
  have cM : c ≤ M := by omega
  obtain ⟨k, k1, k2⟩ : ∃ k, k * M ≤ c * t ∧ c * t < (k + 1) * M :=
    ⟨c * t / M, Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_self _)⟩
  have kt : k ≤ t := by
    by_contra h
    push Not at h
    have : (t + 1) * M ≤ k * M := Nat.mul_le_mul_right _ h
    have : c * t ≤ M * t := Nat.mul_le_mul_right _ cM
    nlinarith
  have kc : k ≤ c := by
    by_contra h
    push Not at h
    have : (c + 1) * M ≤ k * M := Nat.mul_le_mul_right _ h
    have : c * t ≤ c * M := Nat.mul_le_mul_left _ ht
    nlinarith
  -- the proportional value exceeds the number of ones forced by the height
  have low : t ≤ k + (M - c) + 1 ∧ (t = k + (M - c) + 1 → k + 1 ≤ c) := by
    constructor
    · by_contra h
      push Not at h
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le cM
      have : g = M - c := by omega
      rw [← this] at h
      have : (c * t : ℤ) < (k + 1) * M := by exact_mod_cast k2
      have : (M : ℤ) = t + s := by exact_mod_cast hs
      have : (M : ℤ) = c + g := by exact_mod_cast hg
      have : ((k : ℤ) + g + 2) ≤ t := by exact_mod_cast h
      nlinarith [mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg s)]
    · intro _; omega
  by_cases hp : k % 2 = t % 2
  · refine ⟨k, ?_, ?_, hp, k2.le, by omega⟩
    · unfold lo; omega
    · unfold hi lo; omega
  · have kt' : k + 1 ≤ t := by omega
    have kc' : k + 1 ≤ c := by
      by_contra h
      have e : k = c := by omega
      rw [e] at k1
      have : M ≤ t := by
        exact Nat.le_of_mul_le_mul_left k1 c0
      omega
    refine ⟨k + 1, ?_, ?_, by omega, ?_, ?_⟩
    · unfold lo; omega
    · unfold hi lo; omega
    · calc c * t ≤ (k + 1) * M := k2.le
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · rw [Nat.add_mul]; omega

lemma lo_le {M c t : ℕ} (hM : 0 < M) (hc : 2 * c ≤ M) (ht : t ≤ M) :
    M * lo M c t + c * min t (M - t) ≤ M + c * t := by
  unfold lo
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
  have e : M - t = s := by omega
  rw [e]
  rcases le_total t s with h | h
  · rw [min_eq_left h]
    have : max (t % 2) (t - (M - c)) ≤ 1 := by omega
    have := Nat.mul_le_mul_left M this
    omega
  · rw [min_eq_right h]
    have a1 : c * s ≤ c * t := Nat.mul_le_mul_left _ h
    rcases le_total (t % 2) (t - (M - c)) with g | g
    · rw [max_eq_right g]
      by_cases z : t ≤ M - c
      · rw [Nat.sub_eq_zero_of_le z]; omega
      · obtain ⟨v, hv⟩ : ∃ v, c = s + v := ⟨c - s, by omega⟩
        have : t - (M - c) = v := by omega
        rw [this]
        -- M v + c s ≤ M + c t
        have q : (2 : ℤ) * c ≤ M := by exact_mod_cast hc
        have q1 : (M : ℤ) = t + s := by exact_mod_cast hs
        have q2 : (c : ℤ) = s + v := by exact_mod_cast hv
        have : (M : ℤ) * v + c * s ≤ M + c * t := by
          have : (0 : ℤ) ≤ (M - 2 * c) * s := mul_nonneg (by linarith) (Int.natCast_nonneg s)
          have m0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
          have t1 : (t : ℤ) = M - s := by linarith
          have v1 : (v : ℤ) = c - s := by linarith
          rw [t1, v1]
          nlinarith
        exact_mod_cast this
    · rw [max_eq_left g]
      have : t % 2 ≤ 1 := by omega
      have := Nat.mul_le_mul_left M this
      omega

lemma lo_parity {M c t : ℕ} (par : 2 ∣ M - c) : lo M c t % 2 = t % 2 := by
  obtain ⟨d, hd⟩ := par
  unfold lo; omega

/-- The choice of the short block. -/
lemma split {n a M c : ℕ} (hM : 0 < M) (c0 : 0 < c) (hc : 2 * c ≤ M) (par : 2 ∣ M - c) (t : Fin n → ℕ)
    (ht : ∀ j, t j ≤ M) (hs : ∑ j, t j = a * M)
    (room : n * M ≤ c * ∑ j, min (t j) (M - t j)) :
    ∃ r : Fin n → ℕ, (∀ j, lo M c (t j) ≤ r j ∧ r j ≤ hi M c (t j) ∧ r j % 2 = t j % 2) ∧
      ∑ j, r j = c * a ∧ ∑ j, |(r j : ℤ) * M - c * t j| ≤ 2 * n * M := by
  choose r0 h1 h2 h3 h4 h5 using fun j => near hM c0 hc par (ht j)
  have cM : c ≤ M := by omega
  have close : ∀ j, |(r0 j : ℤ) * M - c * t j| ≤ M := by
    intro j
    have a4 : ((c * t j : ℕ) : ℤ) ≤ ((r0 j + 1) * M : ℕ) := by exact_mod_cast h4 j
    have a5 : ((r0 j * M : ℕ) : ℤ) ≤ (c * t j + M : ℕ) := by exact_mod_cast h5 j
    push_cast at a4 a5
    rw [abs_le]; constructor <;> linarith
  have tot : c * ∑ j, t j = c * a * M := by rw [hs]; ring
  -- sums of the two extreme choices
  have L : ∑ j, lo M c (t j) ≤ c * a := by
    have h : ∑ j, (M * lo M c (t j) + c * min (t j) (M - t j)) ≤ ∑ j, (M + c * t j) :=
      sum_le_sum fun j _ => lo_le hM hc (ht j)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    have : M * ∑ j, lo M c (t j) ≤ M * (c * a) := by
      rw [tot] at h
      calc _ ≤ c * a * M := by omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hM
  have an : a ≤ n := by
    have : a * M ≤ n * M := by
      rw [← hs]
      calc _ ≤ ∑ _j : Fin n, M := sum_le_sum fun j _ => ht j
        _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right this hM
  have L' : ∑ j, lo M c (M - t j) ≤ c * (n - a) := by
    have h : ∑ j, (M * lo M c (M - t j) + c * min (M - t j) (M - (M - t j))) ≤
        ∑ j, (M + c * (M - t j)) := sum_le_sum fun j _ => lo_le hM hc (Nat.sub_le _ _)
    have m : ∀ j, min (M - t j) (M - (M - t j)) = min (t j) (M - t j) := by
      intro j; have := ht j; omega
    have cs : ∑ j, (M - t j) + a * M = n * M := by
      rw [← hs, ← sum_add_distrib]
      calc _ = ∑ _j : Fin n, M := sum_congr rfl fun j _ => Nat.sub_add_cancel (ht j)
        _ = _ := by simp
    simp only [m, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    have cs' : ∑ j, (M - t j) = (n - a) * M := by rw [Nat.sub_mul]; omega
    have : M * ∑ j, lo M c (M - t j) ≤ M * (c * (n - a)) := by
      rw [cs'] at h
      calc _ ≤ c * ((n - a) * M) := by omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hM
  have lohi : ∀ j, lo M c (M - t j) ≤ c := by
    intro j; have := h2 j; have := h1 j; have := ht j
    unfold lo
    obtain ⟨d, hd⟩ := par
    omega
  have H : c * a ≤ ∑ j, hi M c (t j) := by
    have : ∑ j, hi M c (t j) + ∑ j, lo M c (M - t j) = n * c := by
      rw [← sum_add_distrib]
      calc _ = ∑ _j : Fin n, c := sum_congr rfl fun j _ => Nat.sub_add_cancel (lohi j)
        _ = _ := by simp
    have e : c * (n - a) + c * a = n * c := by
      rw [← Nat.mul_add, Nat.sub_add_cancel an, Nat.mul_comm]
    omega
  -- the parity of the total
  have pt : (∑ j, r0 j) % 2 = (c * a) % 2 := by
    have a1 : (∑ j, r0 j) % 2 = (∑ j, t j) % 2 := by
      rw [sum_nat_mod, sum_congr rfl fun j _ => h3 j, ← sum_nat_mod]
    rw [a1, hs]
    obtain ⟨d, hd⟩ := par
    have : M = c + 2 * d := by omega
    rw [this, show a * (c + 2 * d) = c * a + 2 * (a * d) by ring]
    omega
  have hipar : ∀ j, hi M c (t j) % 2 = t j % 2 := by
    intro j
    have a1 := lohi j
    have a2 := lo_parity (t := M - t j) par
    have := ht j
    obtain ⟨d, hd⟩ := par
    unfold hi; omega
  have total0 : |((∑ j, r0 j : ℕ) : ℤ) * M - (c * a : ℕ) * M| ≤ n * M := by
    have : ((∑ j, r0 j : ℕ) : ℤ) * M - (c * a : ℕ) * M = ∑ j, ((r0 j : ℤ) * M - c * t j) := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
      have : (c : ℤ) * ∑ j, (t j : ℤ) = (c * a : ℕ) * M := by exact_mod_cast tot
      rw [this]; push_cast; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin n, (M : ℤ) := sum_le_sum fun j _ => close j
      _ = _ := by simp
  have near0 : ∑ j, |(r0 j : ℤ) * M - c * t j| ≤ n * M := by
    calc _ ≤ ∑ _j : Fin n, (M : ℤ) := sum_le_sum fun j _ => close j
      _ = _ := by simp
  rcases le_total (∑ j, r0 j) (c * a) with up | down
  · obtain ⟨g, hg⟩ : ∃ g, c * a = ∑ j, r0 j + 2 * g := ⟨(c * a - ∑ j, r0 j) / 2, by omega⟩
    have cap : g ≤ ∑ j, (hi M c (t j) - r0 j) / 2 := by
      have : ∑ j, hi M c (t j) = ∑ j, r0 j + 2 * ∑ j, (hi M c (t j) - r0 j) / 2 := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        have := h2 j; have := h3 j; have := hipar j
        omega
      omega
    obtain ⟨q, q1, q2⟩ := partial_sum _ g cap
    refine ⟨fun j => r0 j + 2 * q j, ?_, ?_, ?_⟩
    · intro j
      have := h1 j; have := h2 j; have := h3 j; have := hipar j; have := q1 j
      dsimp only
      refine ⟨by omega, by omega, by omega⟩
    · rw [sum_add_distrib, ← mul_sum, q2, hg]
    · have step : ∑ j, |((r0 j + 2 * q j : ℕ) : ℤ) * M - c * t j| ≤
          ∑ j, (|(r0 j : ℤ) * M - c * t j| + 2 * q j * M) := by
        apply sum_le_sum
        intro j _
        have : ((r0 j + 2 * q j : ℕ) : ℤ) * M - c * t j =
            ((r0 j : ℤ) * M - c * t j) + 2 * q j * M := by push_cast; ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * q j * M)]
      refine step.trans ?_
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      have : ((∑ j, q j : ℕ) : ℤ) = g := by exact_mod_cast q2
      push_cast at this
      rw [this]
      rw [hg] at total0
      push_cast at total0
      have := (abs_le.1 total0).1
      nlinarith
  · obtain ⟨g, hg⟩ : ∃ g, ∑ j, r0 j = c * a + 2 * g := ⟨(∑ j, r0 j - c * a) / 2, by omega⟩
    have cap : g ≤ ∑ j, (r0 j - lo M c (t j)) / 2 := by
      have : ∑ j, r0 j = ∑ j, lo M c (t j) + 2 * ∑ j, (r0 j - lo M c (t j)) / 2 := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        have := h1 j; have := h3 j; have := lo_parity (t := t j) par
        omega
      omega
    obtain ⟨q, q1, q2⟩ := partial_sum _ g cap
    have le2 : ∀ j, 2 * q j ≤ r0 j := by intro j; have := q1 j; omega
    refine ⟨fun j => r0 j - 2 * q j, ?_, ?_, ?_⟩
    · intro j
      have := h1 j; have := h2 j; have := h3 j; have := lo_parity (t := t j) par; have := q1 j
      dsimp only
      refine ⟨by omega, by omega, by omega⟩
    · have : ∑ j, (r0 j - 2 * q j) + 2 * g = ∑ j, r0 j := by
        rw [← q2, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => Nat.sub_add_cancel (le2 j)
      show ∑ j, (r0 j - 2 * q j) = c * a
      omega
    · have step : ∑ j, |((r0 j - 2 * q j : ℕ) : ℤ) * M - c * t j| ≤
          ∑ j, (|(r0 j : ℤ) * M - c * t j| + 2 * q j * M) := by
        apply sum_le_sum
        intro j _
        have : ((r0 j - 2 * q j : ℕ) : ℤ) * M - c * t j =
            ((r0 j : ℤ) * M - c * t j) + -(2 * q j * M) := by
          rw [Nat.cast_sub (le2 j)]; push_cast; ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * q j * M)]
      refine step.trans ?_
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      have : ((∑ j, q j : ℕ) : ℤ) = g := by exact_mod_cast q2
      push_cast at this
      rw [this]
      rw [hg] at total0
      push_cast at total0
      have := (abs_le.1 total0).2
      nlinarith

/-- The buffer lemma. The table has few distinct rows. -/
theorem buffer {n a C : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hC : 2 ≤ C * η)
    (ha : 0 < a) (han : a < n) (M : ℕ) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ M)
    (hs : ∑ j, t j = a * M)
    (room : (η * M - 2) * n ≤ ((∑ j, min (t j) (M - t j) : ℕ) : ℝ)) :
    ∃ L : List (Row n), L.length = M ∧ Fills L a t ∧
      L.toFinset.card ≤ 3 * C + (C + 1) * Nat.log 2 M := by
  induction M using Nat.strong_induction_on generalizing t with
  | _ M ih =>
  have C4 : 4 ≤ C := by
    have : (4 : ℝ) ≤ C := by nlinarith
    exact_mod_cast this
  have n0 : (0 : ℝ) < n := by exact_mod_cast ha.trans han
  by_cases small : M ≤ 3 * C
  · obtain ⟨L, h1, h2⟩ := fill ha han t ht hs
    refine ⟨L, h1, h2, ?_⟩
    have := L.toFinset_card_le
    omega
  push Not at small
  -- the short block has height C or C + 1
  obtain ⟨c, cC, cC', h, hh⟩ : ∃ c, C ≤ c ∧ c ≤ C + 1 ∧ ∃ h, M = c + 2 * h := by
    rcases Nat.even_or_odd' (M - C) with ⟨h, e | e⟩
    · exact ⟨C, le_rfl, by omega, h, by omega⟩
    · exact ⟨C + 1, by omega, le_rfl, h, by omega⟩
  have M0 : 0 < M := by omega
  have m0 : (0 : ℝ) < M := by exact_mod_cast M0
  have hc : 2 * c ≤ M := by omega
  have cr : (C : ℝ) ≤ c := by exact_mod_cast cC
  have hcr : (2 * c : ℝ) ≤ M := by exact_mod_cast hc
  have c0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  set S : ℕ := ∑ j, min (t j) (M - t j) with hS
  have room' : n * M ≤ c * S := by
    have : ((n * M : ℕ) : ℝ) ≤ (c * S : ℕ) := by
      push_cast
      have q : 2 ≤ c * η := hC.trans (by gcongr)
      calc (n : ℝ) * M ≤ c * ((η * M - 2) * n) := by nlinarith [mul_nonneg n0.le m0.le]
        _ ≤ _ := by gcongr
    exact_mod_cast this
  obtain ⟨r, r1, r2, r3⟩ := split M0 (by omega) hc ⟨h, by omega⟩ t ht hs room'
  have base : ∀ j, r j ≤ c ∧ r j ≤ t j ∧ t j - r j ≤ 2 * h ∧ 2 ∣ t j - r j := by
    intro j
    obtain ⟨b1, b2, b3⟩ := r1 j
    have := ht j
    unfold hi lo at b2
    unfold lo at b1
    refine ⟨by omega, by omega, by omega, by omega⟩
  choose s hs2 using fun j => (base j).2.2.2
  have ts : ∀ j, t j = r j + 2 * s j := fun j => by have := base j; have := hs2 j; omega
  have sh : ∀ j, s j ≤ h := fun j => by have := base j; have := hs2 j; omega
  have ss : ∑ j, s j = a * h := by
    have : ∑ j, t j = ∑ j, r j + 2 * ∑ j, s j := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => ts j
    rw [hs, r2, hh] at this
    have e : a * (c + 2 * h) = c * a + 2 * (a * h) := by ring
    omega
  have hhR : (M : ℝ) = c + 2 * h := by exact_mod_cast hh
  have h0 : (0 : ℝ) ≤ h := by positivity
  -- the new demands leave the same room
  have newroom : (η * h - 2) * n ≤ ((∑ j, min (s j) (h - s j) : ℕ) : ℝ) := by
    have pt : ∀ j, (h : ℝ) * (min (t j) (M - t j) : ℕ) ≤
        M * (min (s j) (h - s j) : ℕ) + |(r j : ℝ) * M - c * t j| / 2 := by
      intro j
      have e1 : (t j : ℝ) = r j + 2 * s j := by exact_mod_cast ts j
      have e2 : ((M - t j : ℕ) : ℝ) = M - t j := Nat.cast_sub (ht j)
      have e3 : ((h - s j : ℕ) : ℝ) = h - s j := Nat.cast_sub (sh j)
      have ab := neg_abs_le ((r j : ℝ) * M - c * t j)
      have ab' := le_abs_self ((r j : ℝ) * M - c * t j)
      have m1 : ((min (t j) (M - t j) : ℕ) : ℝ) ≤ t j := by exact_mod_cast min_le_left _ _
      have m2 : ((min (t j) (M - t j) : ℕ) : ℝ) ≤ M - t j := by
        rw [← e2]; exact_mod_cast min_le_right _ _
      have id : (h : ℝ) * t j - M * s j = ((r j : ℝ) * M - c * t j) / 2 := by
        have : (s j : ℝ) = (t j - r j) / 2 := by linarith
        have h2 : (h : ℝ) = (M - c) / 2 := by linarith
        rw [this, h2]; ring
      rcases min_choice (s j) (h - s j) with g | g
      · rw [g]
        have := mul_le_mul_of_nonneg_left m1 h0
        linarith
      · rw [g, e3]
        have := mul_le_mul_of_nonneg_left m2 h0
        linarith
    have sum1 : (h : ℝ) * S ≤ M * ((∑ j, min (s j) (h - s j) : ℕ) : ℝ) + n * M := by
      have r3' : ∑ j, |(r j : ℝ) * M - c * t j| ≤ 2 * n * M := by exact_mod_cast r3
      calc (h : ℝ) * S = ∑ j, (h : ℝ) * (min (t j) (M - t j) : ℕ) := by
            rw [hS, Nat.cast_sum, mul_sum]
        _ ≤ _ := sum_le_sum fun j _ => pt j
        _ = M * ((∑ j, min (s j) (h - s j) : ℕ) : ℝ) + (∑ j, |(r j : ℝ) * M - c * t j|) / 2 := by
            rw [sum_add_distrib, Nat.cast_sum, mul_sum, sum_div]
        _ ≤ _ := by linarith
    have low : (h : ℝ) * ((η * M - 2) * n) ≤ h * S := by gcongr
    have : (M : ℝ) * ((η * h - 2) * n) ≤ M * ((∑ j, min (s j) (h - s j) : ℕ) : ℝ) := by
      have : 2 * (h : ℝ) * n ≤ M * n := by gcongr; linarith
      nlinarith
    exact le_of_mul_le_mul_left this m0
  obtain ⟨L, l1, l2, l3⟩ := ih h (by omega) s sh ss newroom
  obtain ⟨R, q1, q2⟩ := fill ha han r (fun j => (base j).1) (by rw [r2, Nat.mul_comm])
  refine ⟨R ++ (L ++ L), by simp; omega, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_append, or_self] at hx
    rcases hx with hx | hx
    · exact q2.1 x hx
    · exact l2.1 x hx
  · intro j
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, q2.2 j, l2.2 j, ts j]
    ring
  · have hsub : (R ++ (L ++ L)).toFinset = R.toFinset ∪ L.toFinset := by
      ext x; simp
    rw [hsub]
    have a1 := card_union_le R.toFinset L.toFinset
    have a2 := R.toFinset_card_le
    have h1 : 0 < h := by omega
    have lg : Nat.log 2 h + 1 ≤ Nat.log 2 M := by
      rw [← Nat.log_mul_base (by norm_num) h1.ne']
      exact Nat.log_mono_right (by omega)
    have := Nat.mul_le_mul_left (C + 1) lg
    rw [Nat.mul_add] at this
    omega

end MarginLowRank
