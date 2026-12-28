module

public import Review.MarginLoopsProof.Words
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Averaging over the column permutations -/

noncomputable section
namespace MarginLoops
open Finset MarginLoops.Answer
open scoped Nat Classical

variable {n : ℕ}

/-! ## The ratio of the two bounds -/

lemma log_factorial_le {d : ℕ} (hd : 1 ≤ d) : Real.log (d ! : ℝ) ≤ (d + 1) * Real.log d - d + 1 := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd
    have d1 : (0 : ℝ) < d + 1 := by linarith
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul d1.ne' (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d / (d + 1) by positivity)
    rw [Real.log_div d0.ne' d1.ne'] at h
    have h2 : ((d : ℝ) + 1) * (Real.log d - Real.log (d + 1)) ≤ -1 := by
      calc _ ≤ ((d : ℝ) + 1) * (d / (d + 1) - 1) := by gcongr
        _ = -1 := by field_simp; ring
    nlinarith

lemma log_factorial_ge {n : ℕ} (hn : 1 ≤ n) : n * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (x := n) n0.le n
  have := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at this
  linarith

/-- The upper bound exceeds the lower one by a power of n. -/
lemma bounds_ratio {η : ℝ} (hη : 0 < η) {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (dn : d ≤ n) (h : η * n ≤ d) :
    (d ! : ℝ) ^ ((n : ℝ) / d) ≤ (n : ℝ) ^ (3 / η) * ((n ! : ℝ) * ((d : ℝ) / n) ^ n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have f0 : (0 : ℝ) < d ! := by exact_mod_cast Nat.factorial_pos d
  have g0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow f0, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow n0, Real.log_pow, Real.log_div d0.ne' n0.ne']
  have a := log_factorial_le hd
  have b := log_factorial_ge (n := n) (by omega)
  have r0 : 0 ≤ (n : ℝ) / d := by positivity
  have r1 : (n : ℝ) / d ≤ 1 / η := by rw [div_le_div_iff₀ d0 hη]; linarith
  have c : (n : ℝ) / d * Real.log (d ! : ℝ) ≤ n * Real.log d - n + (n / d) * (Real.log d + 1) := by
    calc _ ≤ (n : ℝ) / d * ((d + 1) * Real.log d - d + 1) := by gcongr
      _ = _ := by field_simp; ring
  have l2 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos n2
  have l3 := Real.log_two_gt_d9
  have ld : Real.log d ≤ Real.log n := Real.log_le_log d0 (by exact_mod_cast dn)
  have ld0 : 0 ≤ Real.log d := Real.log_nonneg d1
  have e : (n : ℝ) / d * (Real.log d + 1) ≤ 1 / η * (3 * Real.log n) := by
    apply mul_le_mul r1 (by linarith) (by linarith) (by positivity)
  have e2 : 1 / η * (3 * Real.log n) = 3 / η * Real.log n := by ring
  linarith

/-! ## Permuting the columns -/

/-- The number of tables with a property. -/
def num (P : (Fin n → Fin n → Bool) → Prop) : ℝ := #{Y : Fin n → Fin n → Bool | P Y}

lemma num_eq {P Q : (Fin n → Fin n → Bool) → Prop} {d : DecidablePred P} (h : ∀ Y, P Y ↔ Q Y) :
    (#{Y : Fin n → Fin n → Bool | P Y} : ℝ) = num Q := by
  unfold num; congr 2; ext Y; rw [mem_filter, mem_filter, h]

lemma quotient {L U K x y z w f : ℝ} (L0 : 0 < L) (U0 : 0 < U) (K0 : 0 < K) (f0 : 0 < f) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (w0 : 0 < w) (UL : U ≤ K * L) (e1 : L * y ≤ f * x) (e2 : f * x ≤ U * y) (t1 : L * w ≤ f * z) (t2 : f * z ≤ U * w) :
    K⁻¹ * (y / w) ≤ (x / w) / (z / w) ∧ (x / w) / (z / w) ≤ K * (y / w) := by
  have fz : 0 < f * z := lt_of_lt_of_le (by positivity) t1
  have z1 : 0 < z := pos_of_mul_pos_right fz f0.le
  rw [div_div_div_cancel_right₀ w0.ne']
  constructor
  · rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) z1]
    have h1 : f * (y * z) ≤ f * (x * (w * K)) := by
      calc f * (y * z) = y * (f * z) := by ring
        _ ≤ y * (K * L * w) := mul_le_mul_of_nonneg_left (t2.trans (by gcongr)) y0
        _ = (L * y) * (K * w) := by ring
        _ ≤ (f * x) * (K * w) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 f0
  · rw [← mul_div_assoc, div_le_div_iff₀ z1 w0]
    have h1 : f * (x * w) ≤ f * (K * y * z) := by
      calc f * (x * w) = (f * x) * w := by ring
        _ ≤ (K * L * y) * w := mul_le_mul_of_nonneg_right (e2.trans (by gcongr)) w0.le
        _ = (K * y) * (L * w) := by ring
        _ ≤ (K * y) * (f * z) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 f0

/-- The permutations that turn the diagonal of Y into b. -/
def good (b : Bool) (Y : Fin n → Fin n → Bool) : Finset (Equiv.Perm (Fin n)) := {σ | ∀ i, Y i (σ i) = b}

lemma regular_perm {a c : ℕ} (τ : Equiv.Perm (Fin n)) {Y : Fin n → Fin n → Bool} (h : Regular a c Y) :
    Regular a c fun i j => Y i (τ j) := by
  refine ⟨fun i => ?_, fun j => h.2 (τ j)⟩
  rw [← h.1 i]
  apply card_bij (fun j _ => τ j)
  · intro j hj; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
  · intro j _ j' _ e; exact τ.injective e
  · intro j hj
    exact ⟨τ.symm j, mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 hj).2⟩, by simp⟩

/-- Double counting of pairs of a table and a permutation. -/
lemma average {a : ℕ} (b : Bool) (E : (Fin n → Fin n → Bool) → Prop)
    (hE : ∀ (τ : Equiv.Perm (Fin n)) Y, E Y → E fun i j => Y i (τ j)) :
    ∑ Y : Fin n → Fin n → Bool with Regular a a Y ∧ E Y, #(good b Y) =
      n ! * #{Y : Fin n → Fin n → Bool | Regular a a Y ∧ E Y ∧ Diagonal b Y} := by
  have s : ∀ σ : Equiv.Perm (Fin n), #{Y : Fin n → Fin n → Bool | (Regular a a Y ∧ E Y) ∧ ∀ i, Y i (σ i) = b} =
      #{Y : Fin n → Fin n → Bool | Regular a a Y ∧ E Y ∧ Diagonal b Y} := by
    intro σ
    apply card_nbij' (fun Y i j => Y i (σ j)) (fun Y i j => Y i (σ.symm j))
    · intro Y hY
      obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.1 (mem_coe.1 hY)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, regular_perm σ h1, hE σ Y h2, h3⟩)
    · intro Y hY
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hY)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨regular_perm σ.symm h1, hE σ.symm Y h2⟩, fun i => by simpa using h3 i⟩)
    · intro Y _; funext i j; simp
    · intro Y _; funext i j; simp
  calc _ = ∑ Y : Fin n → Fin n → Bool with Regular a a Y ∧ E Y, ∑ σ : Equiv.Perm (Fin n), if ∀ i, Y i (σ i) = b then 1 else 0 := by
        apply sum_congr rfl; intro Y _; unfold good; rw [card_filter]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ Y : Fin n → Fin n → Bool with Regular a a Y ∧ E Y, if ∀ i, Y i (σ i) = b then 1 else 0 :=
        sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), #{Y : Fin n → Fin n → Bool | Regular a a Y ∧ E Y ∧ Diagonal b Y} := by
        apply sum_congr rfl; intro σ _
        rw [← s σ, ← card_filter, filter_filter]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- The bounds hold for every table and both diagonals. -/
lemma good_bounds (cited : MatchingBounds) {a : ℕ} (b : Bool) (ha : 1 ≤ a) (han : a < n) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ min a (n - a) ≤ d ∧ ∀ Y : Fin n → Fin n → Bool, Regular a a Y →
      (n ! : ℝ) * ((d : ℝ) / n) ^ n ≤ #(good b Y) ∧ (#(good b Y) : ℝ) ≤ (d ! : ℝ) ^ ((n : ℝ) / d) := by
  cases b with
  | true => exact ⟨a, ha, han.le, min_le_left _ _, fun Y hY => cited n a ha Y hY⟩
  | false =>
    refine ⟨n - a, by omega, by omega, min_le_right _ _, fun Y hY => ?_⟩
    have R : Regular (n - a) (n - a) fun i j => !Y i j := by
      have c : ∀ x : Fin n → Bool, #{j | x j = true} = a → #{j | (!x j) = true} = n - a := by
        intro x hx
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => x j = true)
        rw [card_univ, Fintype.card_fin, hx] at this
        have e : #{j | (!x j) = true} = #{j | ¬ x j = true} := by simp only [Bool.not_eq_true, Bool.not_eq_true']
        omega
      exact ⟨fun i => c _ (hY.1 i), fun j => c (fun i => Y i j) (hY.2 j)⟩
    have e : #{σ : Equiv.Perm (Fin n) | ∀ i, (!Y i (σ i)) = true} = #(good false Y) := by
      unfold good; congr 1; ext σ; simp
    have := cited n (n - a) (by omega) _ R
    rw [e] at this
    exact this

theorem Answer.loopless (cited : MatchingBounds) {η : ℝ} (hη : 0 < η) (_ : η ≤ 1 / 2) : ∃ C > (0 : ℝ), ∀ n a : ℕ, 1 ≤ n →
    ∀ p, η ≤ p → p ≤ 1 - η → (a : ℝ) = p * n → ∀ E : (Fin n → Fin n → Bool) → Prop,
      (∀ (τ : Equiv.Perm (Fin n)) Y, E Y → E fun i j => Y i (τ j)) → ∀ b : Bool,
        (n : ℝ) ^ (-C) * pr n a E ≤ cond n a E (Diagonal b) ∧ cond n a E (Diagonal b) ≤ (n : ℝ) ^ C * pr n a E := by
  refine ⟨3 / η, by positivity, fun n a hn p p1 p2 ha E hE b => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have lo : η * n ≤ a := by rw [ha]; gcongr
  have hi : η * n ≤ n - a := by rw [ha]; nlinarith
  have a1 : 1 ≤ a := by
    have : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) lo
    exact_mod_cast this
  have an : a < n := by
    have : 0 < η * n := by positivity
    have : (a : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨d, d1, dn, dm, B⟩ := good_bounds cited b a1 an
  have dη : η * n ≤ d := by
    have : (min a (n - a) : ℕ) ≤ (d : ℝ) := by exact_mod_cast dm
    refine le_trans ?_ this
    rw [Nat.cast_min, Nat.cast_sub an.le]
    exact le_min lo hi
  have ratio := bounds_ratio hη (by omega) d1 dn dη
  set L : ℝ := (n ! : ℝ) * ((d : ℝ) / n) ^ n with hL
  set U : ℝ := (d ! : ℝ) ^ ((n : ℝ) / d) with hU
  have d0 : (0 : ℝ) < d := by exact_mod_cast d1
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have L0 : 0 < L := by positivity
  have U0 : 0 < U := Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos d) _
  -- the averages for E and for all tables
  have both : ∀ E : (Fin n → Fin n → Bool) → Prop, (∀ (τ : Equiv.Perm (Fin n)) Y, E Y → E fun i j => Y i (τ j)) →
      L * num (fun Y => Regular a a Y ∧ E Y) ≤ n ! * num (fun Y => Regular a a Y ∧ E Y ∧ Diagonal b Y) ∧
      (n ! : ℝ) * num (fun Y => Regular a a Y ∧ E Y ∧ Diagonal b Y) ≤ U * num (fun Y => Regular a a Y ∧ E Y) := by
    intro E hE
    have av : (∑ Y : Fin n → Fin n → Bool with Regular a a Y ∧ E Y, (#(good b Y) : ℝ)) =
        n ! * num (fun Y => Regular a a Y ∧ E Y ∧ Diagonal b Y) := by
      rw [← num_eq (fun Y => Iff.rfl)]; exact_mod_cast average b E hE
    rw [← av, ← num_eq (fun Y => Iff.rfl), mul_comm L, mul_comm U, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
    exact ⟨sum_le_sum fun Y hY => (B Y (mem_filter.1 hY).2.1).1, sum_le_sum fun Y hY => (B Y (mem_filter.1 hY).2.1).2⟩
  obtain ⟨e1, e2⟩ := both E hE
  obtain ⟨t1, t2⟩ := both (fun _ => True) fun _ _ _ => trivial
  simp only [true_and, and_true] at t1 t2
  have q1 : pr n a E = num (fun Y => Regular a a Y ∧ E Y) / num (fun Y : Fin n → Fin n → Bool => Regular a a Y) := by
    unfold pr; rw [num_eq fun Y => Iff.rfl, num_eq fun Y => Iff.rfl]
  have q2 : cond n a E (Diagonal b) = num (fun Y => Regular a a Y ∧ E Y ∧ Diagonal b Y) /
      num (fun Y : Fin n → Fin n → Bool => Regular a a Y) / (num (fun Y : Fin n → Fin n → Bool => Regular a a Y ∧ Diagonal b Y) /
        num (fun Y : Fin n → Fin n → Bool => Regular a a Y)) := by
    unfold cond pr; rw [num_eq (Q := fun Y => Regular a a Y ∧ E Y ∧ Diagonal b Y) fun Y => Iff.rfl,
      num_eq (Q := fun Y => Regular a a Y ∧ Diagonal b Y) fun Y => Iff.rfl, num_eq (Q := fun Y => Regular a a Y) fun Y => Iff.rfl]
  rw [q1, q2, Real.rpow_neg n0.le]
  have nn : ∀ P : (Fin n → Fin n → Bool) → Prop, 0 ≤ num P := fun P => Nat.cast_nonneg _
  rcases (nn fun Y => Regular a a Y).eq_or_lt with w0 | w0
  · rw [← w0]; simp
  · exact quotient L0 U0 (Real.rpow_pos_of_pos n0 _) f0 (nn _) (nn _) w0 ratio e1 e2 t1 t2

end MarginLoops
