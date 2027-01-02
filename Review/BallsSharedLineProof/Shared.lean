module

public import Review.BallsSharedLineProof.Moments
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # The probability of two squares sharing one row -/

noncomputable section
namespace BallsRect
open Finset
open scoped Classical

/-- Rows 0 and 1 against columns 0 and 1, rows 0 and 2 against columns 2 and 3. -/
def shared : Finset (Fin 3 × Fin 4) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (2, 2), (2, 3)}

lemma expose3 {r : ℕ} (S T : Finset (Fin r → ℕ)) :
    #{p ∈ Fintype.piFinset (fun _ : Fin 3 => S) ×ˢ Fintype.piFinset (fun _ : Fin 4 => T) |
      ∀ e ∈ shared, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} = ∑ x ∈ S, (∑ y ∈ S, both T x y ^ 2) ^ 2 := by
  have e : {p ∈ Fintype.piFinset (fun _ : Fin 3 => S) ×ˢ Fintype.piFinset (fun _ : Fin 4 => T) |
      ∀ e ∈ shared, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} =
      (S ×ˢ (S ×ˢ S)).biUnion fun q => ({![q.1, q.2.1, q.2.2]} : Finset (Fin 3 → Fin r → ℕ)) ×ˢ
        Fintype.piFinset fun c : Fin 4 => if c.val < 2
          then {t ∈ T | t ⬝ᵥ q.1 = 0 ∧ t ⬝ᵥ q.2.1 = 0} else {t ∈ T | t ⬝ᵥ q.1 = 0 ∧ t ⬝ᵥ q.2.2 = 0} := by
    ext ⟨X, Y⟩
    simp only [shared, mem_filter, mem_product, Fintype.mem_piFinset, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, mem_biUnion, Prod.exists, Fin.forall_fin_succ, Fin.forall_fin_zero_pi,
      IsEmpty.forall_iff, and_true, dotProduct_comm (X _)]
    constructor
    · rintro ⟨⟨⟨a0, a1, a2⟩, b0, b1, b2, b3⟩, c1, c2, c3, c4, c5, c6, c7, c8⟩
      refine ⟨X 0, X 1, X 2, ⟨a0, a1, a2⟩, ?_, ?_⟩
      · funext c; fin_cases c <;> rfl
      · simp; exact ⟨⟨b0, c1, c3⟩, ⟨b1, c2, c4⟩, ⟨b2, c5, c7⟩, b3, c6, c8⟩
    · rintro ⟨x, y, y', ⟨a0, a1, a2⟩, rfl, h⟩
      simp at h
      obtain ⟨⟨b0, c1, c3⟩, ⟨b1, c2, c4⟩, ⟨b2, c5, c7⟩, b3, c6, c8⟩ := h
      exact ⟨⟨⟨a0, a1, a2⟩, b0, b1, b2, b3⟩, c1, c2, c3, c4, c5, c6, c7, c8⟩
  rw [e, card_biUnion]
  · rw [sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product, sq, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    rw [card_product, card_singleton, one_mul, Fintype.card_piFinset]
    simp [Fin.prod_univ_four, both]; ring
  · intro q _ q' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p h1 h2
    have h1 := mem_singleton.mp (mem_product.mp h1).1
    have h2 := mem_singleton.mp (mem_product.mp h2).1
    rw [h1] at h2
    exact hne (Prod.ext (congrFun h2 0) (Prod.ext (congrFun h2 1) (congrFun h2 2)))

lemma compat_shared {r : ℕ} (S T : Finset (Fin r → ℕ)) : compatible S T shared =
    (∑ x ∈ S, ((∑ y ∈ S, ((both T x y : ℝ) / #T) ^ 2) / #S) ^ 2) / #S := by
  unfold compatible
  rw [expose3]
  push_cast
  rw [mul_comm, ← div_div, sum_div, pow_succ (#S : ℝ) 2, ← div_div, sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp_rw [div_pow]
  rw [← sum_div, div_pow, ← pow_mul]

/-- The shared row takes a letter of the simplex. -/
lemma shared_simplex (r : ℕ) : compatible (A r) (Q r) shared =
    ((((r : ℝ) + 4) / (4 * (r + 1))) ^ 2 + r * ((r + 7) / (16 * (r + 1))) ^ 2) / (r + 1) := by
  rw [compat_shared, card_A]
  have d (x : Fin r → ℕ) (i : Fin r) : x ⬝ᵥ (Pi.single i 1 : Fin r → ℕ) = x i := by simp
  have e00 := both_Q (r := r) 0 0 ∅ (by simp)
  have e0 (i : Fin r) := both_Q (r := r) 0 (Pi.single i 1) {i} (fun x => by simp [d])
  have e1 (i : Fin r) := both_Q (r := r) (Pi.single i 1) 0 {i} (fun x => by simp [d])
  have e2' (i i' : Fin r) : ((both (Q r) (Pi.single i 1) (Pi.single i' 1) : ℝ) / #(Q r)) ^ 2 =
      1 / 16 + if i = i' then 3 / 16 else 0 := by
    rw [both_Q (r := r) (Pi.single i 1) (Pi.single i' 1) {i, i'} (fun x => by simp [d])]
    by_cases h : i = i'
    · subst h; norm_num
    · rw [card_pair h]; simp only [h, if_false, add_zero]; norm_num
  simp_rw [sum_A, e2', e00, e0, e1, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  simp only [card_empty, card_singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma sum_square (u : ℕ) : ∑ k ∈ range (u + 1), (u.choose k : ℝ) * (1 + k) ^ 2 =
    2 ^ u * (((u : ℝ) + 1) * (u + 4) / 4) := by
  have h : Ex u (1 / 2) (fun k => (1 + (k : ℝ)) ^ 2) = ((u : ℝ) + 1) * (u + 4) / 4 := by
    have : (fun k : ℕ => (1 + (k : ℝ)) ^ 2) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 +
      (2 : ℝ) * (k : ℝ) ^ 1 + (1 : ℝ) * (k : ℝ) ^ 2 := by funext k; ring
    simp only [this, Ex_add, Ex_mul, Ex0, Ex1, Ex2]; ring
  rw [← h, Ex, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ u := by rw [mem_range] at hk; omega
  have : (2 : ℝ) ^ u * ((1 / 2) ^ k * (1 / 2) ^ (u - k)) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk', ← mul_pow]; norm_num
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  linear_combination -(u.choose k : ℝ) * (1 + k) ^ 2 * this

def zero {r : ℕ} (y : Fin r → ℕ) : Finset (Fin r) := {i | y i = 0}

/-- Vectors with a given zero set. -/
lemma zero_sum {r : ℕ} (g : Finset (Fin r) → ℝ) : ∑ y ∈ Q r, g (zero y) = ∑ K, g K := by
  refine sum_bij' (fun y _ => zero y) (fun K _ i => if i ∈ K then 0 else 1) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact mem_univ _
  · intro K _; simp only [Q, Fintype.mem_piFinset]; intro i; split_ifs <;> simp
  · intro y hy
    funext i
    have := Fintype.mem_piFinset.mp hy i
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h <;> simp [zero, h]
  · intro K _; ext i; simp [zero]
  · intro y _; rfl

lemma inner_cube {r : ℕ} (x : Fin r → ℕ) : ∑ y ∈ Q r, (both (A r) x y : ℝ) ^ 2 =
    2 ^ r * (((#(zero x) : ℝ) + 1) * (#(zero x) + 4) / 4) := by
  have h1 (y : Fin r → ℕ) : zeros x y = zero x ∩ zero y := by ext i; simp [zeros, zero]
  simp_rw [both_A, h1]
  rw [zero_sum (fun K => (((1 + #(zero x ∩ K) : ℕ) : ℝ)) ^ 2)]
  set Z := zero x
  have fib (S : Finset (Fin r)) (hS : S ∈ Z.powerset) :
      #{K : Finset (Fin r) | Z ∩ K = S} = 2 ^ (r - #Z) := by
    have : ({K : Finset (Fin r) | Z ∩ K = S} : Finset _) = Zᶜ.powerset.image (S ∪ ·) := by
      rw [mem_powerset] at hS
      ext K
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
      constructor
      · rintro rfl
        refine ⟨K \ Z, fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2, ?_⟩
        ext i; simp; tauto
      · rintro ⟨W, hW, rfl⟩
        ext i
        have a := @hS i
        have b := fun h : i ∈ W => mem_compl.mp (hW h)
        simp; tauto
    rw [this, card_image_of_injOn, card_powerset, card_compl, Fintype.card_fin]
    rw [mem_powerset] at hS
    intro W hW W' hW' h
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hW hW'
    ext i
    have h' := Finset.ext_iff.mp h i
    have a := @hS i
    have b := fun h : i ∈ W => mem_compl.mp (hW h)
    have b' := fun h : i ∈ W' => mem_compl.mp (hW' h)
    simp at h'; tauto
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := Z.powerset) (g := fun K => Z ∩ K)
    (fun K _ => mem_powerset.mpr inter_subset_left)]
  rw [sum_congr rfl fun S hS => by
    rw [sum_congr rfl fun K hK => by rw [(mem_filter.mp hK).2], sum_const, fib S hS]]
  rw [sum_powerset_apply_card (fun k : ℕ => (2 ^ (r - #Z)) • (((1 + k : ℕ) : ℝ)) ^ 2)]
  have hZ : #Z ≤ r := by simpa using card_le_univ Z
  have s := sum_square #Z
  have p : (2 : ℝ) ^ r = 2 ^ (r - #Z) * 2 ^ #Z := by rw [← pow_add, Nat.sub_add_cancel hZ]
  rw [p, mul_assoc, ← s, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [nsmul_eq_mul]; push_cast; ring

/-- The shared row takes a letter of the cube. -/
lemma shared_cube (r : ℕ) : compatible (Q r) (A r) shared =
    Ex r (1 / 2) (fun u => (((u : ℝ) + 1) * (u + 4) / (4 * (r + 1) ^ 2)) ^ 2) := by
  rw [compat_shared, card_A, card_Q]
  have e (x : Fin r → ℕ) : (∑ y ∈ Q r, ((both (A r) x y : ℝ) / (r + 1 : ℕ)) ^ 2) / (2 ^ r : ℕ) =
      ((#(zero x) : ℝ) + 1) * (#(zero x) + 4) / (4 * (r + 1) ^ 2) := by
    simp_rw [div_pow]
    rw [← sum_div, inner_cube]; push_cast; field_simp
  simp_rw [e]
  rw [zero_sum (fun K => (((#K : ℝ) + 1) * (#K + 4) / (4 * (r + 1) ^ 2)) ^ 2), ← powerset_univ,
    sum_powerset_apply_card (fun k : ℕ => (((k : ℝ) + 1) * (k + 4) / (4 * ((r : ℝ) + 1) ^ 2)) ^ 2),
    card_univ, Fintype.card_fin, Ex, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := by rw [mem_range] at hk; omega
  have : (2 : ℝ) ^ r * ((1 / 2) ^ k * (1 / 2) ^ (r - k)) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk', ← mul_pow]; norm_num
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, nsmul_eq_mul]
  push_cast
  rw [div_eq_iff (by positivity)]
  linear_combination -(r.choose k : ℝ) * (((k : ℝ) + 1) * (k + 4) / (4 * (r + 1) ^ 2)) ^ 2 * this

theorem shared_value (r : ℕ) : P r shared = f r := by
  have h : Ex r (1 / 2) (fun u => (((u : ℝ) + 1) * (u + 4) / (4 * (r + 1) ^ 2)) ^ 2) =
      1 / (16 * (r + 1) ^ 4) * Ex r (1 / 2) (fun k => (16 : ℝ) * (k : ℝ) ^ 0 + (40 : ℝ) * (k : ℝ) ^ 1 +
        (33 : ℝ) * (k : ℝ) ^ 2 + (10 : ℝ) * (k : ℝ) ^ 3 + (1 : ℝ) * (k : ℝ) ^ 4) := by
    rw [← Ex_mul]; congr 1; funext u; field_simp; ring
  rw [P, shared_simplex, shared_cube, h]
  simp only [Ex_add, Ex_mul, Ex0, Ex1, Ex2, Ex3, Ex4]
  unfold f
  field_simp
  ring

end BallsRect
