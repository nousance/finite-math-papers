module

public import Review.MarginGoodProof.Grid

@[expose] public section

/-! # Arrays that fail one test per coordinate

The tests are triangular modulo two up to even entries, so the top digits of the
coordinates give independent uniform grid phases. -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

variable {r : ℕ} {t : Fin r → ℕ}

/-- Changing the top L digits of every coordinate. -/
def top (L : ℕ) (t : Fin r → ℕ) (h : Fin r → ZMod (2 ^ L)) : Grp t :=
  fun l => ((2 ^ (t l - L) * (h l).val : ℕ) : ZMod (2 ^ t l))

lemma top_phase {L s : ℕ} (hs : L ≤ s) (h : ZMod (2 ^ L)) (a : ZMod (2 ^ s)) :
    ZMod.toAddCircle (((2 ^ (s - L) * h.val : ℕ) : ZMod (2 ^ s)) * a) =
      ZMod.toAddCircle (((a.val : ℕ) : ZMod (2 ^ L)) * h) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : NeZero (2 ^ s) := ⟨by positivity⟩
  have e1 : ((2 ^ (s - L) * h.val : ℕ) : ZMod (2 ^ s)) * a =
      ((2 ^ (s - L) * h.val * a.val : ℕ) : ZMod (2 ^ s)) := by
    rw [Nat.cast_mul (2 ^ (s - L) * h.val) a.val, ZMod.natCast_zmod_val]
  have e2 : ((a.val : ℕ) : ZMod (2 ^ L)) * h = ((a.val * h.val : ℕ) : ZMod (2 ^ L)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e1, e2, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]
  congr 1
  generalize h.val = x
  generalize a.val = y
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add]
  field_simp

/-- The phases of the tests after a change of top digits. -/
lemma pairing_top {L : ℕ} (hL : ∀ l, L ≤ t l) (v a : Grp t) (h : Fin r → ZMod (2 ^ L)) :
    pairing (v + top L t h) a = pairing v a +
      ZMod.toAddCircle (∑ l, (((a l).val : ℕ) : ZMod (2 ^ L)) * h l) := by
  rw [pairing_add_left, map_sum]
  congr 1
  unfold pairing
  exact sum_congr rfl fun l _ => top_phase (hL l) (h l) (a l)

/-- A matrix equal to the identity modulo two is invertible modulo powers of two. -/
lemma odd_bijective {L : ℕ} (a : Fin r → Fin r → ℕ)
    (ha : ∀ j l, a j l % 2 = if l = j then 1 else 0) :
    Function.Bijective fun (h : Fin r → ZMod (2 ^ L)) j => ∑ l, ((a j l : ℕ) : ZMod (2 ^ L)) * h l := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  rw [← Finite.injective_iff_bijective]
  intro h h' e
  have key : ∀ x : Fin r → ZMod (2 ^ L), (∀ j, ∑ l, ((a j l : ℕ) : ZMod (2 ^ L)) * x l = 0) → x = 0 := by
    intro x hx
    have split : ∀ j, x j = 2 * -(∑ l, ((a j l / 2 : ℕ) : ZMod (2 ^ L)) * x l) := by
      intro j
      have h1 : ∀ l, ((a j l : ℕ) : ZMod (2 ^ L)) =
          (if l = j then 1 else 0) + 2 * ((a j l / 2 : ℕ) : ZMod (2 ^ L)) := by
        intro l
        conv_lhs => rw [← Nat.mod_add_div (a j l) 2, ha]
        push_cast; rfl
      have h2 := hx j
      simp only [h1, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
        ite_true, mul_assoc, ← mul_sum] at h2
      linear_combination h2
    have deep : ∀ k : ℕ, ∃ y : Fin r → ZMod (2 ^ L), ∀ j, x j = 2 ^ k * y j := by
      intro k
      induction k with
      | zero => exact ⟨x, fun j => by simp⟩
      | succ k ih =>
        obtain ⟨y, hy⟩ := ih
        refine ⟨fun j => -(∑ l, ((a j l / 2 : ℕ) : ZMod (2 ^ L)) * y l), fun j => ?_⟩
        rw [split j]
        have : ∑ l, ((a j l / 2 : ℕ) : ZMod (2 ^ L)) * x l =
            2 ^ k * ∑ l, ((a j l / 2 : ℕ) : ZMod (2 ^ L)) * y l := by
          rw [mul_sum]; apply sum_congr rfl; intro l _; rw [hy l]; ring
        rw [this, pow_succ]; ring
    obtain ⟨y, hy⟩ := deep L
    funext j
    have z : ((2 : ZMod (2 ^ L)) ^ L) = 0 := by
      have := ZMod.natCast_self (2 ^ L); push_cast at this; exact this
    rw [hy j, z, zero_mul]; rfl
  have := key (h - h') fun j => by
    have := congrFun e j
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.2 this
  exact sub_eq_zero.1 this

variable {I : Type*} [Fintype I]

/-- The number of arrays failing all tests, compared with all arrays. -/
theorem failed_tests {L b : ℕ} {S : ℝ} (hL2 : 2 ≤ L) (hL : ∀ l, L ≤ t l) (hb : S * 4 ^ L < b + 1)
    (hbI : b ≤ Fintype.card I) (a : Fin r → Grp t)
    (ha : ∀ j l, (a j l).val % 2 = if l = j then 1 else 0) :
    #{v : I → Grp t | ∀ j, ∃ u : T, ∑ i, ‖u + pairing (v i) (a j)‖ ^ 2 < S} *
        ((2 ^ L) ^ r) ^ Fintype.card I ≤
      Fintype.card (I → Grp t) *
        (2 ^ L * 2 ^ Fintype.card I * (4 ^ (Fintype.card I - b) * (2 ^ L) ^ b)) ^ r := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  set X := 2 ^ L * 2 ^ Fintype.card I * (4 ^ (Fintype.card I - b) * (2 ^ L) ^ b) with hX
  let P : (I → Grp t) → Prop := fun v => ∀ j, ∃ u : T, ∑ i, ‖u + pairing (v i) (a j)‖ ^ 2 < S
  have cH : Fintype.card (I → Fin r → ZMod (2 ^ L)) = ((2 ^ L) ^ r) ^ Fintype.card I := by
    simp [ZMod.card]
  -- one coset
  have coset : ∀ v : I → Grp t,
      #{h : I → Fin r → ZMod (2 ^ L) | P (fun i => v i + top L t (h i))} ≤ X ^ r := by
    intro v
    let A : (Fin r → ZMod (2 ^ L)) → Fin r → ZMod (2 ^ L) :=
      fun h j => ∑ l, (((a j l).val : ℕ) : ZMod (2 ^ L)) * h l
    have hA : Function.Bijective A := odd_bijective (fun j l => (a j l).val) ha
    let F : Fin r → Finset (I → ZMod (2 ^ L)) := fun j =>
      {w | ∃ u : T, ∑ i, ‖u + pairing (v i) (a j) + ZMod.toAddCircle (w i)‖ ^ 2 < S}
    calc _ ≤ #(Fintype.piFinset F) := by
          apply card_le_card_of_injOn (fun h j i => A (h i) j)
          · intro h hh
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh
            rw [mem_coe, Fintype.mem_piFinset]
            intro j
            obtain ⟨u, hu⟩ := hh j
            refine mem_filter.2 ⟨mem_univ _, u, ?_⟩
            simp only [pairing_top hL, ← add_assoc] at hu
            exact hu
          · intro h _ h' _ e
            funext i
            apply hA.1
            funext j
            exact congrFun (congrFun e j) i
      _ = ∏ j, #(F j) := Fintype.card_piFinset _
      _ ≤ ∏ _j : Fin r, X := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j _ =>
          close_phases hL2 hb hbI fun i => pairing (v i) (a j)
      _ = X ^ r := by simp
  have avg : #{v : I → Grp t | P v} * Fintype.card (I → Fin r → ZMod (2 ^ L)) =
      ∑ v : I → Grp t, #{h : I → Fin r → ZMod (2 ^ L) | P (fun i => v i + top L t (h i))} := by
    have sw : ∀ h : I → Fin r → ZMod (2 ^ L),
        ∑ v : I → Grp t, (if P (fun i => v i + top L t (h i)) then 1 else 0) = #{v : I → Grp t | P v} := by
      intro h
      rw [card_eq_sum_ones, sum_filter]
      exact Equiv.sum_comp (Equiv.addRight (fun i => top L t (h i))) (fun v => if P v then 1 else 0)
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp only [sw, sum_const, card_univ, smul_eq_mul]
    rw [card_eq_sum_ones, sum_filter, mul_comm]
  rw [← cH]
  refine avg.le.trans ((sum_le_card_nsmul _ _ (X ^ r) fun v _ => coset v).trans ?_)
  rw [smul_eq_mul, card_univ]

end MarginGood
