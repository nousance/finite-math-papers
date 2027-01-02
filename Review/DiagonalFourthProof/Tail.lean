module

public import Review.DiagonalFourthProof.Combine
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-! # Tails for a family of balanced sign vectors -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset
open scoped Classical

variable {κ α X : Type} [Fintype κ] [Fintype α] [DecidableEq α] [Fintype X] [DecidableEq X]

/-- Codes as pairs of a numbering and an orientation. -/
def splitCode (I : X → Finset α) (k : X → ℕ) :
    (∀ a, Code (I a) (k a)) ≃ (∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})) × ((Σ a, Fin (k a)) → Bool) where
  toFun x := (fun a => (x a).1, fun q => (x q.1).2 q.2)
  invFun y a := (y.1 a, fun j => y.2 ⟨a, j⟩)
  left_inv x := rfl
  right_inv y := rfl

set_option maxHeartbeats 2000000 in
theorem block_tail (hw : HansonWright) : ∃ C : ℝ, 0 < C ∧ ∀ (κ α X : Type) [Fintype κ] [Fintype α] [DecidableEq α] [Fintype X] [DecidableEq X]
    (G : κ → α → ℝ) (I : X → Finset α) (k : X → ℕ), (∀ a, #(I a) = 2 * k a) → ∀ (μ Φ p R u : ℝ), 0 < μ → (∀ l l', |gram G l l'| ≤ μ) →
    ∑ l, ∑ l', gram G l l' ^ 2 ≤ Φ → 0 ≤ p → (∀ x : α → ℝ, ∑ i, (∑ l, G i l * x l) ^ 2 ≤ p * ∑ l, x l ^ 2) →
    0 < R → ∑ a, 2 * (k a : ℝ) ≤ R → 1 ≤ u →
    (#((Fintype.piFinset fun a => (I a).powersetCard (k a)).filter fun A =>
      C * (Real.sqrt (Fintype.card X * Φ * u) + Real.sqrt (μ ^ 2 * R * u) + (u + Fintype.card X) * p) < |quad G I A|) : ℝ) ≤
      4 * Real.exp (-u) * #(Fintype.piFinset fun a => (I a).powersetCard (k a)) := by
  obtain ⟨c, c0, h⟩ := hw
  refine ⟨Real.sqrt (4 / c) + 2 / c + 24, by positivity, ?_⟩
  intro κ α X _ _ _ _ _ G I k hI μ Φ p R u μ0 hμ hΦ p0 hp R0 hR u1
  have u0 : 0 ≤ u := by linarith
  have Φ0 : 0 ≤ Φ := le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hΦ
  set r : ℝ := ((Fintype.card X : ℕ) : ℝ) with hr
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  set θ := (Real.sqrt (4 / c) + 2 / c + 24) * (Real.sqrt (r * Φ * u) + Real.sqrt (μ ^ 2 * R * u) + (u + r) * p) with hθ
  set t1 := Real.sqrt (u / c * (4 * r * Φ)) + u / c * (2 * p) with ht1
  set t2 := Real.sqrt (128 * μ ^ 2 * R * u) with ht2
  have thr : t1 + 2 * t2 + 2 * (r * p) ≤ θ := by
    have a1 : Real.sqrt (u / c * (4 * r * Φ)) = Real.sqrt (4 / c) * Real.sqrt (r * Φ * u) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have a2 : t2 ≤ 12 * Real.sqrt (μ ^ 2 * R * u) := by
      rw [ht2, show 128 * μ ^ 2 * R * u = 128 * (μ ^ 2 * R * u) by ring, Real.sqrt_mul (by norm_num)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_iff.2; norm_num
    have b1 := Real.sqrt_nonneg (4 / c)
    have b2 := Real.sqrt_nonneg (r * Φ * u)
    have b3 := Real.sqrt_nonneg (μ ^ 2 * R * u)
    have b4 : 0 ≤ 2 / c := by positivity
    have b5 : 0 ≤ u * p := mul_nonneg u0 p0
    have b6 : 0 ≤ r * p := mul_nonneg r0 p0
    have b7 : u / c * (2 * p) = 2 / c * (u * p) := by ring
    rw [ht1, a1, b7, hθ]
    nlinarith [mul_nonneg b1 b3, mul_nonneg b1 b5, mul_nonneg b1 b6, mul_nonneg b4 b2, mul_nonneg b4 b3, mul_nonneg b4 b6]
  let E := ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})
  let O := (Σ a, Fin (k a)) → Bool
  let dev1 : E → O → ℝ := fun e ε => ∑ b, (∑ q, big G e b q * sg (ε q)) ^ 2 - ∑ b, ∑ q, big G e b q ^ 2
  let dev2 : E → ℝ := fun e => ∑ a, (paired (gram G) (e a) - avg (paired (gram G) (I := I a) (k := k a)))
  have T1 : ∀ e : E, (#{ε : O | t1 < |dev1 e ε|} : ℝ) ≤ 2 * Real.exp (-u) * Fintype.card O := by
    intro e
    have q := hanson c0 h (big G e) (f := 4 * r * Φ) (p := 2 * p) (u := u) (by positivity) (by positivity) u0 (big_frob hΦ e) (big_op hp e)
    convert q
  have T2 : (#{e : E | t2 < |dev2 e|} : ℝ) ≤ 2 * Real.exp (-u) * Fintype.card E := pairing_tail μ0 hμ I k hI R0 hR u0
  have mean : ∀ a, |avg (fun e : Fin (k a) × Bool ≃ {l // l ∈ I a} => paired (gram G) e)| ≤ p := by
    intro a
    have sq : ∑ l ∈ I a, ∑ l' ∈ I a, gram G l l' = ∑ i, (∑ l ∈ I a, G i l) ^ 2 := by
      unfold gram
      rw [sum_congr rfl fun l _ => sum_comm, sum_comm]
      apply sum_congr rfl; intro i _
      rw [pow_two, sum_mul]; exact sum_congr rfl fun l _ => by rw [mul_sum]
    have one : ∀ l, gram G l l ≤ p := by
      intro l
      have := hp fun l' => if l' = l then 1 else 0
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_iff, zero_pow] at this
      unfold gram; simpa [pow_two] using this
    have n2 : ((#(I a) : ℕ) : ℝ) = 2 * k a := by rw [hI]; push_cast; rfl
    have := paired_mean (A := gram G) (hI a) (T := p) (by rw [sq]; exact sum_nonneg fun _ _ => sq_nonneg _) (by
        rw [sq]
        have := hp fun l => if l ∈ I a then 1 else 0
        simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_iff, zero_pow, sum_const, nsmul_eq_mul] at this
        rw [n2] at this; linarith)
      (sum_nonneg fun l _ => sum_nonneg fun i _ => mul_self_nonneg _) (by
        refine (sum_le_sum fun l _ => one l).trans (le_of_eq ?_)
        rw [sum_const, nsmul_eq_mul, n2])
    rwa [max_eq_left p0] at this
  have val : ∀ x : ∀ a, Code (I a) (k a), |quad G I fun a => half (x a)| ≤
      |dev1 (splitCode I k x).1 (splitCode I k x).2| + 2 * |dev2 (splitCode I k x).1| + 2 * (r * p) := by
    intro x
    have e : quad G I (fun a => half (x a)) = dev1 (splitCode I k x).1 (splitCode I k x).2 - 2 * dev2 (splitCode I k x).1 -
        2 * ∑ a, avg (paired (gram G) (I := I a) (k := k a)) := by
      rw [quad_code]
      simp only [dev1, dev2, big_sum, big_sq, sum_sub_distrib]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [splitCode, Equiv.coe_fn_mk]; ring
    have m : |∑ a, avg (paired (gram G) (I := I a) (k := k a))| ≤ r * p := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => mean a).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [e]
    set A := dev1 (splitCode I k x).1 (splitCode I k x).2
    set B := dev2 (splitCode I k x).1
    set D := ∑ a, avg (paired (gram G) (I := I a) (k := k a))
    calc |A - 2 * B - 2 * D| ≤ |A - 2 * B| + |2 * D| := abs_sub _ _
      _ ≤ |A| + |2 * B| + |2 * D| := by linarith [abs_sub A (2 * B)]
      _ ≤ _ := by rw [abs_mul 2 B, abs_mul 2 D, abs_two]; linarith
  have cC : (Fintype.card (∀ a, Code (I a) (k a)) : ℝ) = Fintype.card E * Fintype.card O := by
    rw [Fintype.card_congr (splitCode I k), Fintype.card_prod]; push_cast; rfl
  have bad : (#{x : ∀ a, Code (I a) (k a) | θ < |quad G I fun a => half (x a)|} : ℝ) ≤ 4 * Real.exp (-u) * (Fintype.card E * Fintype.card O) := by
    have sub : (univ.filter fun x : ∀ a, Code (I a) (k a) => θ < |quad G I fun a => half (x a)|).map (splitCode I k).toEmbedding ⊆
        (univ : Finset E).biUnion (fun e => (univ.filter fun ε : O => t1 < |dev1 e ε|).map ⟨fun ε => (e, ε), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
          (univ.filter fun e : E => t2 < |dev2 e|) ×ˢ (univ : Finset O) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      have hx := (mem_filter.1 hx).2
      have v := val x
      rw [mem_union, mem_biUnion, mem_product, mem_filter]
      by_cases c1 : t1 < |dev1 (splitCode I k x).1 (splitCode I k x).2|
      · left
        exact ⟨(splitCode I k x).1, mem_univ _, mem_map.2 ⟨(splitCode I k x).2, mem_filter.2 ⟨mem_univ _, c1⟩, rfl⟩⟩
      · right
        refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
        change t2 < |dev2 (splitCode I k x).1|
        by_contra c2
        linarith
    have c1 := (card_le_card sub).trans (card_union_le _ _)
    rw [card_map, card_product, card_univ] at c1
    have c2 := (Nat.cast_le (α := ℝ)).2 (c1.trans (Nat.add_le_add_right card_biUnion_le _))
    push_cast at c2
    simp only [card_map] at c2
    have c3 := sum_le_sum fun e (_ : e ∈ (univ : Finset E)) => T1 e
    rw [sum_const, card_univ, nsmul_eq_mul] at c3
    have c4 := mul_le_mul_of_nonneg_right T2 (Nat.cast_nonneg (Fintype.card O) : (0 : ℝ) ≤ Fintype.card O)
    linarith
  have cd := codes I k hI fun A => θ < |quad G I A|
  have cd' : (#((Fintype.piFinset fun a => (I a).powersetCard (k a)).filter fun A => θ < |quad G I A|) : ℝ) * (Fintype.card E * Fintype.card O) =
      #{x : ∀ a, Code (I a) (k a) | θ < |quad G I fun a => half (x a)|} * #(Fintype.piFinset fun a => (I a).powersetCard (k a)) := by
    rw [← cC]; exact_mod_cast cd
  have P0 : (0 : ℝ) < Fintype.card E * Fintype.card O := by
    rw [← cC]
    have : Nonempty (∀ a, Code (I a) (k a)) := ⟨fun a => (has_code (hI a) (powersetCard_nonempty.2 (by rw [hI]; omega) : ((I a).powersetCard (k a)).Nonempty).choose_spec).choose⟩
    exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ P0
  rw [cd']
  have := mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg #(Fintype.piFinset fun a => (I a).powersetCard (k a)) : (0 : ℝ) ≤ _)
  linarith

end DiagonalFourth
