module

public import Review.SymmTextBlocksProof.Space

@[expose] public section

/-! # A binomial tail bound for independent bits, and counting images -/

noncomputable section
namespace FiniteMath.SymmText
open Finset
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Few disagreements with a fixed pattern on `A` are rare. -/
theorem tail (A : Finset J) (g : J → Bool) :
    ((univ.filter fun ω : J → Bool => 8*(A.filter fun a => ω a ≠ g a).card ≤ A.card).card : ℝ) ≤
      (2:ℝ)^(Fintype.card J) * (3/4)^A.card := by
  set E := univ.filter fun ω : J → Bool => 8*(A.filter fun a => ω a ≠ g a).card ≤ A.card with hE
  have total : ∑ ω : J → Bool, ∏ a, (if a ∈ A ∧ ω a ≠ g a then (1/4:ℝ) else 1) = (2:ℝ)^(Fintype.card J) * (5/8)^A.card := by
    have h1 := Fintype.prod_sum (fun (a : J) (b : Bool) => if a ∈ A ∧ b ≠ g a then (1/4:ℝ) else 1)
    rw [← h1]
    have h2 : ∀ a : J, (∑ b : Bool, if a ∈ A ∧ b ≠ g a then (1/4:ℝ) else 1) = 2 * (if a ∈ A then 5/8 else 1) := by
      intro a
      rw [Fintype.sum_bool]
      by_cases ha : a ∈ A <;> cases g a <;> simp [ha] <;> norm_num
    rw [prod_congr rfl fun a _ => h2 a, prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const]
  have low : ∀ ω ∈ E, (2:ℝ)^(-(A.card:ℝ)/4) ≤ ∏ a, (if a ∈ A ∧ ω a ≠ g a then (1/4:ℝ) else 1) := by
    intro ω hω
    have h1 := (mem_filter.1 hω).2
    have h2 : ∏ a, (if a ∈ A ∧ ω a ≠ g a then (1/4:ℝ) else 1) = (1/4)^(A.filter fun a => ω a ≠ g a).card := by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      congr 2; ext a; simp
    have h3 : (1/4:ℝ) = (2:ℝ)^(-2:ℝ) := by rw [Real.rpow_neg two_pos.le]; norm_num
    rw [h2, ← Real.rpow_natCast, h3, ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (8:ℝ)*(A.filter fun a => ω a ≠ g a).card ≤ A.card := by exact_mod_cast h1
    linarith
  have h1 : (E.card : ℝ) * (2:ℝ)^(-(A.card:ℝ)/4) ≤ (2:ℝ)^(Fintype.card J) * (5/8)^A.card := by
    rw [← total]
    calc (E.card : ℝ) * (2:ℝ)^(-(A.card:ℝ)/4) = ∑ _ω ∈ E, (2:ℝ)^(-(A.card:ℝ)/4) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ E, ∏ a, (if a ∈ A ∧ ω a ≠ g a then (1/4:ℝ) else 1) := sum_le_sum low
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => prod_nonneg fun a _ => by split <;> norm_num
  have root : (2:ℝ)^((A.card:ℝ)/4) ≤ (6/5)^A.card := by
    have h2 : (2:ℝ)^(1/4:ℝ) ≤ 6/5 := by
      refine (pow_le_pow_iff_left₀ (n := 4) (by positivity) (by norm_num) (by norm_num)).1 ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num
    calc (2:ℝ)^((A.card:ℝ)/4) = ((2:ℝ)^(1/4:ℝ))^A.card := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
      _ ≤ _ := by gcongr
  have e : (E.card : ℝ) = (E.card : ℝ) * (2:ℝ)^(-(A.card:ℝ)/4) * (2:ℝ)^((A.card:ℝ)/4) := by
    rw [mul_assoc, ← Real.rpow_add two_pos, show -(A.card:ℝ)/4 + (A.card:ℝ)/4 = 0 by ring, Real.rpow_zero, mul_one]
  rw [e]
  calc _ ≤ ((2:ℝ)^(Fintype.card J) * (5/8)^A.card) * (6/5)^A.card := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

/-- The same for the sum of each bit of `A` and a partner outside `A`. -/
theorem tail_pair (A : Finset J) (g : J → Bool) (p : J → J) (hp : ∀ a ∈ A, p a ∉ A) :
    ((univ.filter fun ω : J → Bool => 8*(A.filter fun a => (ω a ^^ ω (p a)) ≠ g a).card ≤ A.card).card : ℝ) ≤
      (2:ℝ)^(Fintype.card J) * (3/4)^A.card := by
  let Φ : (J → Bool) → J → Bool := fun ω a => if a ∈ A then (ω a ^^ ω (p a)) else ω a
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Φ ?_ ?_)) (tail A g)
  · intro ω hω
    have h := (mem_filter.1 (mem_coe.1 hω)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have : (A.filter fun a => Φ ω a ≠ g a) = A.filter fun a => (ω a ^^ ω (p a)) ≠ g a :=
      filter_congr fun a ha => by simp only [Φ, ha, if_true]
    rw [this]; exact h
  · intro ω _ ω' _ h
    have out : ∀ a, a ∉ A → ω a = ω' a := fun a ha => by
      have := congrFun h a
      simpa only [Φ, ha, if_false] using this
    funext a
    by_cases ha : a ∈ A
    · have h1 := congrFun h a
      simp only [Φ, ha, if_true] at h1
      rw [out _ (hp a ha)] at h1
      revert h1; cases ω a <;> cases ω' a <;> cases ω' (p a) <;> simp
    · exact out a ha

/-- Half of the bit patterns give at least `2^(|F|-1)` different objects when the object fixes the
bits in `F`. -/
theorem image_count {Z : Type} [DecidableEq Z] (X : (J → Bool) → Z) (F : Finset J)
    (hX : ∀ ω ω', X ω = X ω' → ∀ a ∈ F, ω a = ω' a) (G : Finset (J → Bool)) (hG : 2^(Fintype.card J) ≤ 2*G.card) :
    2^F.card ≤ 2*(G.image X).card := by
  have fib : ∀ z ∈ G.image X, (G.filter fun ω => X ω = z).card ≤ 2^(Fᶜ).card := by
    intro z _
    calc _ ≤ Fintype.card ((Fᶜ : Finset J) → Bool) := by
          rw [← card_univ]
          refine card_le_card_of_injOn (fun ω (a : (Fᶜ : Finset J)) => ω a.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro ω hω ω' hω' h
          have e : X ω = X ω' := (mem_filter.1 (mem_coe.1 hω)).2.trans (mem_filter.1 (mem_coe.1 hω')).2.symm
          funext a
          by_cases ha : a ∈ F
          · exact hX _ _ e a ha
          · exact congrFun h ⟨a, mem_compl.2 ha⟩
      _ = _ := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have h1 := card_le_mul_card_image (f := X) G _ fib
  have h2 : F.card + (Fᶜ).card = Fintype.card J := card_add_card_compl F
  rw [← h2, pow_add] at hG
  have h3 : 2^F.card * 2^(Fᶜ).card ≤ (2*(G.image X).card) * 2^(Fᶜ).card := by
    calc _ ≤ 2*G.card := hG
      _ ≤ 2*(2^(Fᶜ).card * (G.image X).card) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- A union bound leaves half of the patterns. -/
theorem half_left {I : Type} (S : Finset I) (bad : I → (J → Bool) → Prop) {q : ℝ}
    (h : ∀ i ∈ S, ((univ.filter (bad i)).card : ℝ) ≤ (2:ℝ)^(Fintype.card J) * q) (hq : S.card * q ≤ 1/2) :
    ∃ G : Finset (J → Bool), (∀ ω ∈ G, ∀ i ∈ S, ¬ bad i ω) ∧ 2^(Fintype.card J) ≤ 2*G.card := by
  refine ⟨univ.filter fun ω : J → Bool => ∀ i ∈ S, ¬ bad i ω, fun ω hω => (mem_filter.1 hω).2, ?_⟩
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (J → Bool))) (fun ω => ∀ i ∈ S, ¬ bad i ω)
  have h2 : (univ.filter fun ω : J → Bool => ¬ ∀ i ∈ S, ¬ bad i ω) ⊆ S.biUnion fun i => univ.filter (bad i) := by
    intro ω hω
    have := (mem_filter.1 hω).2
    push Not at this
    obtain ⟨i, hi, hb⟩ := this
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  have h3 : ((univ.filter fun ω : J → Bool => ¬ ∀ i ∈ S, ¬ bad i ω).card : ℝ) ≤ (2:ℝ)^(Fintype.card J) * (1/2) := by
    calc _ ≤ ((∑ i ∈ S, (univ.filter (bad i)).card : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card h2).trans card_biUnion_le)
      _ ≤ ∑ _i ∈ S, (2:ℝ)^(Fintype.card J) * q := by push_cast; exact sum_le_sum h
      _ = (2:ℝ)^(Fintype.card J) * (S.card * q) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have h4 : Fintype.card (J → Bool) = 2^(Fintype.card J) := by simp
  rw [card_univ, h4] at h1
  have h5 : ((univ.filter fun ω : J → Bool => ∀ i ∈ S, ¬ bad i ω).card : ℝ) +
      (univ.filter fun ω : J → Bool => ¬ ∀ i ∈ S, ¬ bad i ω).card = (2:ℝ)^(Fintype.card J) := by exact_mod_cast h1
  have h6 : (2:ℝ)^(Fintype.card J) ≤ 2*(univ.filter fun ω : J → Bool => ∀ i ∈ S, ¬ bad i ω).card := by linarith
  exact_mod_cast h6

end FiniteMath.SymmText
