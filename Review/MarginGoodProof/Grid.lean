module

public import Review.MarginGoodProof.Parity

@[expose] public section

/-! # Grid phases close to a common shift

Independent uniform phases on a translate of the grid of mesh 2^(-L) are close
to one common shift only with small probability. The shift may depend on all of
them, since it is rounded to the grid and counted. -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

lemma grid_value {L : ℕ} (k : ℤ) :
    ZMod.toAddCircle ((k : ZMod (2 ^ L))) = ((k / 2 ^ L : ℝ) : T) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  rw [ZMod.toAddCircle_intCast]; push_cast; rfl

/-- At most four grid points lie within three halves of the mesh of a point. -/
lemma few_values {L : ℕ} (x : T) :
    #{w : ZMod (2 ^ L) | ‖x + ZMod.toAddCircle w‖ ≤ 3 / 2 / 2 ^ L} ≤ 4 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective x
  have Q0 : (0 : ℝ) < 2 ^ L := by positivity
  set c : ℤ := ⌈-(2 ^ L * ξ) - 3 / 2⌉ with hc
  have sub : ({w : ZMod (2 ^ L) | ‖((ξ : ℝ) : T) + ZMod.toAddCircle w‖ ≤ 3 / 2 / 2 ^ L} : Finset _) ⊆
      (Finset.Icc c (c + 3)).image fun k : ℤ => (k : ZMod (2 ^ L)) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have hv : ((w.val : ℤ) : ZMod (2 ^ L)) = w := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hv, grid_value, ← AddCircle.coe_add, UnitAddCircle.norm_eq] at hw
    set m := round (ξ + ((w.val : ℤ) : ℝ) / 2 ^ L) with hm
    have key : |2 ^ L * ξ + ((w.val : ℤ) - m * 2 ^ L : ℤ)| ≤ (3 / 2 : ℝ) := by
      have e : (2 ^ L * ξ + ((w.val : ℤ) - m * 2 ^ L : ℤ) : ℝ) =
          2 ^ L * (ξ + ((w.val : ℤ) : ℝ) / 2 ^ L - m) := by push_cast; field_simp; ring
      rw [e, abs_mul, abs_of_pos Q0]
      calc _ ≤ 2 ^ L * (3 / 2 / 2 ^ L : ℝ) := by gcongr
        _ = _ := by field_simp
    rw [abs_le] at key
    refine mem_image.2 ⟨(w.val : ℤ) - m * 2 ^ L, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · rw [hc, Int.ceil_le]; linarith [key.1]
      · have h1 : (-(2 ^ L * ξ) - 3 / 2 : ℝ) ≤ c := Int.le_ceil _
        have : (((w.val : ℤ) - m * 2 ^ L : ℤ) : ℝ) ≤ (c + 3 : ℤ) := by push_cast at key ⊢; linarith [key.2]
        exact_mod_cast this
    · push_cast
      have : ((2 : ZMod (2 ^ L)) ^ L) = 0 := by
        have := ZMod.natCast_self (2 ^ L); push_cast at this; exact this
      rw [this, mul_zero, sub_zero, ZMod.natCast_zmod_val]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [Int.card_Icc]; omega))

/-- Rounding to the grid. -/
lemma exists_grid (L : ℕ) (u : T) : ∃ g : ZMod (2 ^ L), ‖u - ZMod.toAddCircle g‖ ≤ 1 / 2 / 2 ^ L := by
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective u
  have Q0 : (0 : ℝ) < 2 ^ L := by positivity
  refine ⟨((round (2 ^ L * ξ) : ℤ) : ZMod (2 ^ L)), ?_⟩
  rw [grid_value]
  show ‖((ξ : ℝ) : T) - ((round (2 ^ L * ξ) / 2 ^ L : ℝ) : T)‖ ≤ _
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  refine (round_le _ 0).trans ?_
  have e : ξ - round (2 ^ L * ξ) / 2 ^ L - ((0 : ℤ) : ℝ) = (2 ^ L * ξ - round (2 ^ L * ξ)) / 2 ^ L := by
    push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos Q0]
  gcongr
  exact abs_sub_round _

variable {I : Type*} [Fintype I]

/-- One coordinate of the final count. -/
theorem close_phases {L b : ℕ} {S : ℝ} (hL : 2 ≤ L) (hb : S * 4 ^ L < b + 1)
    (hbI : b ≤ Fintype.card I) (φ : I → T) :
    #{w : I → ZMod (2 ^ L) | ∃ u : T, ∑ i, ‖u + φ i + ZMod.toAddCircle (w i)‖ ^ 2 < S} ≤
      2 ^ L * 2 ^ Fintype.card I * (4 ^ (Fintype.card I - b) * (2 ^ L) ^ b) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have Q4 : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hL
  let V : ZMod (2 ^ L) → I → Finset (ZMod (2 ^ L)) := fun g i =>
    {w | ‖ZMod.toAddCircle g + φ i + ZMod.toAddCircle w‖ ≤ 3 / 2 / 2 ^ L}
  let box : ZMod (2 ^ L) → Finset I → Finset (I → ZMod (2 ^ L)) := fun g B =>
    Fintype.piFinset fun i => if i ∈ B then univ else V g i
  have cover : ({w : I → ZMod (2 ^ L) | ∃ u : T,
      ∑ i, ‖u + φ i + ZMod.toAddCircle (w i)‖ ^ 2 < S} : Finset _) ⊆
      (univ ×ˢ (univ.filter fun B : Finset I => #B ≤ b)).biUnion fun q => box q.1 q.2 := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨u, hu⟩ := hw
    obtain ⟨g, hg⟩ := exists_grid L u
    set B : Finset I := {i | 1 / 2 ^ L < ‖u + φ i + ZMod.toAddCircle (w i)‖} with hB
    have cB : #B ≤ b := by
      have h1 : (#B : ℝ) * (1 / 2 ^ L) ^ 2 ≤ S := by
        calc _ = ∑ _i ∈ B, (1 / 2 ^ L : ℝ) ^ 2 := by simp
          _ ≤ ∑ i ∈ B, ‖u + φ i + ZMod.toAddCircle (w i)‖ ^ 2 := sum_le_sum fun i hi => by
              have := (mem_filter.1 hi).2; gcongr
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
          _ ≤ S := hu.le
      have h2 : (#B : ℝ) ≤ S * 4 ^ L := by
        have e : (1 / 2 ^ L : ℝ) ^ 2 * 4 ^ L = 1 := by
          rw [div_pow, ← pow_mul, mul_comm L 2, pow_mul]; norm_num
        calc (#B : ℝ) = #B * (1 / 2 ^ L) ^ 2 * 4 ^ L := by rw [mul_assoc, e, mul_one]
          _ ≤ _ := by gcongr
      have : (#B : ℝ) < b + 1 := h2.trans_lt hb
      have : #B < b + 1 := by exact_mod_cast this
      omega
    refine mem_biUnion.2 ⟨(g, B), by simp [cB], ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ B
    · simp [hi]
    · simp only [hi, ite_false, V, mem_filter, mem_univ, true_and]
      have h3 : ‖u + φ i + ZMod.toAddCircle (w i)‖ ≤ 1 / 2 ^ L := by
        by_contra hc
        push Not at hc
        exact hi (mem_filter.2 ⟨mem_univ _, hc⟩)
      have e : ZMod.toAddCircle g + φ i + ZMod.toAddCircle (w i) =
          (u + φ i + ZMod.toAddCircle (w i)) - (u - ZMod.toAddCircle g) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      calc _ ≤ 1 / 2 ^ L + 1 / 2 / 2 ^ L := add_le_add h3 hg
        _ = (3 / 2 / 2 ^ L : ℝ) := by ring
  have size : ∀ q ∈ (univ : Finset (ZMod (2 ^ L))) ×ˢ (univ.filter fun B : Finset I => #B ≤ b),
      #(box q.1 q.2) ≤ 4 ^ (Fintype.card I - b) * (2 ^ L) ^ b := by
    rintro ⟨g, B⟩ hq
    have cB : #B ≤ b := by simpa using hq
    rw [Fintype.card_piFinset]
    calc ∏ i, #(if i ∈ B then univ else V g i) ≤ ∏ i, (if i ∈ B then 2 ^ L else 4) := by
          apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
          intro i _
          by_cases hi : i ∈ B
          · simp [hi, ZMod.card]
          · simp only [hi, ite_false]; exact few_values _
      _ = (2 ^ L) ^ #B * 4 ^ (Fintype.card I - #B) := by
          rw [prod_ite, prod_const, prod_const]
          have a1 : univ.filter (· ∈ B) = B := by ext; simp
          have a2 : univ.filter (fun i => i ∉ B) = Bᶜ := by ext; simp
          rw [a1, a2, card_compl]
      _ ≤ _ := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le cB
          have e1 : Fintype.card I - #B = (Fintype.card I - b) + d := by omega
          generalize Fintype.card I - b = f at e1 ⊢
          rw [e1, hd, pow_add, pow_add]
          calc _ = 4 ^ f * ((2 ^ L) ^ #B * 4 ^ d) := by ring
            _ ≤ 4 ^ f * ((2 ^ L) ^ #B * (2 ^ L) ^ d) := by gcongr
  refine (card_le_card cover).trans ((card_biUnion_le).trans ((sum_le_card_nsmul _ _ _ size).trans ?_))
  rw [smul_eq_mul, card_product, card_univ, ZMod.card]
  gcongr
  calc _ ≤ #(univ : Finset (Finset I)) := card_le_card (filter_subset _ _)
    _ = _ := by rw [card_univ, Fintype.card_finset]

end MarginGood
