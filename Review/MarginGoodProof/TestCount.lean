module

public import Review.MarginGoodProof.Tests
public import Review.MarginGoodProof.Blocks

@[expose] public section

/-! # Case 3 of Section 7: the arrays that fail one test per coordinate -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

variable {r M : ℕ} {t : Fin r → ℕ}

lemma card_fn {G : Type*} [Fintype G] (I : Finset (Fin M)) {inst : Fintype (I → G)} :
    @Fintype.card (I → G) inst = Fintype.card G ^ #I := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma mem_all {X : Type*} {inst : Fintype X} (x : X) : x ∈ @univ X inst := @mem_univ X inst x

/-- The array fails one test for every coordinate, the test vectors being the identity modulo two. -/
def FailsAll (I : Finset (Fin M)) (S : ℝ) (u : Fin M → Grp t) : Prop :=
  ∀ j : Fin r, ∃ a : Grp t, (∀ l, (a l).val % 2 = if l = j then 1 else 0) ∧
    ∃ x : T, ∑ i ∈ I, ‖x + pairing (u i) a‖ ^ 2 < S

theorem fails_count {L b : ℕ} {S : ℝ} (hL2 : 2 ≤ L) (hL : ∀ l, L ≤ t l) (hb : S * 4 ^ L < b + 1)
    (R I : Finset (Fin M)) (hRI : Disjoint R I) (hbI : b ≤ #I) (u₀ : Fin M → Grp t) :
    (#{u : Fin M → Grp t | (∀ i ∈ R, u i = u₀ i) ∧ FailsAll I S u} : ℝ) ≤
      gr t ^ r * gr t ^ (M - #R) *
        ((2 ^ L * 2 ^ #I * (4 ^ (#I - b) * (2 ^ L) ^ b)) / (2 ^ L) ^ #I) ^ r := by
  set X : ℕ := 2 ^ L * 2 ^ #I * (4 ^ (#I - b) * (2 ^ L) ^ b) with hX
  have g0 := gr_pos (t := t)
  let Rest := {i : Fin M // i ∉ R ∪ I}
  have cRest : Fintype.card Rest = M - #R - #I := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_union_of_disjoint hRI, Nat.sub_sub]
  have cRI : #R + #I ≤ M := by
    rw [← card_union_of_disjoint hRI]; simpa using card_le_univ (R ∪ I)
  let Pa : Finset (Fin r → Grp t) := {a | ∀ j l, (a j l).val % 2 = if l = j then 1 else 0}
  let F : (Fin r → Grp t) → Finset (I → Grp t) := fun a =>
    {v | ∀ j, ∃ x : T, ∑ i, ‖x + pairing (v i) (a j)‖ ^ 2 < S}
  have step : #{u : Fin M → Grp t | (∀ i ∈ R, u i = u₀ i) ∧ FailsAll I S u} ≤
      ∑ a ∈ Pa, #(F a) * Fintype.card (Rest → Grp t) := by
    refine le_trans (card_le_card (t := Pa.biUnion fun a => {u : Fin M → Grp t | (∀ i ∈ R, u i = u₀ i) ∧ (fun i : I => u i) ∈ F a}) ?_)
      (card_biUnion_le.trans (sum_le_sum fun a _ => ?_))
    · intro u hu
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hu
      choose a h3 x h4 using h2
      refine mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, h3⟩, mem_filter.2 ⟨mem_univ _, h1, mem_filter.2 ⟨mem_univ _, fun j => ⟨x j, ?_⟩⟩⟩⟩
      have h5 := h4 j
      rw [← sum_coe_sort I] at h5
      exact h5
    · rw [← card_univ, ← card_product]
      apply card_le_card_of_injOn (fun u => ((fun i : I => u i), fun i : Rest => u i))
      · intro u hu
        have := (mem_filter.1 (mem_coe.1 hu)).2.2
        exact mem_coe.2 (mem_product.2 ⟨this, mem_univ _⟩)
      · intro u hu u' hu' e
        have h1 := (mem_filter.1 (mem_coe.1 hu)).2.1
        have h2 := (mem_filter.1 (mem_coe.1 hu')).2.1
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        funext i
        by_cases hi : i ∈ R
        · rw [h1 i hi, h2 i hi]
        · by_cases hi' : i ∈ I
          · exact congrFun e1 ⟨i, hi'⟩
          · exact congrFun e2 ⟨i, by simp [hi, hi']⟩
  have D0 : (0 : ℝ) < ((2 ^ L) ^ r) ^ #I := by positivity
  have each : ∀ a ∈ Pa, (#(F a) : ℝ) ≤ gr t ^ #I * (X : ℝ) ^ r / ((2 ^ L) ^ r) ^ #I := by
    intro a ha
    have h := failed_tests (I := I) hL2 hL hb (by simpa using hbI) a (mem_filter.1 ha).2
    rw [Fintype.card_coe, card_fn, ← hX] at h
    rw [le_div_iff₀ D0]
    have h' : #(F a) * ((2 ^ L) ^ r) ^ #I ≤ Fintype.card (Grp t) ^ #I * X ^ r := by
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun v hv => ?_)) h
      obtain ⟨-, h2⟩ := mem_filter.1 hv
      refine mem_filter.2 ⟨?_, h2⟩
      exact mem_all v
    unfold gr
    exact_mod_cast h'
  have cP : (#Pa : ℝ) ≤ gr t ^ r := by
    have := card_le_univ Pa
    rw [Fintype.card_fun, Fintype.card_fin] at this
    unfold gr; exact_mod_cast this
  have cr : ((Fintype.card (Rest → Grp t) : ℕ) : ℝ) = gr t ^ (M - #R - #I) := by
    rw [Fintype.card_fun, cRest]; unfold gr; push_cast; rfl
  calc _ ≤ ∑ a ∈ Pa, (#(F a) : ℝ) * (Fintype.card (Rest → Grp t) : ℕ) := by exact_mod_cast step
    _ ≤ ∑ _a ∈ Pa, gr t ^ #I * (X : ℝ) ^ r / ((2 ^ L) ^ r) ^ #I * gr t ^ (M - #R - #I) := by
        apply sum_le_sum; intro a ha
        rw [cr]; have := each a ha; gcongr
    _ = #Pa * (gr t ^ (#I + (M - #R - #I)) * ((X : ℝ) ^ r / ((2 ^ L) ^ r) ^ #I)) := by
        rw [sum_const, nsmul_eq_mul, pow_add]; ring
    _ ≤ gr t ^ r * (gr t ^ (#I + (M - #R - #I)) * ((X : ℝ) ^ r / ((2 ^ L) ^ r) ^ #I)) := by gcongr
    _ = _ := by
        have e : #I + (M - #R - #I) = M - #R := by omega
        rw [e, div_pow, hX, ← pow_mul (2 ^ L : ℝ) r, mul_comm r, pow_mul (2 ^ L : ℝ) (#I) r]
        push_cast; ring

end MarginGood
