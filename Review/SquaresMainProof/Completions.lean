module

public import Review.SquaresPatternsProof.Rows
public import Review.BallsFillingProof.Words

@[expose] public section

/-! # Counting the completions of three rows -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

lemma mem_flt {α : Type} {s : Finset α} {q : α → Prop} {d : DecidablePred q} {x : α} : x ∈ @filter α q d s ↔ x ∈ s ∧ q x := mem_filter

/-- The three marked rows have w mixed columns: there are at least 3^w/(n+1)^2 fillings with equal row sums. -/
lemma filling_lower {n a : ℕ} (t : Fin n → ℕ) (ht : ∀ k, t k ≤ 3) (hs : ∑ k, t k = 3 * a) :
    3 ^ #{k | t k = 1 ∨ t k = 2} ≤ (n + 1) ^ 2 * BallsFill.cnt (H := Fin 3) t fun _ => (a : ℤ) := by
  let P := Fintype.piFinset fun k => BallsFill.words (Fin 3) (t k)
  have cP : 3 ^ #{k | t k = 1 ∨ t k = 2} ≤ #P := by
    rw [Fintype.card_piFinset]
    simp only [BallsFill.card_words, Fintype.card_fin]
    rw [← prod_const, prod_filter]
    refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun k _ => ?_
    have := ht k
    interval_cases t k <;> simp
  refine cP.trans ?_
  let f : (Fin n → Fin 3 → Bool) → ℕ × ℕ := fun y => (#{k | y k 0 = true}, #{k | y k 1 = true})
  have maps : ∀ y ∈ P, f y ∈ (range (n + 1)) ×ˢ (range (n + 1)) := by
    intro y _
    have : ∀ l, #{k | y k l = true} ≤ n := fun l => (card_le_univ _).trans (by simp)
    exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (this 0)), mem_range.2 (Nat.lt_succ_of_le (this 1))⟩
  have cc := card_le_mul_card_image_of_maps_to maps (BallsFill.cnt (H := Fin 3) t fun _ => (a : ℤ)) (by
    rintro ⟨u, v⟩ -
    have le := BallsFill.cnt_le_const (H := Fin 3) t a (Int.toNat (∑ i, |![(u : ℤ), v, 3 * a - u - v] i - a|)) ![(u : ℤ), v, 3 * a - u - v]
      (Int.self_le_toNat _) (by simp [Fin.sum_univ_three])
    refine le_trans ?_ le
    unfold BallsFill.cnt
    refine card_le_card ?_
    intro y hy
    obtain ⟨hP, e⟩ := mem_filter.1 hy
    refine mem_flt.2 ⟨hP, ?_⟩
    have e0 : #{k | y k 0 = true} = u := congrArg Prod.fst e
    have e1 : #{k | y k 1 = true} = v := congrArg Prod.snd e
    have r : ∀ l, ∑ k, BallsFill.val (y k l) = (#{k | y k l = true} : ℤ) := fun l => BallsFill.sum_val fun k => y k l
    have tot : ∑ k, BallsFill.val (y k 0) + ∑ k, BallsFill.val (y k 1) + ∑ k, BallsFill.val (y k 2) = 3 * a := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      have : ∀ k, BallsFill.val (y k 0) + BallsFill.val (y k 1) + BallsFill.val (y k 2) = t k := by
        intro k
        have h1 := BallsFill.sum_val (y k)
        rw [BallsFill.mem_words.1 (Fintype.mem_piFinset.1 hP k), Fin.sum_univ_three] at h1
        exact h1
      simp only [this]; exact_mod_cast hs
    intro l
    fin_cases l
    · exact (r 0).trans (by rw [e0]; rfl)
    · exact (r 1).trans (by rw [e1]; rfl)
    · show ∑ k, BallsFill.val (y k 2) = 3 * a - u - v
      rw [r 0, r 1, e0, e1] at tot; linarith)
  rw [card_product, card_range] at cc
  calc _ ≤ _ := cc
    _ = _ := by ring

/-- The regular tables with the same other rows. -/
def Same {n : ℕ} (ρ : Fin 3 ↪ Fin n) (X Y : Table n n) : Prop := ∀ i, (∀ m, i ≠ ρ m) → Y i = X i

def weight3 {n : ℕ} (ρ : Fin 3 ↪ Fin n) (X : Table n n) (k : Fin n) : ℕ := ∑ m, (X (ρ m) k).toNat

lemma completions_lower {n a : ℕ} (ρ : Fin 3 ↪ Fin n) {X : Table n n} (rX : MarginLowRank.Answer.Regular a a X) :
    3 ^ #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2} ≤ (n + 1) ^ 2 * #{Y : Table n n | MarginLowRank.Answer.Regular a a Y ∧ Same ρ X Y} := by
  refine (filling_lower (a := a) (weight3 ρ X) (fun k => ?_) ?_).trans (Nat.mul_le_mul_left _ ?_)
  · calc _ ≤ ∑ _m : Fin 3, 1 := sum_le_sum fun m _ => Bool.toNat_le _
      _ = 3 := by simp
  · unfold weight3
    rw [sum_comm]
    simp only [← MarginPairs.ones, rX.1]; simp
  · let E : (Fin n → Fin 3 → Bool) → Table n n := fun y i k => if h : ∃ m, i = ρ m then y k h.choose else X i k
    have E1 : ∀ y m k, E y (ρ m) k = y k m := by
      intro y m k
      have h : ∃ m', ρ m = ρ m' := ⟨m, rfl⟩
      show (if h : ∃ m', ρ m = ρ m' then y k h.choose else X (ρ m) k) = _
      rw [dite_eq_left h]; rw [← ρ.injective h.choose_spec]
    have E2 : ∀ y i, (∀ m, i ≠ ρ m) → E y i = X i := by
      intro y i hi
      funext k
      exact dite_eq_right (by push Not; exact hi)
    refine card_le_card_of_injOn E ?_ ?_
    · intro y hy
      obtain ⟨hP, hr⟩ := mem_flt.1 (mem_coe.1 hy)
      have hP := fun k => BallsFill.mem_words.1 (Fintype.mem_piFinset.1 hP k)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨fun i => ?_, fun k => ?_⟩, fun i hi => E2 y i hi⟩)
      · by_cases h : ∃ m, i = ρ m
        · obtain ⟨m, rfl⟩ := h
          simp only [E1]
          have := hr m
          rw [BallsFill.sum_val fun k => y k m] at this
          have : (#{k | y k m = true} : ℤ) = a := this
          exact_mod_cast this
        · rw [E2 y i (by push Not at h; exact h)]; exact rX.1 i
      · have s : ∀ Z : Table n n, #{i | Z i k = true} = ∑ m, (Z (ρ m) k).toNat + ∑ i ∈ (univ.map ρ)ᶜ, (Z i k).toNat := by
          intro Z
          rw [MarginPairs.ones, ← sum_add_sum_compl (univ.map ρ), sum_map]
        have e1 := s X
        rw [rX.2 k] at e1
        rw [s, e1]
        congr 1
        · simp only [E1]
          rw [← MarginPairs.ones, hP k]; rfl
        · refine sum_congr rfl fun i hi => ?_
          rw [E2 y i fun m e => by rw [mem_compl] at hi; exact hi (by rw [e]; simp)]
    · intro y _ y' _ e
      funext k m
      rw [← E1 y, ← E1 y', e]

/-- Double counting over the classes of tables with the same other rows. -/
lemma class_count {n A B : ℕ} (ρ : Fin 3 ↪ Fin n) (S R : Finset (Table n n))
    (hA : ∀ X ∈ S, #{Y ∈ S | Same ρ X Y} ≤ A) (hB : ∀ X ∈ S, B ≤ #{Y ∈ R | Same ρ X Y}) : #S * B ≤ A * #R := by
  let f : Table n n → Table n n := fun X i => if ∃ m, i = ρ m then fun _ => false else X i
  have fs : ∀ X Y, f Y = f X ↔ Same ρ X Y := by
    intro X Y
    constructor
    · intro h i hi
      have := congrFun h i
      have no : ¬ ∃ m, i = ρ m := by push Not; exact hi
      simp only [f] at this
      rwa [ite_eq_right no, ite_eq_right no] at this
    · intro h
      funext i
      by_cases hi : ∃ m, i = ρ m
      · simp only [f]; rw [ite_eq_left hi, ite_eq_left hi]
      · simp only [f]; rw [ite_eq_right hi, ite_eq_right hi, h i (by push Not at hi; exact hi)]
  have h1 : #S ≤ A * #(S.image f) := by
    refine card_le_mul_card_image S A fun c hc => ?_
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hc
    refine le_trans (le_of_eq ?_) (hA X hX)
    congr 1; ext Y; simp only [mem_filter, fs]
  have h2 : B * #(S.image f) ≤ #R := by
    calc _ = ∑ _c ∈ S.image f, B := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ S.image f, #{Y ∈ R | f Y = c} := sum_le_sum fun c hc => by
          obtain ⟨X, hX, rfl⟩ := mem_image.1 hc
          refine (hB X hX).trans (le_of_eq ?_)
          congr 1; ext Y; simp only [mem_filter, fs]
      _ ≤ #R := by
          rw [← card_biUnion]
          · exact card_le_card (biUnion_subset.2 fun c _ => filter_subset _ _)
          · intro c _ c' _ ne
            exact disjoint_filter.2 fun Y _ h h' => ne (h.symm.trans h')
  calc #S * B ≤ A * #(S.image f) * B := Nat.mul_le_mul_right _ h1
    _ = A * (B * #(S.image f)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- The marked triple: i, j attain the larger diameter and the common divisor is small. -/
def Marked {n : ℕ} (G : ℕ) (ρ : Fin 3 ↪ Fin n) (X : Table n n) : Prop :=
  ∃ a b : Fin n → ℤ, SquaresLn.Rel X a ∧ SquaresLn.Rel (fun l m => X m l) b ∧
    (∀ l m, |a l - a m| ≤ |a (ρ 0) - a (ρ 1)|) ∧ (∀ l m, |b l - b m| ≤ |a (ρ 0) - a (ρ 1)|) ∧
      Int.gcd (a (ρ 0) - a (ρ 1)) (a (ρ 0) - a (ρ 2)) ≤ G

lemma survivors {n a G W : ℕ} (ρ : Fin 3 ↪ Fin n) (S : Finset (Table n n)) (reg : ∀ X ∈ S, MarginLowRank.Answer.Regular a a X)
    (good : ∀ X ∈ S, SquaresLn.Good a X) (mark : ∀ X ∈ S, Marked G ρ X) (perm : ∀ X ∈ S, ¬ Other a X)
    (mixed : ∀ X ∈ S, W ≤ #{k | weight3 ρ X k = 1 ∨ weight3 ρ X k = 2}) :
    #S * 3 ^ W ≤ 6 * (4 * (G * n ^ 2) + 2) * (n + 1) ^ 2 * #{Y : Table n n | MarginLowRank.Answer.Regular a a Y} := by
  let nul : Table n n → Submodule ℝ (Fin n → ℝ) := fun X => LinearMap.ker (SquaresLn.real X).mulVecLin
  have small : ∀ X ∈ S, #{Y ∈ S | Same ρ X Y} ≤ 6 * (4 * (G * n ^ 2) + 2) := by
    intro X hX
    have L := SquaresLn.lines (d := a) (ρ 0) (ρ 1) (ρ 2) (fun e => by simpa using ρ.injective e) (fun e => by simpa using ρ.injective e)
      (fun e => by simpa using ρ.injective e) G {Y ∈ S | Same ρ X Y} (fun Y hY => reg Y (mem_filter.1 hY).1) (fun Y hY => good Y (mem_filter.1 hY).1)
      (fun Y hY Z hZ l h0 h1 h2 => by
        have hl : ∀ m, l ≠ ρ m := by intro m; fin_cases m <;> assumption
        rw [(mem_filter.1 hY).2 l hl, (mem_filter.1 hZ).2 l hl])
      (fun Y hY => mark Y (mem_filter.1 hY).1)
    refine le_trans (card_le_mul_card_image (f := nul) _ 6 fun c hc => ?_) (Nat.mul_le_mul_left _ L)
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hc
    have pz : ∀ Y ∈ ({Y ∈ {Y ∈ S | Same ρ X Y} | nul Y = nul Z} : Finset _), ∃ σ : Equiv.Perm (Fin 3), ∀ m, Y (ρ m) = Z (ρ (σ m)) := by
      intro Y hY
      obtain ⟨hY1, hY2⟩ := mem_filter.1 hY
      by_contra no
      refine perm Z (mem_filter.1 hZ).1 ⟨ρ, Y, reg Y (mem_filter.1 hY1).1, fun i hi => ?_, fun x hx i => ?_, no⟩
      · rw [(mem_filter.1 hY1).2 i hi, (mem_filter.1 hZ).2 i hi]
      · have : x ∈ nul Z := LinearMap.mem_ker.2 (funext hx)
        rw [← hY2] at this
        exact congrFun (LinearMap.mem_ker.1 this) i
    choose! σ hσ using pz
    have : #({Y ∈ {Y ∈ S | Same ρ X Y} | nul Y = nul Z} : Finset _) ≤ #(univ : Finset (Equiv.Perm (Fin 3))) := by
      refine card_le_card_of_injOn σ (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      intro Y hY Y' hY' e
      funext i
      by_cases hi : ∃ m, i = ρ m
      · obtain ⟨m, rfl⟩ := hi
        rw [hσ Y hY, hσ Y' hY', e]
      · push Not at hi
        rw [(mem_filter.1 (mem_filter.1 (mem_coe.1 hY)).1).2 i hi, (mem_filter.1 (mem_filter.1 (mem_coe.1 hY')).1).2 i hi]
    refine this.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  obtain ⟨B, hB⟩ : ∃ B, B = (3 ^ W + (n + 1) ^ 2 - 1) / (n + 1) ^ 2 := ⟨_, rfl⟩
  have n2 : 0 < (n + 1) ^ 2 := by positivity
  have B1 : 3 ^ W ≤ (n + 1) ^ 2 * B := by
    have := Nat.lt_div_mul_add (a := 3 ^ W + (n + 1) ^ 2 - 1) n2
    rw [← hB] at this
    have e : B * (n + 1) ^ 2 = (n + 1) ^ 2 * B := mul_comm _ _
    omega
  have B2 : ∀ Q : ℕ, 3 ^ W ≤ (n + 1) ^ 2 * Q → B ≤ Q := by
    intro Q hQ
    rw [hB, Nat.div_le_iff_le_mul_add_pred n2]
    omega
  have cc := class_count ρ S {Y : Table n n | MarginLowRank.Answer.Regular a a Y} small (B := B) (by
    intro X hX
    apply B2
    refine (Nat.pow_le_pow_right (by norm_num) (mixed X hX)).trans ((completions_lower ρ (reg X hX)).trans (Nat.mul_le_mul_left _ (le_of_eq ?_)))
    congr 1; ext Y; simp only [mem_filter, mem_univ, true_and])
  calc #S * 3 ^ W ≤ #S * ((n + 1) ^ 2 * B) := Nat.mul_le_mul_left _ B1
    _ = (n + 1) ^ 2 * (#S * B) := by ring
    _ ≤ (n + 1) ^ 2 * (6 * (4 * (G * n ^ 2) + 2) * #{Y : Table n n | MarginLowRank.Answer.Regular a a Y}) := Nat.mul_le_mul_left _ cc
    _ = _ := by ring

end SquaresCt
