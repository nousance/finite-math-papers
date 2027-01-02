module

public import Review.BallsMiddleProof.Lists

@[expose] public section

/-! # Summing over the anchors -/

noncomputable section
namespace BallsMid
open Finset BallsMove BallsSw Real
open BallsCor (G)
open scoped Classical

variable {n d : ℕ}

/-- The signs that the two marked columns and rows prescribe. -/
def sg (X : Board (Fin n)) (a : Frame (Fin n)) (v : V n) : Bool :=
  if v.1 = false then X v.2 a.2.1 else X a.1.2 v.2

/-- The candidates. -/
def cand (X : Board (Fin n)) (a : Frame (Fin n)) : Finset (V n) :=
  {v | if v.1 = false then X v.2 a.2.1 ≠ X v.2 a.2.2 else X a.1.1 v.2 ≠ X a.1.2 v.2}

/-- The lines of a box. -/
def lines (p : Box (Fin n)) : Finset (V n) :=
  {v | if v.1 = false then v.2 ∈ p.1.1 ∨ v.2 ∈ p.1.2 else v.2 ∈ p.2.1 ∨ v.2 ∈ p.2.2}

lemma mem_lines {p : Box (Fin n)} {i : Fin n} : ((false, i) ∈ lines p ↔ i ∈ p.1.1 ∨ i ∈ p.1.2) ∧
    ((true, i) ∈ lines p ↔ i ∈ p.2.1 ∨ i ∈ p.2.2) := by
  constructor <;> simp [lines]

lemma cand_le {X : Board (Fin n)} (hX : Regular X d) (a : Frame (Fin n)) (p e : Bool) :
    #(cl (sg X a) (cand X a) p e) ≤ d := by
  have key (f : Fin n → Bool) (h : #{i | f i = true} = d)
      (hf : ∀ i, (p, i) ∈ cand X a → sg X a (p, i) = e → f i = true) :
      #(cl (sg X a) (cand X a) p e) ≤ d := by
    rw [← h]
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨q, i⟩ hv
      simp only [cl, side, mem_coe, mem_filter] at hv ⊢
      obtain ⟨⟨h1, rfl⟩, h2⟩ := hv
      exact ⟨mem_univ _, hf i h1 h2⟩
    · rintro ⟨q, i⟩ hv ⟨q', i'⟩ hv' he
      simp only [cl, side, mem_coe, mem_filter] at hv hv'
      exact Prod.ext (hv.1.2.trans hv'.1.2.symm) he
  cases p <;> cases e
  · exact key (fun i => X i a.2.2) (hX.2 _) fun i h1 h2 => by
      simp [cand, sg] at h1 h2; simpa [h2] using h1
  · exact key (fun i => X i a.2.1) (hX.2 _) fun i h1 h2 => by simpa [sg] using h2
  · exact key (fun j => X a.1.1 j) (hX.1 _) fun i h1 h2 => by
      simp [cand, sg] at h1 h2; simpa [h2] using h1
  · exact key (fun j => X a.1.2 j) (hX.1 _) fun i h1 h2 => by simpa [sg] using h2

section
variable {X : Board (Fin n)} {a : Frame (Fin n)} {p : Box (Fin n)} (hp : Good X p) (ha : through p a)
include hp ha

lemma sg_lines (i : Fin n) : (i ∈ p.1.1 → sg X a (false, i) = true ∧ (false, i) ∈ cand X a) ∧
    (i ∈ p.1.2 → sg X a (false, i) = false ∧ (false, i) ∈ cand X a) ∧
    (i ∈ p.2.1 → sg X a (true, i) = false ∧ (true, i) ∈ cand X a) ∧
    (i ∈ p.2.2 → sg X a (true, i) = true ∧ (true, i) ∈ cand X a) := by
  obtain ⟨-, -, -, -, -, -, h11, h12, h21, h22⟩ := hp
  obtain ⟨a1, a2, a3, a4⟩ := ha
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [sg, cand, h11 i h _ a3, h12 i h _ a4]
  · simp [sg, cand, h21 i h _ a3, h22 i h _ a4]
  · simp [sg, cand, h11 _ a1 i h, h21 _ a2 i h]
  · simp [sg, cand, h12 _ a1 i h, h22 _ a2 i h]

lemma lines_sub : lines p ⊆ cand X a := by
  rintro ⟨_ | _, i⟩ h
  · rcases mem_lines.1.mp h with h | h
    exacts [((sg_lines hp ha i).1 h).2, ((sg_lines hp ha i).2.1 h).2]
  · rcases mem_lines.2.mp h with h | h
    exacts [((sg_lines hp ha i).2.2.1 h).2, ((sg_lines hp ha i).2.2.2 h).2]

lemma lines_cl (e : Bool) : cl (sg X a) (lines p) false e =
      (if e then p.1.1 else p.1.2).image (fun i => ((false, i) : V n)) ∧
    cl (sg X a) (lines p) true e =
      (if e then p.2.2 else p.2.1).image (fun i => ((true, i) : V n)) := by
  constructor
  · ext ⟨q, i⟩
    have s := sg_lines hp ha i
    simp only [cl, side, mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, rfl⟩, h2⟩
      refine ⟨i, ?_, rfl, rfl⟩
      rcases mem_lines.1.mp h1 with h | h
      · rw [(s.1 h).1] at h2; subst h2; simpa using h
      · rw [(s.2.1 h).1] at h2; subst h2; simpa using h
    · rintro ⟨j, h, rfl, rfl⟩
      cases e
      · simp only [Bool.false_eq_true, if_false] at h
        exact ⟨⟨mem_lines.1.mpr (Or.inr h), rfl⟩, (s.2.1 h).1⟩
      · simp only [if_true] at h
        exact ⟨⟨mem_lines.1.mpr (Or.inl h), rfl⟩, (s.1 h).1⟩
  · ext ⟨q, i⟩
    have s := sg_lines hp ha i
    simp only [cl, side, mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, rfl⟩, h2⟩
      refine ⟨i, ?_, rfl, rfl⟩
      rcases mem_lines.2.mp h1 with h | h
      · rw [(s.2.2.1 h).1] at h2; subst h2; simpa using h
      · rw [(s.2.2.2 h).1] at h2; subst h2; simpa using h
    · rintro ⟨j, h, rfl, rfl⟩
      cases e
      · simp only [Bool.false_eq_true, if_false] at h
        exact ⟨⟨mem_lines.2.mpr (Or.inl h), rfl⟩, (s.2.2.1 h).1⟩
      · simp only [if_true] at h
        exact ⟨⟨mem_lines.2.mpr (Or.inr h), rfl⟩, (s.2.2.2 h).1⟩

lemma lines_card (e : Bool) : #(cl (sg X a) (lines p) false e) = #p.1.1 ∧
    #(cl (sg X a) (lines p) true e) = #p.2.1 := by
  obtain ⟨h1, h2⟩ := lines_cl hp ha e
  rw [h1, h2, card_image_of_injective _ (fun a b h => by simpa using h),
    card_image_of_injective _ (fun a b h => by simpa using h)]
  cases e
  · exact ⟨hp.2.2.1.symm, rfl⟩
  · exact ⟨rfl, hp.2.2.2.1.symm⟩

lemma lines_ch : lines p ∈ ch (B2 (sg X a)) (Kf X (sg X a)) (cand X a) := by
  refine mem_ch.mpr ⟨lines_sub hp ha, ?_, ?_⟩
  · rintro (_ | _)
    · exact (lines_card hp ha true).1.trans (lines_card hp ha false).1.symm
    · exact (lines_card hp ha true).2.trans (lines_card hp ha false).2.symm
  · have key (i j : Fin n) (hi : (false, i) ∈ lines p) (hj : (true, j) ∈ lines p) :
        X i j = xor (sg X a (false, i)) (sg X a (true, j)) := by
      have si := sg_lines hp ha i
      have sj := sg_lines hp ha j
      obtain ⟨-, -, -, -, -, -, h11, h12, h21, h22⟩ := hp
      rcases mem_lines.1.mp hi with hi | hi <;> rcases mem_lines.2.mp hj with hj | hj
      · rw [h11 i hi j hj, (si.1 hi).1, (sj.2.2.1 hj).1]; rfl
      · rw [h12 i hi j hj, (si.1 hi).1, (sj.2.2.2 hj).1]; rfl
      · rw [h21 i hi j hj, (si.2.1 hi).1, (sj.2.2.1 hj).1]; rfl
      · rw [h22 i hi j hj, (si.2.1 hi).1, (sj.2.2.2 hj).1]; rfl
    rintro ⟨_ | _, i⟩ hi ⟨_ | _, j⟩ hj ⟨h1, h2⟩
    · exact h1 rfl
    · exact h2 (key i j hi hj)
    · exact h2 ((key j i hj hi).trans (Bool.xor_comm _ _))
    · exact h1 rfl
end

lemma lines_inj {X : Board (Fin n)} {a : Frame (Fin n)} {p q : Box (Fin n)} (hp : Good X p)
    (hpa : through p a) (hq : Good X q) (hqa : through q a) (h : lines p = lines q) : p = q := by
  have e (e : Bool) := lines_cl hp hpa e
  have e' (e : Bool) := lines_cl hq hqa e
  rw [h] at e
  have f (e₀ : Bool) := (e e₀).1.symm.trans (e' e₀).1
  have g (e₀ : Bool) := (e e₀).2.symm.trans (e' e₀).2
  have i1 : Function.Injective (fun i : Fin n => ((false, i) : V n)) := fun a b h => by simpa using h
  have i2 : Function.Injective (fun i : Fin n => ((true, i) : V n)) := fun a b h => by simpa using h
  have f1 := image_injective i1 (f true); have f2 := image_injective i1 (f false)
  have g1 := image_injective i2 (g true); have g2 := image_injective i2 (g false)
  simp only [if_true, Bool.false_eq_true, if_false] at f1 f2 g1 g2
  exact Prod.ext (Prod.ext f1 f2) (Prod.ext g2 g1)

/-- Few small subsets. -/
lemma small_subsets {γ : Type} (P : Finset γ) {m : ℝ} (hP : (#P : ℝ) ≤ m) :
    (#{R ∈ P.powerset | (#R : ℝ) ≤ m / 32} : ℝ) ≤ exp (14 / 100 * m) := by
  have l0 := log_two_lt_d9
  have l1 := log_two_gt_d9
  have m0 : 0 ≤ m := (Nat.cast_nonneg _).trans hP
  have e32 : exp (-(5 * log 2)) = 1 / 32 := by
    rw [exp_neg, show 5 * log 2 = (5 : ℕ) * log 2 by norm_num, exp_nat_mul, exp_log two_pos]
    norm_num
  calc (#{R ∈ P.powerset | (#R : ℝ) ≤ m / 32} : ℝ)
      = ∑ R ∈ {R ∈ P.powerset | (#R : ℝ) ≤ m / 32}, (1 : ℝ) := by simp
    _ ≤ ∑ R ∈ {R ∈ P.powerset | (#R : ℝ) ≤ m / 32}, (∏ _x ∈ R, (1 / 32 : ℝ)) * (∏ _x ∈ P \ R, 1) *
          exp (5 * log 2 * (m / 32)) := sum_le_sum fun R hR => by
        have := (mem_filter.mp hR).2
        rw [prod_const, prod_const_one, mul_one, ← e32, ← exp_nat_mul, ← exp_add]
        refine one_le_exp ?_
        nlinarith
    _ ≤ ∑ R ∈ P.powerset, (∏ _x ∈ R, (1 / 32 : ℝ)) * (∏ _x ∈ P \ R, 1) *
          exp (5 * log 2 * (m / 32)) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun R _ _ => by rw [prod_const, prod_const_one]; positivity
    _ = (1 / 32 + 1) ^ #P * exp (5 * log 2 * (m / 32)) := by
        rw [← sum_mul, ← prod_add, prod_const]
    _ ≤ exp (1 / 32) ^ #P * exp (5 * log 2 * (m / 32)) := by
        gcongr; exact add_one_le_exp _
    _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add]
        refine exp_le_exp.mpr ?_
        nlinarith

/-- Boxes through given anchors that are small on one side. -/
lemma small_through {X : Board (Fin n)} (hX : Regular X d) (h : Mid n d) (a : Frame (Fin n)) :
    (#{p ∈ boxes X | through p a ∧ ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)} : ℝ) ≤
      2 * (exp (14 / 100 * n) * exp (log 2 * (2 * d))) := by
  set U := cand X a
  set σ := sg X a
  have sz (q : Bool) : #(side U q) ≤ 2 * d := by
    have := card_split σ (side U q) true
    have c1 : #{v ∈ side U q | σ v = true} ≤ d := cand_le hX a q true
    have c2 : #{v ∈ side U q | σ v = !true} ≤ d := cand_le hX a q (!true)
    omega
  have two (q : Bool) : (#(side U q).powerset : ℝ) ≤ exp (log 2 * (2 * d)) := by
    rw [mul_comm (log 2), show (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, exp_nat_mul,
      exp_log two_pos, card_powerset]
    exact_mod_cast Nat.pow_le_pow_right two_pos (sz q)
  have sm (q : Bool) := small_subsets (side U q) (m := n) (by exact_mod_cast side_le U q)
  let A : Bool → Finset (Finset (V n)) := fun q => {R ∈ (side U q).powerset | (#R : ℝ) ≤ n / 32}
  have sub : #{p ∈ boxes X | through p a ∧ ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)} ≤
      #((A false ×ˢ (side U true).powerset) ∪ ((side U false).powerset ×ˢ A true)) := by
    rw [← card_image_of_injOn (s := {p ∈ boxes X | through p a ∧
      ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)}) (f := lines)]
    · refine inj_count fun S hS => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
      obtain ⟨hp, hpa, hk⟩ := mem_filter.mp hp
      have hp := (mem_filter.mp hp).2
      have ls := lines_sub hp hpa
      have c (q : Bool) := card_split σ (side (lines p) q) true
      have c1 := lines_card hp hpa true
      have c2 := lines_card hp hpa (!true)
      have k1 : (#(side (lines p) false) : ℝ) = 2 * #p.1.1 := by
        rw [← c false]; push_cast
        have := c1.1; have := c2.1
        unfold cl at *; rw [‹#{v ∈ side (lines p) false | sg X a v = true} = _›,
          ‹#{v ∈ side (lines p) false | sg X a v = !true} = _›]; ring
      have k2 : (#(side (lines p) true) : ℝ) = 2 * #p.2.1 := by
        rw [← c true]; push_cast
        have := c1.2; have := c2.2
        unfold cl at *; rw [‹#{v ∈ side (lines p) true | sg X a v = true} = _›,
          ‹#{v ∈ side (lines p) true | sg X a v = !true} = _›]; ring
      rcases hk with hk | hk
      · refine mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
          (side_mono ls _), ?_⟩, mem_powerset.mpr (side_mono ls _)⟩)
        change (#(side (lines p) false) : ℝ) ≤ _
        rw [k1]; linarith
      · refine mem_union_right _ (mem_product.mpr ⟨mem_powerset.mpr (side_mono ls _),
          mem_filter.mpr ⟨mem_powerset.mpr (side_mono ls _), ?_⟩⟩)
        change (#(side (lines p) true) : ℝ) ≤ _
        rw [k2]; linarith
    · intro p hp q hq he
      have hp := mem_filter.mp (mem_coe.mp hp)
      have hq := mem_filter.mp (mem_coe.mp hq)
      exact lines_inj (mem_filter.mp hp.1).2 hp.2.1 (mem_filter.mp hq.1).2 hq.2.1 he
  have sub' := sub.trans (card_union_le _ _)
  rw [card_product, card_product] at sub'
  have sub'' : (#{p ∈ boxes X | through p a ∧ ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)} : ℝ) ≤
      #(A false) * #(side U true).powerset + #(side U false).powerset * #(A true) := by
    exact_mod_cast sub'
  refine sub''.trans ?_
  have t1 := mul_le_mul (sm false) (two true) (Nat.cast_nonneg _) (exp_pos _).le
  have t2 := mul_le_mul (two false) (sm true) (Nat.cast_nonneg _) (exp_pos _).le
  have := add_le_add t1 t2
  refine this.trans (le_of_eq (by ring))

lemma small_total (h : Mid n d) : (n : ℝ) ^ 4 * (2 * (exp (14 / 100 * n) * exp (log 2 * (2 * d)))) ≤
    750000 * TT n d := by
  have l1 := log_two_gt_d9
  have n0 := h.n0
  have p5 := pow_div_factorial_le_exp ((n : ℝ) / 5) (by positivity) 5
  have p5 : (n : ℝ) ^ 5 ≤ 375000 * exp (n / 5) := by
    rw [div_le_iff₀ (by positivity), show Nat.factorial 5 = 120 from rfl] at p5
    push_cast at p5
    calc (n : ℝ) ^ 5 = 3125 * (n / 5) ^ 5 := by ring
      _ ≤ 3125 * (exp (n / 5) * 120) := by gcongr
      _ = _ := by ring
  have g : n / 5 + 14 / 100 * n + log 2 * (2 * d) ≤ G n d := by
    have := h.G2
    have q : (n : ℝ) / 2 ≤ n - d := by linarith [h.hi]
    have := mul_le_mul_of_nonneg_right q (show 0 ≤ log 2 by linarith)
    nlinarith
  unfold TT
  rw [mul_div_assoc', le_div_iff₀ n0]
  calc _ = 2 * (exp (14 / 100 * n) * exp (log 2 * (2 * d))) * (n : ℝ) ^ 5 := by ring
    _ ≤ 2 * (exp (14 / 100 * n) * exp (log 2 * (2 * d))) * (375000 * exp (n / 5)) := by gcongr
    _ = 750000 * exp (n / 5 + 14 / 100 * n + log 2 * (2 * d)) := by rw [exp_add, exp_add]; ring
    _ ≤ _ := by gcongr

/-- The upper side of (9) in the middle range. -/
theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} {X : Board (Fin n)}, Regular X d → Mid n d →
    (#(changes X d) : ℝ) ≤ C * TT n d := by
  obtain ⟨C, C0, hC⟩ := list_bound
  refine ⟨750000 + 64 ^ 4 * C, by positivity, ?_⟩
  intro n d X hX h
  have n0 := h.n0
  have T0 := TT_pos h
  have frame : (#(univ : Finset (Frame (Fin n))) : ℝ) = (n : ℝ) ^ 4 := by
    rw [card_univ]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  set Sm := {p ∈ boxes X | (#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64} with hSm
  set Bg := {p ∈ boxes X | ¬ ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)} with hBg
  have tot : #(boxes X) = #Sm + #Bg := (card_filter_add_card_filter_not _).symm
  have s1 : (#Sm : ℝ) ≤ 750000 * TT n d := by
    refine le_trans ?_ (small_total h)
    have cov : Sm ⊆ univ.biUnion fun a => {p ∈ boxes X | through p a ∧
        ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)} := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      have hg := (mem_filter.mp h1).2
      obtain ⟨i, hi⟩ := hg.1
      obtain ⟨j, hj⟩ := hg.2.1
      obtain ⟨i', hi'⟩ : p.1.2.Nonempty := by rw [← card_pos, ← hg.2.2.1]; exact card_pos.mpr hg.1
      obtain ⟨j', hj'⟩ : p.2.2.Nonempty := by
        rw [← card_pos, ← hg.2.2.2.1]; exact card_pos.mpr hg.2.1
      exact mem_biUnion.mpr ⟨((i, i'), j, j'), mem_univ _, mem_filter.mpr
        ⟨h1, ⟨hi, hi', hj, hj'⟩, h2⟩⟩
    calc (#Sm : ℝ) ≤ ∑ a : Frame (Fin n), (#{p ∈ boxes X | through p a ∧
          ((#p.1.1 : ℝ) ≤ n / 64 ∨ (#p.2.1 : ℝ) ≤ n / 64)} : ℝ) := by
          exact_mod_cast (card_le_card cov).trans card_biUnion_le
      _ ≤ ∑ a : Frame (Fin n), 2 * (exp (14 / 100 * n) * exp (log 2 * (2 * d))) :=
          sum_le_sum fun a _ => small_through hX h a
      _ = _ := by rw [sum_const, nsmul_eq_mul, frame]
  have s2 : (#Bg : ℝ) ≤ 64 ^ 4 * C * TT n d := by
    have per (p) (hp : p ∈ Bg) : ((n : ℝ) / 64) ^ 4 ≤ #{a : Frame (Fin n) | through p a} := by
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      push Not at h2
      have hg := (mem_filter.mp h1).2
      have e : ({a : Frame (Fin n) | through p a} : Finset (Frame (Fin n))) =
          (p.1.1 ×ˢ p.1.2) ×ˢ (p.2.1 ×ˢ p.2.2) := by
        ext a
        constructor
        · intro ha
          have ha := (mem_filter.mp ha).2
          exact mem_product.mpr ⟨mem_product.mpr ⟨ha.1, ha.2.1⟩, mem_product.mpr ha.2.2⟩
        · intro ha
          obtain ⟨h3, h4⟩ := mem_product.mp ha
          have h3 := mem_product.mp h3
          exact mem_filter.mpr ⟨mem_univ _, h3.1, h3.2, mem_product.mp h4⟩
      rw [e, card_product, card_product, card_product, ← hg.2.2.1, ← hg.2.2.2.1]
      push_cast
      calc ((n : ℝ) / 64) ^ 4 = (n / 64 * (n / 64)) * (n / 64 * (n / 64)) := by ring
        _ ≤ _ := by have := h2.1.le; have := h2.2.le; gcongr
    have p4 : (0 : ℝ) < (n / 64) ^ 4 := by positivity
    refine le_of_mul_le_mul_left ?_ p4
    calc ((n : ℝ) / 64) ^ 4 * #Bg = ∑ p ∈ Bg, ((n : ℝ) / 64) ^ 4 := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ Bg, (#{a : Frame (Fin n) | through p a} : ℝ) := sum_le_sum per
      _ = ∑ a : Frame (Fin n), (#{p ∈ Bg | through p a} : ℝ) := by
          simp_rw [card_filter]; push_cast; rw [sum_comm]
      _ ≤ ∑ a : Frame (Fin n), C * TT n d := sum_le_sum fun a _ => by
          refine le_trans (Nat.cast_le.mpr ?_) (hC hX h (sg X a) (cand X a) (cand_le hX a))
          refine card_le_card_of_injOn lines ?_ ?_
          · intro p hp
            obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hp)
            exact mem_coe.mpr (lines_ch (mem_filter.mp (mem_filter.mp h1).1).2 h2)
          · intro p hp q hq he
            obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hp)
            obtain ⟨h1', h2'⟩ := mem_filter.mp (mem_coe.mp hq)
            exact lines_inj (mem_filter.mp (mem_filter.mp h1).1).2 h2
              (mem_filter.mp (mem_filter.mp h1').1).2 h2' he
      _ = _ := by rw [sum_const, nsmul_eq_mul, frame]; ring
  have dc := double_count X d (update_mem X d hX) (represents X d hX)
  have : (#(changes X d) : ℝ) ≤ #Sm + #Bg := by
    have : #(changes X d) ≤ #Sm + #Bg := by omega
    exact_mod_cast this
  linarith

end BallsMid
