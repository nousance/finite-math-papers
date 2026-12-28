module

public import Review.BinaryProductProof.OriginClass

@[expose] public section

/-! # The number of classes -/

noncomputable section
namespace SignProjection.Origin

open Set Polytope
open scoped Classical

variable {d m k s : ℕ} {A B A' B' : Set (Space d)}

def Eligible (d k v w : ℕ) : Prop :=
  k ≤ d ∧ (k = 0 ∨ (2^k*(d-k+2) < 2*v ∧ 2^k*(d-k+2) < 2*w))

def Extremal (d k : ℕ) (A B : Set (Space d)) : Prop :=
  Pair A B ∧ Eligible d k A.ncard B.ncard ∧ A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1)

def classes (d k : ℕ) : Set (Set (Set (Space d) × Set (Space d))) :=
  {C | ∃ A B, Extremal d k A B ∧ C = {P | Equivalent A B P.1 P.2}}

/-! ## At level zero the size test holds at equality -/

theorem Pair.card_le (h : Pair A B) : A.ncard ≤ 2 ^ d := by
  obtain ⟨T, sub, card, span, ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ B
  have sp : Submodule.span ℝ (T : Set (Space d)) = ⊤ := span.trans h.2.1
  have size : T.card ≤ d := by
    have := (show LinearIndependent ℝ (fun x : (T : Set (Space d)) => x.val) from ind).fintype_card_le_finrank
    simpa using this
  let code (u : A) (v : T) : Bool := decide (u.val ⬝ᵥ v.val = 1)
  have inj : Function.Injective code := by
    intro u w e
    apply Subtype.ext
    apply coordinates_unique T sp
    intro v hv
    have e := congrFun e ⟨v, hv⟩
    change decide (u.val ⬝ᵥ v = 1) = decide (w.val ⬝ᵥ v = 1) at e
    rcases h.2.2 _ u.property v (sub hv) with a | a <;>
      rcases h.2.2 _ w.property v (sub hv) with b | b <;> simp [a, b] at e ⊢
  have := Nat.card_le_card_of_injective code inj
  rw [Nat.card_coe_set_eq, Nat.card_fun] at this
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_coe] at this
  exact this.trans (Nat.pow_le_pow_right (by norm_num) size)

/-- The bound at every level. At level zero it needs no size test. -/
theorem Pair.bound (h : Pair A B) (test : Eligible d k A.ncard B.ncard) :
    A.ncard * B.ncard ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  obtain ⟨le, rfl | ⟨a, b⟩⟩ := test
  · have fa := finite_binary h.2.1 h.2.2
    have fb := finite_binary h.swap.2.1 h.swap.2.2
    have b := binary_product fa.toFinset fb.toFinset
      (by rw [fa.coe_toFinset]; exact h.1) (by rw [fb.coe_toFinset]; exact h.2.1)
      (by simpa only [fa.mem_toFinset, fb.mem_toFinset] using h.2.2)
    rw [ncard_eq_toFinset_card A fa, ncard_eq_toFinset_card B fb]
    refine b.trans_eq ?_
    rw [Nat.sub_zero]; ring
  · exact kupavskii_tsarev A B h.1 h.2.1 h.2.2 k le a b

theorem Extremal.tests (h : Extremal d k A B) (pos : 1 ≤ d) :
    2^k*(d-k+2) < 2*A.ncard ∧ 2^k*(d-k+2) < 2*B.ncard := by
  obtain ⟨p, ⟨-, rfl | t⟩, e⟩ := h
  · have a := p.card_le
    have b := p.swap.card_le
    simp only [Nat.sub_zero, Nat.add_zero, pow_zero, mul_one, one_mul] at e ⊢
    have q : 0 < 2 ^ d := by positivity
    have lb : d + 1 ≤ B.ncard := by
      refine Nat.le_of_mul_le_mul_left ?_ q
      rw [← e]; exact Nat.mul_le_mul_right _ a
    have la : d + 1 ≤ A.ncard := by
      refine Nat.le_of_mul_le_mul_left ?_ q
      rw [← e, mul_comm]; exact Nat.mul_le_mul_right _ b
    omega
  · exact t

/-! ## The list -/

theorem Extremal.list (h : Extremal d k A B) (pos : 1 ≤ d) :
    Equivalent A B (wordPoints (d-k)) (wordTests (d-k)) ∨
    (1 ≤ k ∧ Equivalent A B (unitPoints (d-k+1)) (unitTests (d-k+1))) ∨
    (d = 4 ∧ k = 1 ∧ (Equivalent A B (wordPoints 2) (wordTests 2) ∨
      Equivalent A B (unitPoints 3) (unitTests 3))) := by
  have le := h.2.1.1
  obtain ⟨a, b⟩ := h.tests pos
  obtain ⟨za, zb, m⟩ := (Model.binary_equality A B h.1.1 h.1.2.1 h.1.2.2 k le a b).1 h.2.2
  rcases m with m | ⟨e, rfl, m⟩
  · rcases of_either h.1 za zb (by omega) (by omega) m with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨by omega, rfl, (of_either h.1 za zb (by omega) (by omega) m).imp id And.right⟩)

theorem zero_mem_word (m : ℕ) : (0 : Space d) ∈ wordPoints m ∧ (0 : Space d) ∈ wordTests m :=
  ⟨Or.inl ⟨fun _ _ => Or.inl rfl, fun _ _ => rfl⟩, fun _ => Or.inl rfl,
    fun _ _ _ _ a => by simp at a⟩

theorem Extremal.list_zero (h : Extremal d 0 A B) : Equivalent A B (wordPoints d) (wordTests d) := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · have e : A.ncard * B.ncard = 1 := h.2.2
    have ne : ∀ C : Set (Space 0), C.ncard ≠ 0 → C = univ := fun C hC =>
      Subsingleton.eq_univ_of_nonempty (nonempty_of_ncard_ne_zero hC)
    rw [ne A (left_ne_zero_of_mul (by rw [e]; exact one_ne_zero)),
      ne B (right_ne_zero_of_mul (by rw [e]; exact one_ne_zero)),
      Subsingleton.eq_univ_of_nonempty ⟨_, (zero_mem_word (d := 0) 0).1⟩,
      Subsingleton.eq_univ_of_nonempty ⟨_, (zero_mem_word (d := 0) 0).2⟩]
    exact .refl
  · rcases h.list pos with e | ⟨a, -⟩ | ⟨-, a, -⟩
    · exact e
    · omega
    · omega

/-! ## The explicit pairs attain the bound -/

theorem word_facts (le : k ≤ d) : Pair (wordPoints (d := d) (d-k)) (wordTests (d-k)) ∧
    (wordPoints (d := d) (d-k)).ncard = 2^(d-k)+k ∧
    (wordTests (d := d) (d-k)).ncard = (d-k+1)*2^k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [Nat.add_sub_cancel]
  exact ⟨word_pair m k, word_sizes m k⟩

theorem unit_facts (pos : 1 ≤ k) (le : k ≤ d) :
    Pair (unitPoints (d := d) (d-k+1)) (unitTests (d-k+1)) ∧
    (unitPoints (d := d) (d-k+1)).ncard = 2^(d-k)+k ∧
    (unitTests (d := d) (d-k+1)).ncard = (d-k+1)*2^k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 + k := ⟨d - (k + 1), by omega⟩
  rw [show m + 1 + k - (k + 1) = m by omega]
  exact ⟨unit_pair m k, unit_sizes m k⟩

theorem tests_iff (pos : 1 ≤ k) : (2^k*(m+2) < 2*(2^m+k) ∧ 2^k*(m+2) < 2*((m+1)*2^k)) ↔
    (m+2)*2^k ≤ 2^(m+1) := by
  have small : 2 * k ≤ 2 ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' pos
    have : l < 2 ^ l := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have q : 0 < 2 ^ k := by positivity
  rw [pow_succ 2 m]
  constructor
  · rintro ⟨a, -⟩
    rcases le_or_gt k (m + 1) with le | gt
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le le
      have e : 2 ^ m * 2 = 2 ^ k * 2 ^ l := by rw [← pow_succ, hl, pow_add]
      have : 2 ^ k * (m + 2) < 2 ^ k * (2 ^ l + 1) := by
        rw [mul_add (2 ^ k) (2 ^ l) 1, ← e]; omega
      have := Nat.lt_of_mul_lt_mul_left this
      rw [e, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    · have : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this
      nlinarith
  · intro a
    have hm : 1 ≤ m := by
      by_contra no
      obtain rfl : m = 0 := by omega
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) pos
      omega
    refine ⟨by rw [mul_comm]; omega, ?_⟩
    have : 1 * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ hm
    nlinarith

theorem extremal_of_sizes (pos : 1 ≤ k) (le : k ≤ d) (test : (d-k+2)*2^k ≤ 2^(d-k+1))
    (h : Pair A B ∧ A.ncard = 2^(d-k)+k ∧ B.ncard = (d-k+1)*2^k) : Extremal d k A B := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨p, ⟨le, Or.inr ?_⟩, ?_⟩
  · rw [a, b]; exact (tests_iff pos).2 test
  · rw [a, b]; ring

theorem word_extremal (pos : 1 ≤ k) (le : k ≤ d) (test : (d-k+2)*2^k ≤ 2^(d-k+1)) :
    Extremal d k (wordPoints (d-k)) (wordTests (d-k)) :=
  extremal_of_sizes pos le test (word_facts le)

theorem unit_extremal (pos : 1 ≤ k) (le : k ≤ d) (test : (d-k+2)*2^k ≤ 2^(d-k+1)) :
    Extremal d k (unitPoints (d-k+1)) (unitTests (d-k+1)) :=
  extremal_of_sizes pos le test (unit_facts pos le)

theorem zero_extremal (d : ℕ) : Extremal d 0 (wordPoints d) (wordTests d) := by
  obtain ⟨p, a, b⟩ := word_facts (Nat.zero_le d)
  rw [Nat.sub_zero] at p a b
  refine ⟨p, ⟨Nat.zero_le _, Or.inl rfl⟩, ?_⟩
  rw [a, b, Nat.sub_zero]; ring

theorem exceptional_word : Extremal 4 1 (wordPoints 2) (wordTests 2) := by
  obtain ⟨p, a, b⟩ := word_facts (show 2 ≤ 4 by norm_num)
  norm_num at p a b
  exact ⟨p, ⟨by norm_num, Or.inr (by rw [a, b]; norm_num)⟩, by rw [a, b]; norm_num⟩

theorem exceptional_unit : Extremal 4 1 (unitPoints 3) (unitTests 3) := by
  obtain ⟨p, a, b⟩ := unit_facts (show 1 ≤ 2 by norm_num) (show 2 ≤ 4 by norm_num)
  norm_num at p a b
  exact ⟨p, ⟨by norm_num, Or.inr (by rw [a, b]; norm_num)⟩, by rw [a, b]; norm_num⟩

theorem attained (pos : 1 ≤ k) (le : k ≤ d) :
    (∃ A B : Set (Space d), Extremal d k A B) ↔ (d-k+2)*2^k ≤ 2^(d-k+1) := by
  refine ⟨?_, fun test => ⟨_, _, word_extremal pos le test⟩⟩
  rintro ⟨A, B, h⟩
  have t := h.tests (by omega)
  have key : ∀ {A' B' : Set (Space d)}, Equivalent A B A' B' → A'.ncard = 2^(d-k)+k →
      B'.ncard = (d-k+1)*2^k → (d-k+2)*2^k ≤ 2^(d-k+1) := by
    intro A' B' e a b
    refine (tests_iff pos).1 ?_
    rcases e.card with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x, y, a, b] at t
    · exact t
    · exact t.symm
  rcases h.list (by omega) with e | ⟨-, e⟩ | ⟨rfl, rfl, -⟩
  · exact key e (word_facts le).2.1 (word_facts le).2.2
  · exact key e (unit_facts pos le).2.1 (unit_facts pos le).2.2
  · norm_num

/-! ## Counting -/

theorem word_unit_different (pos : 1 ≤ k) (big : 2 ≤ d - k) :
    ¬ Equivalent (wordPoints (d := d) (d-k)) (wordTests (d-k)) (unitPoints (d-k+1))
      (unitTests (d-k+1)) := by
  intro e
  have u : Special (unitPoints (d := d) (d-k+1)) (unitTests (d-k+1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pos
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 + k := ⟨d - (k + 1), by omega⟩
    rw [show m + 1 + k - (k + 1) = m by omega]
    exact unit_special m k
  have w := e.special (Or.inl u)
  obtain ⟨m, rfl⟩ : ∃ m, d = m + k := ⟨d - k, by omega⟩
  rw [Nat.add_sub_cancel] at w big
  exact word_not_special big pos w

theorem class_eq : {P : Set (Space d) × Set (Space d) | Equivalent A B P.1 P.2} =
    {P | Equivalent A' B' P.1 P.2} ↔ Equivalent A B A' B' := by
  constructor
  · intro e
    have : (A', B') ∈ {P : Set (Space d) × Set (Space d) | Equivalent A' B' P.1 P.2} :=
      Equivalent.refl
    rw [← e] at this; exact this
  · intro e
    ext P
    exact ⟨e.symm.trans, e.trans⟩

theorem three_le (pos : 1 ≤ k) (test : (m+2)*2^k ≤ 2^(m+1)) : 2 ≤ m := by
  by_contra no
  have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) pos
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl <;> norm_num at test <;> omega

theorem count (le : k ≤ d) (test : k = 0 ∨ (d-k+2)*2^k ≤ 2^(d-k+1)) :
    (classes d k).ncard = if k = 0 then 1 else if d = 4 ∧ k = 1 then 4 else 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · rw [ite_eq_left rfl, ncard_eq_one]
    refine ⟨{P | Equivalent (wordPoints d) (wordTests d) P.1 P.2}, ?_⟩
    ext C; constructor
    · rintro ⟨A, B, h, rfl⟩
      exact class_eq.2 h.list_zero
    · rintro rfl
      exact ⟨_, _, zero_extremal d, rfl⟩
  have test := test.resolve_left (by omega)
  rw [ite_eq_right (by omega)]
  have big := three_le pos test
  by_cases four : d = 4 ∧ k = 1
  · rw [ite_eq_left four]
    obtain ⟨rfl, rfl⟩ := four
    have e : classes 4 1 = {{P | Equivalent (wordPoints 3) (wordTests 3) P.1 P.2},
        {P | Equivalent (unitPoints 4) (unitTests 4) P.1 P.2},
        {P | Equivalent (wordPoints 2) (wordTests 2) P.1 P.2},
        {P | Equivalent (unitPoints 3) (unitTests 3) P.1 P.2}} := by
      ext C; constructor
      · rintro ⟨A, B, h, rfl⟩
        rcases h.list (by norm_num) with e | ⟨-, e⟩ | ⟨-, -, e | e⟩
        · exact Or.inl (class_eq.2 e)
        · exact Or.inr (Or.inl (class_eq.2 e))
        · exact Or.inr (Or.inr (Or.inl (class_eq.2 e)))
        · exact Or.inr (Or.inr (Or.inr (class_eq.2 e)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨_, _, word_extremal pos le test, rfl⟩
        · exact ⟨_, _, unit_extremal pos le test, rfl⟩
        · exact ⟨_, _, exceptional_word, rfl⟩
        · exact ⟨_, _, exceptional_unit, rfl⟩
    have w3 := (word_facts (d := 4) (k := 1) (by norm_num)).2
    have w2 := (word_facts (d := 4) (k := 2) (by norm_num)).2
    have u4 := (unit_facts (d := 4) (k := 1) (by norm_num) (by norm_num)).2
    have u3 := (unit_facts (d := 4) (k := 2) (by norm_num) (by norm_num)).2
    norm_num at w3 w2 u4 u3
    have a := word_unit_different (d := 4) (k := 1) (by norm_num) (by norm_num)
    have b := word_unit_different (d := 4) (k := 2) (by norm_num) (by norm_num)
    norm_num at a b
    rw [e, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
    · rw [Ne, class_eq]; exact b
    · rintro (h | h)
      · have := (class_eq.1 h).card
        rw [w2.1, w2.2, u4.1, u4.2] at this; omega
      · have := (class_eq.1 h).card
        rw [u3.1, u3.2, u4.1, u4.2] at this; omega
    · rintro (h | h | h)
      · exact a (class_eq.1 h)
      · have := (class_eq.1 h).card
        rw [w2.1, w2.2, w3.1, w3.2] at this; omega
      · have := (class_eq.1 h).card
        rw [u3.1, u3.2, w3.1, w3.2] at this; omega
  · rw [ite_eq_right four]
    have e : classes d k = {{P | Equivalent (wordPoints (d-k)) (wordTests (d-k)) P.1 P.2},
        {P | Equivalent (unitPoints (d-k+1)) (unitTests (d-k+1)) P.1 P.2}} := by
      ext C; constructor
      · rintro ⟨A, B, h, rfl⟩
        rcases h.list (by omega) with e | ⟨-, e⟩ | ⟨x, y, -⟩
        · exact Or.inl (class_eq.2 e)
        · exact Or.inr (class_eq.2 e)
        · exact (four ⟨x, y⟩).elim
      · rintro (rfl | rfl)
        · exact ⟨_, _, word_extremal pos le test, rfl⟩
        · exact ⟨_, _, unit_extremal pos le test, rfl⟩
    rw [e, ncard_pair]
    rw [Ne, class_eq]
    exact word_unit_different pos big

end SignProjection.Origin
