module

public import Review.ExpansionSuppProof.SecondCounts
public import Review.ExpansionSuppProof.Oriented

@[expose] public section

/-! # The spaces given by a pair and a four-circuit -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.Second

open Module Finset Core Correction
open scoped Classical

variable {s : ℕ}

def Valid (z : Code s) : Prop := z.1.1 < z.1.2 ∧ normal s z.1.1 z.1.2 z.2.2 = true

def bits (n : Fin (2^s)) (l : Fin s) : Bool := Nat.testBit n l

theorem bits_injective : Function.Injective (bits (s := s)) := by
  intro a b h
  refine Fin.ext (Nat.eq_of_testBit_eq fun l => ?_)
  by_cases hl : l < s
  · exact congrFun h ⟨l, hl⟩
  · have hp : 2^s ≤ 2^l := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hl)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hp), Nat.testBit_lt_two_pow (b.isLt.trans_le hp)]

theorem bits_bijective : Function.Bijective (bits (s := s)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨bits_injective, by simp⟩

def pairRow (z : Code s) : Fin s → ℝ :=
  Pi.single z.1.2 1 - sign z.2.1 • Pi.single z.1.1 1

def circuitRow (z : Code s) (l : Fin s) : ℝ :=
  if inside s z.1.1 z.1.2 l = true then sign (bits z.2.2 l) else 0

def relations (z : Code s) : Submodule ℝ (Fin s → ℝ) :=
  Submodule.span ℝ {pairRow z, circuitRow z}

def space (z : Code s) : Core.Space s := perp (relations z)

theorem inside_iff {i j l : ℕ} : inside s i j l = true ↔ l ≠ j ∧ (s = 5 ∨ l ≠ i) := by
  unfold inside
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  simp only [ne_eq, ← Bool.not_eq_true, Nat.beq_eq]

theorem mem_space {z : Code s} {x : Fin s → ℝ} : x ∈ space z ↔
    x z.1.2 = sign z.2.1 * x z.1.1 ∧ ∑ l, circuitRow z l * x l = 0 := by
  have h1 : ∑ l, pairRow z l * x l = x z.1.2 - sign z.2.1 * x z.1.1 := by
    simp [pairRow, sub_mul, sum_sub_distrib, Pi.single_apply]
  rw [space, mem_perp, Satisfies, ← sub_eq_zero (a := x z.1.2), ← h1]
  constructor
  · exact fun h => ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨h2, h3⟩ u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum, h2, h3, mul_zero, add_zero]

theorem count_fin (p : ℕ → Bool) (n : ℕ) :
    (count p n : ℝ) = ∑ l : Fin n, if p l = true then 1 else 0 := by
  rw [count_eq, ← Fin.sum_univ_eq_sum_range (fun l => if p l = true then 1 else 0) n]
  push_cast
  rfl

theorem sign_eq (a b : Bool) : sign a * sign b = 2 * (if (a == b) = true then 1 else 0) - 1 := by
  cases a <;> cases b <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem sign_two (a b : Bool) : sign a * sign b = sign (a == b) := by
  cases a <;> cases b <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem sign_inj {a b : Bool} : sign a = sign b ↔ a = b :=
  FiniteMath.Review.ExpansionGeometry.sign_injective.eq_iff

variable (hs : s = 5 ∨ s = 6)

include hs in
theorem accepted_bits {z : Code s} (hz : z.1.1 < z.1.2) (w : Fin (2^s)) :
    bits w ∈ accepted (space z) ↔ ok s z.1.1 z.1.2 z.2.1 z.2.2 w = true := by
  rw [mem_accepted, mem_space, ok, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq]
  refine and_congr ?_ ?_
  · change sign (bits w z.1.2) = sign z.2.1 * sign (bits w z.1.1) ↔ _
    rw [sign_two, sign_inj]
    rfl
  · have h1 : ∑ l, circuitRow z l * signs (bits w) l =
        2 * (count (fun l => inside s z.1.1 z.1.2 l && Nat.testBit z.2.2 l == Nat.testBit w l) s : ℝ) -
          count (inside s z.1.1 z.1.2) s := by
      rw [count_fin, count_fin, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      change (if inside s z.1.1 z.1.2 l = true then sign (bits z.2.2 l) else 0) * sign (bits w l) = _
      cases h : inside s z.1.1 z.1.2 l
      · simp
      · rw [ite_eq_left rfl, sign_eq, Bool.true_and, ite_eq_left rfl]
        rfl
    rw [h1, inside_count hs hz z.1.2.isLt]
    constructor
    · intro h
      have : (count (fun l => inside s z.1.1 z.1.2 l && Nat.testBit z.2.2 l == Nat.testBit w l) s : ℝ)
          = 2 := by
        push_cast at h
        linarith
      exact_mod_cast this
    · intro h
      rw [h]
      norm_num

theorem square_eq (w : Fin (2^s)) : (square s w : ℝ) = (∑ l, sign (bits w l))^2 := by
  have h1 : ∑ l, sign (bits w l) = 2 * (count (Nat.testBit w) s : ℝ) - s := by
    rw [count_fin, mul_sum]
    have : (s:ℝ) = ∑ _ : Fin s, 1 := by simp
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_one (sign _), show (1:ℝ) = sign true from rfl, sign_eq]
    cases h : bits w l
    · have h : Nat.testBit w l = false := h
      simp [h, sign, FiniteMath.Review.ExpansionGeometry.sign]
    · have h : Nat.testBit w l = true := h
      simp [h, sign, FiniteMath.Review.ExpansionGeometry.sign]
  rw [h1]
  change (((2 * count (Nat.testBit w) s - s + (s - 2 * count (Nat.testBit w) s))^2 : ℕ) : ℝ) = _
  rcases le_total (2 * count (Nat.testBit w) s) s with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]
    push_cast
    ring

/-- The number of accepted words and the sum of the squared sums over them. -/
theorem stats_words {z : Code s} (hz : z.1.1 < z.1.2) (hs : s = 5 ∨ s = 6) :
    (stats s z.1.1 z.1.2 z.2.1 z.2.2 : ℝ) =
      1000 * (accepted (space z)).card + ∑ y ∈ accepted (space z), (∑ l, sign (y l))^2 := by
  have h1 (f : (Fin s → Bool) → ℝ) : ∑ y ∈ accepted (space z), f y =
      ∑ w : Fin (2^s), if ok s z.1.1 z.1.2 z.2.1 z.2.2 w = true then f (bits w) else 0 := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun w _ => bits w) ?_ (fun _ _ _ _ h => bits_injective h) ?_ fun _ _ => rfl
    · exact fun w hw => (accepted_bits hs hz w).mpr (mem_filter.mp hw).2
    · intro y hy
      obtain ⟨w, rfl⟩ := bits_bijective.2 y
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, (accepted_bits hs hz w).mp hy⟩, rfl⟩
  have h2 : ((accepted (space z)).card : ℝ) = ∑ y ∈ accepted (space z), 1 := by simp
  rw [h2, h1, h1, mul_sum, ← sum_add_distrib, stats, fold_eq,
    ← Fin.sum_univ_eq_sum_range (fun w => bif ok s z.1.1 z.1.2 z.2.1 z.2.2 w then
      Nat.add 1000 (square s w) else 0) (2^s), Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← square_eq]
  cases ok s z.1.1 z.1.2 z.2.1 z.2.2 w
  · simp
  · change ((1000 + square s w : ℕ) : ℝ) = _
    push_cast
    simp

include hs in
theorem words_spec {z : Code s} (hz : Valid z) :
    ((accepted (space z)).card : ℤ) = number s ∧
      ∑ y ∈ accepted (space z), (∑ l, sign (y l))^2 =
        (value s z.1.1 z.1.2 z.2.1 z.2.2 + s * number s : ℤ) := by
  have h1 := stats_words hz.1 hs
  have h2 := stats_eq hs hz.1 z.1.2.isLt z.2.2.isLt hz.2 z.2.1
  let N := (accepted (space z)).card
  let T : ℕ := ∑ w : Fin (2^s), if bits w ∈ accepted (space z) then square s w else 0
  have hT : ∑ y ∈ accepted (space z), (∑ l, sign (y l))^2 = (T : ℝ) := by
    rw [show accepted (space z) = univ.filter (fun y => y ∈ accepted (space z)) by
      ext; simp, sum_filter, Nat.cast_sum, ← bits_bijective.sum_comp]
    refine sum_congr rfl fun w _ => ?_
    rw [← square_eq, Nat.cast_ite, Nat.cast_zero]
  have hle : T ≤ 36 * N := by
    have h3 : ∑ y ∈ accepted (space z), (∑ l, sign (y l))^2 ≤ ∑ _y ∈ accepted (space z), 36 := by
      refine sum_le_sum fun y _ => ?_
      have h4 : |∑ l, sign (y l)| ≤ 6 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h5 (l) : |sign (y l)| = 1 := by
          cases y l <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
        simp only [h5, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact_mod_cast (show s ≤ 6 by omega)
      nlinarith [abs_nonneg (∑ l, sign (y l)), sq_abs (∑ l, sign (y l))]
    rw [hT, sum_const, nsmul_eq_mul] at h3
    have h3 : (T:ℝ) ≤ N * 36 := h3
    have : T ≤ N * 36 := by exact_mod_cast h3
    omega
  have h6 : (stats s z.1.1 z.1.2 z.2.1 z.2.2 : ℤ) = 1000 * N + T := by
    rw [hT] at h1
    exact_mod_cast h1
  have h7 : (0:ℤ) ≤ value s z.1.1 z.1.2 z.2.1 z.2.2 + s * number s ∧
      value s z.1.1 z.1.2 z.2.1 z.2.2 + s * number s < 500 := by
    exact value_bounds hs hz.1 z.1.2.isLt z.2.2.isLt hz.2 z.2.1
  have h8 : (N:ℤ) = number s := by
    have : number s = 6 ∨ number s = 12 := by
      rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    omega
  refine ⟨h8, ?_⟩
  rw [hT]
  have : (T:ℤ) = value s z.1.1 z.1.2 z.2.1 z.2.2 + s * number s := by
    rw [h6, h8] at h2
    linarith
  exact_mod_cast this

/-! ## Dimension, support and injectivity -/

theorem pairRow_last {z : Code s} (hz : z.1.1 < z.1.2) : pairRow z z.1.2 = 1 := by
  simp [pairRow, hz.ne']

theorem pairRow_first {z : Code s} (hz : z.1.1 < z.1.2) : pairRow z z.1.1 = -sign z.2.1 := by
  simp [pairRow, hz.ne]

theorem pairRow_other {z : Code s} {l : Fin s} (h1 : l ≠ z.1.1) (h2 : l ≠ z.1.2) :
    pairRow z l = 0 := by simp [pairRow, h1, h2]

theorem circuitRow_last (z : Code s) : circuitRow z z.1.2 = 0 := by
  rw [circuitRow, ite_eq_right]
  exact fun h => (inside_iff.mp h).1 rfl

theorem circuitRow_other {z : Code s} {l : Fin s} (h1 : l ≠ z.1.1) (h2 : l ≠ z.1.2) :
    circuitRow z l = sign (bits z.2.2 l) := by
  rw [circuitRow, ite_eq_left]
  exact inside_iff.mpr ⟨fun h => h2 (Fin.ext h), Or.inr fun h => h1 (Fin.ext h)⟩

include hs in
theorem exists_other (a b c d : Fin s) : ∃ l : Fin s, l ≠ a ∧ l ≠ b ∧ l ≠ c ∧ l ≠ d := by
  have h : ({a, b, c, d} : Finset (Fin s)).card < (univ : Finset (Fin s)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_le_four (a := a) (b := b) (c := c) (d := d)
    omega
  obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert, mem_singleton, not_or] at hl
  exact ⟨l, hl⟩

include hs in
theorem finrank_relations {z : Code s} (hz : z.1.1 < z.1.2) : finrank ℝ (relations z) = 2 := by
  have h : LinearIndependent ℝ ![pairRow z, circuitRow z] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrFun hab z.1.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairRow_last hz, circuitRow_last,
      mul_one, mul_zero, add_zero, Pi.zero_apply] at h1
    obtain ⟨l, h2, h3, -⟩ := exists_other hs z.1.1 z.1.2 z.1.2 z.1.2
    have h4 := congrFun hab l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairRow_other h2 h3,
      circuitRow_other h2 h3, mul_zero, zero_add, Pi.zero_apply] at h4
    exact ⟨h1, (mul_eq_zero.mp h4).resolve_right (sign_ne_zero _)⟩
  have h2 := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at h2

theorem active_space {z : Code s} (hz : z.1.1 < z.1.2) : active (space z) = univ := by
  refine eq_univ_of_forall fun l => mem_active_perp.mpr ?_
  by_cases h1 : l = z.1.2
  · exact ⟨pairRow z, Submodule.subset_span (by simp), by rw [h1, pairRow_last hz]; exact one_ne_zero⟩
  by_cases h2 : l = z.1.1
  · exact ⟨pairRow z, Submodule.subset_span (by simp), by
      rw [h2, pairRow_first hz]; exact neg_ne_zero.mpr (sign_ne_zero _)⟩
  · exact ⟨circuitRow z, Submodule.subset_span (by simp), by
      rw [circuitRow_other h2 h1]; exact sign_ne_zero _⟩

include hs in
theorem space_level {z : Code s} (hz : Valid z) : space z ∈ level s 2 (3/4) := by
  have h1 : finrank ℝ (space z) + 2 = s := finrank_perp_iff.mpr (finrank_relations hs hz.1)
  have h2 := (words_spec hs hz).1
  have h3 : 2^finrank ℝ (space z) < 2 * (accepted (space z)).card ∧
      (2:ℝ)^2 * fair (space z) = 3/4 := by
    unfold fair
    rcases hs with h | h
    · have h4 : finrank ℝ (space z) = 3 := by omega
      have h5 : (accepted (space z)).card = 6 := by
        rw [number, ite_eq_left h] at h2
        exact_mod_cast h2
      rw [h4, h5]
      refine ⟨by norm_num, ?_⟩
      rw [show (2:ℝ)^s = 2^5 by rw [h]]
      norm_num
    · have h4 : finrank ℝ (space z) = 4 := by omega
      have h5 : (accepted (space z)).card = 12 := by
        rw [number, ite_eq_right (by omega)] at h2
        exact_mod_cast h2
      rw [h4, h5]
      refine ⟨by norm_num, ?_⟩
      rw [show (2:ℝ)^s = 2^6 by rw [h]]
      norm_num
  exact mem_filter.mpr ⟨strict_iff_count.mpr ⟨span_eq_of_strict h3.1, h1, h3.1⟩,
    active_space hz.1, h3.2⟩

theorem number_pos (s : ℕ) : (0:ℝ) < number s := by
  unfold number
  split <;> norm_num

include hs in
theorem tilt_space {z : Code s} (hz : Valid z) :
    tiltV (space z) = 2 * value s z.1.1 z.1.2 z.2.1 z.2.2 / number s := by
  obtain ⟨h1, h2⟩ := words_spec hs hz
  have h3 : ((accepted (space z)).card : ℝ) = number s := by exact_mod_cast h1
  have h4 : ∑ y ∈ accepted (space z), (∑ i, signs y i)^2 =
      (value s z.1.1 z.1.2 z.2.1 z.2.2 + s * number s : ℤ) := h2
  have h5 := (number_pos s).ne'
  rw [tiltV, active_space hz.1, sum_sub_distrib, h4, sum_const, nsmul_eq_mul, h3, card_univ,
    Fintype.card_fin]
  push_cast
  field_simp
  ring

include hs in
theorem space_injective {z z' : Code s} (hz : Valid z) (hz' : Valid z') (h : space z = space z') :
    z = z' := by
  have h := perp_injective h
  have h1 : pairRow z' ∈ relations z := h ▸ Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_other hs z.1.1 z.1.2 z'.1.1 z'.1.2
  have e (l) : a * pairRow z l + b * circuitRow z l = pairRow z' l := congrFun hab l
  have hb : b = 0 := by
    have := e l
    rw [pairRow_other l1 l2, circuitRow_other l1 l2, pairRow_other l3 l4, mul_zero, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right (sign_ne_zero _)
  simp only [hb, zero_mul, add_zero] at e
  have hmem {l} (hl : pairRow z' l ≠ 0) : l = z.1.1 ∨ l = z.1.2 := by
    by_contra hn
    rw [not_or] at hn
    refine hl ?_
    rw [← e, pairRow_other hn.1 hn.2, mul_zero]
  have m1 := hmem (l := z'.1.2) (by rw [pairRow_last hz'.1]; exact one_ne_zero)
  have m2 := hmem (l := z'.1.1) (by rw [pairRow_first hz'.1]; exact neg_ne_zero.mpr (sign_ne_zero _))
  have hz1 := hz.1
  have hz2 := hz'.1
  have p1 : z'.1.1 = z.1.1 ∧ z'.1.2 = z.1.2 := by
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rw [m1, m2] at hz2
    · exact absurd hz2 (lt_irrefl _)
    · exact absurd hz2 hz1.not_gt
    · exact ⟨m2, m1⟩
    · exact absurd hz2 (lt_irrefl _)
  have ha : a = 1 := by
    have := e z.1.2
    rwa [pairRow_last hz1, mul_one, ← p1.2, pairRow_last hz2] at this
  have ho : z.2.1 = z'.2.1 := by
    have := e z.1.1
    rw [ha, one_mul, pairRow_first hz1, ← p1.1, pairRow_first hz2, neg_inj] at this
    exact sign_inj.mp this
  have h2 : circuitRow z' ∈ relations z := h ▸ Submodule.subset_span (by simp)
  obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.mp h2
  have e' (l) : a' * pairRow z l + b' * circuitRow z l = circuitRow z' l := congrFun hab' l
  have ha' : a' = 0 := by
    have := e' z.1.2
    rwa [pairRow_last hz1, circuitRow_last, mul_one, mul_zero, add_zero, ← p1.2,
      circuitRow_last] at this
  simp only [ha', zero_mul, zero_add] at e'
  have hin (l : Fin s) : inside s z'.1.1 z'.1.2 l = inside s z.1.1 z.1.2 l := by rw [p1.1, p1.2]
  have norm1 {x : Code s} (hx : Valid x) (l : Fin s) (hl : inside s x.1.1 x.1.2 l = false ∨
      ∀ k < l.val, inside s x.1.1 x.1.2 k = false) : bits x.2.2 l = true := by
    have h3 := all_iff.mp hx.2 l l.isLt
    rcases Bool.or_eq_true _ _ ▸ h3 with h3 | h3
    · exact h3
    · rw [Bool.and_eq_true, Bool.not_eq_true'] at h3
      rcases hl with hl | hl
      · rw [hl] at h3
        exact absurd h3.1 (by decide)
      · refine absurd (all_iff.mpr fun k hk => ?_) (Bool.eq_false_iff.mp h3.2)
        rw [hl k hk]
        rfl
  have hf : ∃ k, inside s z.1.1 z.1.2 k = true ∧ k < s :=
    ⟨l, inside_iff.mpr ⟨fun h => l2 (Fin.ext h), Or.inr fun h => l1 (Fin.ext h)⟩, l.isLt⟩
  obtain ⟨f1, f2⟩ := Nat.find_spec hf
  let f : Fin s := ⟨Nat.find hf, f2⟩
  have f3 (k) (hk : k < f.val) : inside s z.1.1 z.1.2 k = false := by
    have := Nat.find_min hf hk
    rw [not_and'] at this
    exact Bool.eq_false_iff.mpr (this (hk.trans f.isLt))
  have g1 := norm1 hz f (Or.inr f3)
  have g2 := norm1 hz' f (Or.inr fun k hk => by rw [p1.1, p1.2]; exact f3 k hk)
  have hb' : b' = 1 := by
    have := e' f
    rw [circuitRow, circuitRow, hin, ite_eq_left f1, ite_eq_left f1, g1, g2] at this
    exact mul_right_cancel₀ (sign_ne_zero true) (this.trans (one_mul _).symm)
  have hc : z.2.2 = z'.2.2 := by
    refine bits_injective (funext fun l => ?_)
    cases hl : inside s z.1.1 z.1.2 l
    · rw [norm1 hz l (Or.inl hl), norm1 hz' l (Or.inl (by rw [hin, hl]))]
    · have := e' l
      rw [hb', one_mul, circuitRow, circuitRow, hin, ite_eq_left hl, ite_eq_left hl] at this
      exact sign_inj.mp this
  exact Prod.ext (Prod.ext p1.1.symm p1.2.symm) (Prod.ext ho hc)

end FiniteMath.Boundary.Expansion.Supp.Second
end
