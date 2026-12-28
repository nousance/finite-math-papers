module

public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Only the identity keeps a chamber of a finite reflection group -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace ChangingBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit normals of the mirrors, with their reflections r. -/
structure Roots (Φ : Finset E) (r : E → E ≃ₗᵢ[ℝ] E) : Prop where
  unit : ∀ a ∈ Φ, ‖a‖ = 1
  refl : ∀ a ∈ Φ, ∀ y, r a y = y - (2 * ⟪a, y⟫_ℝ) • a
  closed : ∀ a ∈ Φ, ∀ b ∈ Φ, r a b ∈ Φ
  neg : ∀ a ∈ Φ, -a ∈ Φ

/-- The normals pointing to the side of u. -/
def side (Φ : Finset E) (u : E) : Finset E := Φ.filter fun a => 0 < ⟪a, u⟫_ℝ

/-- A normal whose reflection moves u across its own mirror only. -/
def isSimple (Φ : Finset E) (r : E → E ≃ₗᵢ[ℝ] E) (u a : E) : Prop :=
  a ∈ side Φ u ∧ ∀ b ∈ side Φ u, b ≠ a → 0 < ⟪r a b, u⟫_ℝ

variable {Φ : Finset E} {r : E → E ≃ₗᵢ[ℝ] E} {u : E}

theorem Roots.self (h : Roots Φ r) {a : E} (ha : a ∈ Φ) : ⟪a, a⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit a ha]; norm_num

theorem Roots.twice (h : Roots Φ r) {a : E} (ha : a ∈ Φ) (y : E) : r a (r a y) = y := by
  rw [h.refl a ha (r a y), h.refl a ha y, inner_sub_right, inner_smul_right, h.self ha, sub_sub,
    ← add_smul]
  have : 2 * ⟪a, y⟫_ℝ + 2 * (⟪a, y⟫_ℝ - 2 * ⟪a, y⟫_ℝ * 1) = 0 := by ring
  rw [this, zero_smul, sub_zero]

theorem Roots.move (h : Roots Φ r) {a : E} (ha : a ∈ Φ) (x y : E) :
    ⟪r a x, y⟫_ℝ = ⟪x, r a y⟫_ℝ := by
  rw [h.refl a ha, h.refl a ha, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm a x]
  ring

/-- A normal that is not simple is a positive combination of two others. -/
theorem Roots.split (h : Roots Φ r) (off : ∀ a ∈ Φ, ⟪a, u⟫_ℝ ≠ 0) {a : E} (ha : a ∈ side Φ u)
    (ns : ¬ isSimple Φ r u a) : ∃ b ∈ side Φ u, ∃ c ∈ side Φ u, ∃ k : ℝ, 0 < k ∧ b ≠ a ∧
      b + c = k • a := by
  unfold isSimple at ns
  push Not at ns
  obtain ⟨b, hb, ne, le⟩ := ns ha
  obtain ⟨hb', pb⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha', pa⟩ := Finset.mem_filter.mp ha
  have hc := h.closed a ha' b hb'
  have lt : ⟪r a b, u⟫_ℝ < 0 := lt_of_le_of_ne le (off _ hc)
  have e : b + -(r a b) = (2 * ⟪a, b⟫_ℝ) • a := by rw [h.refl a ha' b]; abel
  refine ⟨b, hb, -(r a b), Finset.mem_filter.mpr ⟨h.neg _ hc, by rw [inner_neg_left]; linarith⟩,
    2 * ⟪a, b⟫_ℝ, ?_, ne, e⟩
  have h1 := congrArg (fun x => ⟪x, u⟫_ℝ) e
  simp only [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real] at h1
  by_contra no
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp no) pa.le
  linarith

/-- If some normal on the side of u is negative at y, a simple one is. -/
theorem Roots.simple_neg (h : Roots Φ r) (off : ∀ a ∈ Φ, ⟪a, u⟫_ℝ ≠ 0) (y : E)
    (ex : ∃ a ∈ side Φ u, ⟪a, y⟫_ℝ < 0) : ∃ a, isSimple Φ r u a ∧ ⟪a, y⟫_ℝ < 0 := by
  -- the first mirrors met on the way from u to y
  let t : E → ℝ := fun a => ⟪a, y⟫_ℝ / ⟪a, u⟫_ℝ
  obtain ⟨a₀, h0, n0⟩ := ex
  obtain ⟨a₁, h1, low⟩ := (side Φ u).exists_min_image t ⟨a₀, h0⟩
  let F := (side Φ u).filter fun a => t a = t a₁
  obtain ⟨a, haF, top⟩ := F.exists_max_image (fun a => ‖(⟪a, u⟫_ℝ)⁻¹ • a‖)
    ⟨a₁, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
  obtain ⟨ha, ta⟩ := Finset.mem_filter.mp haF
  have pos : ∀ b ∈ side Φ u, 0 < ⟪b, u⟫_ℝ := fun b hb => (Finset.mem_filter.mp hb).2
  have val : ∀ b ∈ side Φ u, ⟪b, y⟫_ℝ = t b * ⟪b, u⟫_ℝ := fun b hb => by
    simp only [t]; rw [div_mul_cancel₀ _ (pos b hb).ne']
  have t1 : t a₁ < 0 := lt_of_le_of_lt (low a₀ h0) (div_neg_of_neg_of_pos n0 (pos a₀ h0))
  refine ⟨a, ?_, by rw [val a ha, ta]; exact mul_neg_of_neg_of_pos t1 (pos a ha)⟩
  by_contra ns
  obtain ⟨b, hb, c, hc, k, hk, ne, e⟩ := h.split off ha ns
  have eu := congrArg (fun x => ⟪x, u⟫_ℝ) e
  have ey := congrArg (fun x => ⟪x, y⟫_ℝ) e
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at eu ey
  rw [val b hb, val c hc, val a ha, ta] at ey
  have pb := pos b hb
  have pc := pos c hc
  have pa := pos a ha
  have lb := low b hb
  have lc := low c hc
  have m1 := mul_nonneg (sub_nonneg.mpr lb) pb.le
  have m2 := mul_nonneg (sub_nonneg.mpr lc) pc.le
  have s0 : (t b - t a₁) * ⟪b, u⟫_ℝ + (t c - t a₁) * ⟪c, u⟫_ℝ = 0 := by
    have : t a₁ * (⟪b, u⟫_ℝ + ⟪c, u⟫_ℝ) = k * (t a₁ * ⟪a, u⟫_ℝ) := by rw [eu]; ring
    linarith
  have tb : t b = t a₁ := by
    have : (t b - t a₁) * ⟪b, u⟫_ℝ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right pb.ne')
  have tc : t c = t a₁ := by
    have : (t c - t a₁) * ⟪c, u⟫_ℝ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right pc.ne')
  have nb := top b (Finset.mem_filter.mpr ⟨hb, tb⟩)
  have nc := top c (Finset.mem_filter.mpr ⟨hc, tc⟩)
  -- a scaled is a proper average of b and c scaled
  set x := (⟪b, u⟫_ℝ)⁻¹ • b with hx
  set z := (⟪c, u⟫_ℝ)⁻¹ • c with hz
  set v := (⟪a, u⟫_ℝ)⁻¹ • a with hv
  set β := ⟪b, u⟫_ℝ / (k * ⟪a, u⟫_ℝ) with hβ
  set γ := ⟪c, u⟫_ℝ / (k * ⟪a, u⟫_ℝ) with hγ
  have β0 : 0 < β := by positivity
  have γ0 : 0 < γ := by positivity
  have sum1 : β + γ = 1 := by
    rw [hβ, hγ, ← add_div, eu, div_self (by positivity)]
  have av : v = β • x + γ • z := by
    rw [hx, hz, hβ, hγ, smul_smul, smul_smul,
      show ⟪b, u⟫_ℝ / (k * ⟪a, u⟫_ℝ) * (⟪b, u⟫_ℝ)⁻¹ = (k * ⟪a, u⟫_ℝ)⁻¹ by field_simp,
      show ⟪c, u⟫_ℝ / (k * ⟪a, u⟫_ℝ) * (⟪c, u⟫_ℝ)⁻¹ = (k * ⟪a, u⟫_ℝ)⁻¹ by field_simp,
      ← smul_add, e, smul_smul, hv]
    congr 1; field_simp
  have xz : x = z := by
    have sq : ‖v‖ ^ 2 = β * ‖x‖ ^ 2 + γ * ‖z‖ ^ 2 - β * γ * ‖x - z‖ ^ 2 := by
      rw [av, norm_add_sq_real, norm_sub_sq_real, norm_smul β x, norm_smul γ z, inner_smul_left,
        inner_smul_right, Real.norm_of_nonneg β0.le, Real.norm_of_nonneg γ0.le,
        RCLike.conj_to_real]
      have g : γ = 1 - β := by linarith
      rw [g]; ring
    have n1 : ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nb 2
    have n2 : ‖z‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nc 2
    have n3 : β * γ * ‖x - z‖ ^ 2 ≤ 0 := by
      have g : γ = 1 - β := by linarith
      nlinarith [mul_le_mul_of_nonneg_left n1 β0.le, mul_le_mul_of_nonneg_left n2 γ0.le]
    have n4 : ‖x - z‖ ^ 2 = 0 := by
      have : 0 < β * γ := mul_pos β0 γ0
      nlinarith [sq_nonneg ‖x - z‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp n4))
  have vx : v = x := by rw [av, ← xz, ← add_smul, sum1, one_smul]
  -- unit vectors with the same direction are equal
  refine ne ?_
  have ub := h.unit b (Finset.mem_filter.mp hb).1
  have ua := h.unit a (Finset.mem_filter.mp ha).1
  have nn : (⟪a, u⟫_ℝ)⁻¹ = (⟪b, u⟫_ℝ)⁻¹ := by
    have := congrArg norm vx
    rwa [hv, hx, norm_smul, norm_smul, ub, ua, mul_one, mul_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at this
  rw [hv, hx, nn] at vx
  exact (smul_right_injective E (inv_pos.mpr pb).ne' vx).symm

/-! ## Words in simple reflections -/

theorem Roots.self_neg (h : Roots Φ r) {a : E} (ha : a ∈ Φ) : r a a = -a := by
  rw [h.refl a ha, h.self ha, mul_one, two_smul]; abel

theorem Roots.conj (h : Roots Φ r) {a c : E} (ha : a ∈ Φ) (hc : c ∈ Φ) :
    r (r c a) = r c * r a * r c := by
  ext y
  change r (r c a) y = r c (r a (r c y))
  rw [h.refl _ (h.closed c hc a ha), h.refl a ha (r c y), map_sub, map_smul, h.twice hc,
    h.move hc a y]

theorem Roots.square (h : Roots Φ r) {a : E} (ha : a ∈ Φ) : r a * r a = 1 := by
  ext y; exact h.twice ha y

/-- The product of the reflections in a list. -/
def word (r : E → E ≃ₗᵢ[ℝ] E) (l : List E) : E ≃ₗᵢ[ℝ] E := (l.map r).prod

theorem word_cons (c : E) (l : List E) : word r (c :: l) = r c * word r l := by simp [word]

theorem isSimple.mem {a : E} (h : isSimple Φ r u a) : a ∈ Φ := (Finset.mem_filter.mp h.1).1

theorem Roots.keep (h : Roots Φ r) {c a : E} (hc : isSimple Φ r u c) (ha : a ∈ side Φ u)
    (ne : a ≠ c) : r c a ∈ side Φ u :=
  Finset.mem_filter.mpr ⟨h.closed c hc.mem a (Finset.mem_filter.mp ha).1, hc.2 a ha ne⟩

/-- Exchange: a reflection that brings a word back shortens it by one letter. -/
theorem Roots.exchange (h : Roots Φ r) : ∀ (l : List E), (∀ c ∈ l, isSimple Φ r u c) →
    ∀ a ∈ side Φ u, ⟪a, word r l u⟫_ℝ < 0 → ∃ l' : List E, (∀ c ∈ l', isSimple Φ r u c) ∧
      l'.length + 1 = l.length ∧ word r l' = r a * word r l := by
  intro l
  induction l with
  | nil =>
    intro _ a ha lt
    have := (Finset.mem_filter.mp ha).2
    have e : word r [] u = u := by simp [word]
    rw [e] at lt
    exact absurd lt (not_lt.mpr this.le)
  | cons c l ih =>
    intro hl a ha lt
    have hc := hl c List.mem_cons_self
    have hl' := fun d hd => hl d (List.mem_cons_of_mem c hd)
    by_cases e : a = c
    · subst e
      exact ⟨l, hl', by simp, by rw [word_cons, ← mul_assoc, h.square hc.mem, one_mul]⟩
    · rw [word_cons] at lt
      have lt' : ⟪r c a, word r l u⟫_ℝ < 0 := by rw [h.move hc.mem]; exact lt
      obtain ⟨l', s', len, w⟩ := ih hl' _ (h.keep hc ha e) lt'
      refine ⟨c :: l', fun d hd => ?_, by simp only [List.length_cons]; omega, ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · exact s' d hd
      · rw [word_cons, w, h.conj (Finset.mem_filter.mp ha).1 hc.mem, word_cons]
        simp only [← mul_assoc]
        rw [h.square hc.mem, one_mul]

/-- The mirrors between u and y. -/
def between (Φ : Finset E) (u y : E) : Finset E := (side Φ u).filter fun b => ⟪b, y⟫_ℝ < 0

/-- A simple reflection changes the number of mirrors by one. -/
theorem Roots.step (h : Roots Φ r) {a : E} (ha : isSimple Φ r u a) (y : E) :
    ((between Φ u (r a y)).erase a).card = ((between Φ u y).erase a).card ∧
    (a ∈ between Φ u (r a y) ↔ 0 < ⟪a, y⟫_ℝ) := by
  have move : ∀ b ∈ side Φ u, b ≠ a → r a b ∈ side Φ u ∧ r a b ≠ a := by
    intro b hb ne
    refine ⟨h.keep ha hb ne, fun e => ?_⟩
    have : b = -a := by rw [← h.twice ha.mem b, e, h.self_neg ha.mem]
    have p1 := (Finset.mem_filter.mp hb).2
    have p2 := (Finset.mem_filter.mp ha.1).2
    rw [this, inner_neg_left] at p1
    linarith
  refine ⟨?_, ?_⟩
  · refine Finset.card_bij' (fun b _ => r a b) (fun b _ => r a b) (fun b hb => ?_) (fun b hb => ?_)
      (fun b _ => h.twice ha.mem b) (fun b _ => h.twice ha.mem b)
    all_goals
      obtain ⟨ne, hb⟩ := Finset.mem_erase.mp hb
      obtain ⟨hb, lt⟩ := Finset.mem_filter.mp hb
      obtain ⟨m1, m2⟩ := move b hb ne
      refine Finset.mem_erase.mpr ⟨m2, Finset.mem_filter.mpr ⟨m1, ?_⟩⟩
    · rw [h.move ha.mem]; exact lt
    · rw [h.move ha.mem, h.twice ha.mem]; exact lt
  · unfold between
    rw [Finset.mem_filter, ← h.move ha.mem, h.self_neg ha.mem, inner_neg_left, neg_lt_zero]
    exact ⟨fun k => k.2, fun k => ⟨ha.1, k⟩⟩

/-- Products of simple reflections have words as long as the number of mirrors crossed. -/
theorem Roots.words (h : Roots Φ r) (off : ∀ a ∈ Φ, ⟪a, u⟫_ℝ ≠ 0) (w : E ≃ₗᵢ[ℝ] E)
    (hw : w ∈ Subgroup.closure {g | ∃ a, isSimple Φ r u a ∧ g = r a}) :
    (∀ b ∈ Φ, ⟪b, w u⟫_ℝ ≠ 0) ∧ ∃ l : List E, (∀ c ∈ l, isSimple Φ r u c) ∧ word r l = w ∧
      l.length = (between Φ u (w u)).card := by
  have step : ∀ a, isSimple Φ r u a → ∀ w : E ≃ₗᵢ[ℝ] E,
      ((∀ b ∈ Φ, ⟪b, w u⟫_ℝ ≠ 0) ∧ ∃ l : List E, (∀ c ∈ l, isSimple Φ r u c) ∧ word r l = w ∧
        l.length = (between Φ u (w u)).card) →
      ((∀ b ∈ Φ, ⟪b, (r a * w) u⟫_ℝ ≠ 0) ∧ ∃ l : List E, (∀ c ∈ l, isSimple Φ r u c) ∧
        word r l = r a * w ∧ l.length = (between Φ u ((r a * w) u)).card) := by
    rintro a ha w ⟨ne, l, hl, rfl, len⟩
    refine ⟨fun b hb => ?_, ?_⟩
    · change ⟪b, r a (word r l u)⟫_ℝ ≠ 0
      rw [← h.move ha.mem]; exact ne _ (h.closed a ha.mem b hb)
    · obtain ⟨s1, s2⟩ := h.step ha (word r l u)
      rcases lt_or_gt_of_ne (ne a ha.mem) with lt | gt
      · obtain ⟨l', hl', len', e⟩ := h.exchange l hl a ha.1 lt
        refine ⟨l', hl', e, ?_⟩
        have m1 : a ∉ between Φ u (r a (word r l u)) := fun k => absurd (s2.mp k) (not_lt.mpr lt.le)
        have m2 : a ∈ between Φ u (word r l u) := Finset.mem_filter.mpr ⟨ha.1, lt⟩
        rw [Finset.erase_eq_of_notMem m1, Finset.card_erase_of_mem m2] at s1
        change l'.length = (between Φ u (r a (word r l u))).card
        omega
      · refine ⟨a :: l, fun c hc => ?_, word_cons a l, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact ha
          · exact hl c hc
        · have m1 := s2.mpr gt
          have m2 : a ∉ between Φ u (word r l u) := fun k =>
            absurd (Finset.mem_filter.mp k).2 (not_lt.mpr gt.le)
          rw [Finset.erase_eq_of_notMem m2, Finset.card_erase_of_mem m1] at s1
          have := Finset.card_pos.mpr ⟨a, m1⟩
          change l.length + 1 = (between Φ u (r a (word r l u))).card
          omega
  induction hw using Subgroup.closure_induction_left with
  | one =>
    refine ⟨off, [], by simp, by simp [word], ?_⟩
    have : between Φ u u = ∅ := Finset.filter_eq_empty_iff.mpr fun b hb =>
      not_lt.mpr (Finset.mem_filter.mp hb).2.le
    change 0 = (between Φ u u).card
    rw [this]; rfl
  | mul_left x hx y _ ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact step a ha y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    have : (r a)⁻¹ = r a := inv_eq_of_mul_eq_one_left (h.square ha.mem)
    rw [this]
    exact step a ha y ih

/-- The simple reflections generate all reflections. -/
theorem Roots.generate (h : Roots Φ r) (off : ∀ a ∈ Φ, ⟪a, u⟫_ℝ ≠ 0) :
    ∀ a ∈ side Φ u, r a ∈ Subgroup.closure {g | ∃ a, isSimple Φ r u a ∧ g = r a} := by
  by_contra no
  push Not at no
  obtain ⟨a₀, h0, n0⟩ := no
  obtain ⟨a, ha, low⟩ := ((side Φ u).filter fun a =>
    r a ∉ Subgroup.closure {g | ∃ a, isSimple Φ r u a ∧ g = r a}).exists_min_image
      (fun a => ⟪a, u⟫_ℝ) ⟨a₀, Finset.mem_filter.mpr ⟨h0, n0⟩⟩
  obtain ⟨ha, out⟩ := Finset.mem_filter.mp ha
  have haΦ := (Finset.mem_filter.mp ha).1
  obtain ⟨c, hc, lt⟩ := h.simple_neg off (-a) ⟨a, ha, by
    rw [inner_neg_right, h.self haΦ]; norm_num⟩
  rw [inner_neg_right, neg_lt_zero] at lt
  have mem : ∀ {c}, isSimple Φ r u c →
      r c ∈ Subgroup.closure {g | ∃ a, isSimple Φ r u a ∧ g = r a} :=
    fun {c} hc => Subgroup.subset_closure ⟨c, hc, rfl⟩
  have ne : a ≠ c := by rintro rfl; exact out (mem hc)
  have up := h.keep hc ha ne
  have small : ⟪r c a, u⟫_ℝ < ⟪a, u⟫_ℝ := by
    rw [h.refl c hc.mem, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have := mul_pos (mul_pos two_pos lt) (Finset.mem_filter.mp hc.1).2
    linarith
  have inn : r (r c a) ∈ Subgroup.closure {g | ∃ a, isSimple Φ r u a ∧ g = r a} := by
    by_contra k
    exact absurd (low _ (Finset.mem_filter.mpr ⟨up, k⟩)) (not_le.mpr small)
  refine out ?_
  have e : r a = r c * r (r c a) * r c := by
    rw [h.conj haΦ hc.mem]
    have := h.square hc.mem
    calc r a = (r c * r c) * r a * (r c * r c) := by rw [this, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  exact mul_mem (mul_mem (mem hc) inn) (mem hc)

/-- An element of the group that keeps u on its side of every mirror is the identity. -/
theorem Roots.free (h : Roots Φ r) (off : ∀ a ∈ Φ, ⟪a, u⟫_ℝ ≠ 0) {w : E ≃ₗᵢ[ℝ] E}
    (hw : w ∈ Subgroup.closure {g | ∃ a ∈ Φ, g = r a})
    (same : ∀ a ∈ Φ, 0 < ⟪a, u⟫_ℝ → 0 < ⟪a, w u⟫_ℝ) : w = 1 := by
  have le : Subgroup.closure {g | ∃ a ∈ Φ, g = r a} ≤
      Subgroup.closure {g | ∃ a, isSimple Φ r u a ∧ g = r a} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    rcases lt_or_gt_of_ne (off a ha) with lt | gt
    · have m : -a ∈ side Φ u := Finset.mem_filter.mpr ⟨h.neg a ha, by
        rw [inner_neg_left]; linarith⟩
      have : r a = r (-a) := by
        ext y
        rw [h.refl a ha, h.refl _ (h.neg a ha), inner_neg_left, mul_neg, neg_smul_neg]
      rw [this]
      exact h.generate off _ m
    · exact h.generate off a (Finset.mem_filter.mpr ⟨ha, gt⟩)
  obtain ⟨_, l, _, e, len⟩ := h.words off w (le hw)
  have : between Φ u (w u) = ∅ := Finset.filter_eq_empty_iff.mpr fun b hb => by
    obtain ⟨hb, pb⟩ := Finset.mem_filter.mp hb
    exact not_lt.mpr (same b hb pb).le
  rw [this, Finset.card_empty] at len
  rw [← e, List.length_eq_zero_iff.mp len]
  simp [word]

end ChangingBlocks
