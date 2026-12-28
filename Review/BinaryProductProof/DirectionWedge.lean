module

public import Review.BinaryProductProof.DirectionModel

@[expose] public section

/-! # A simplex times a cube -/

noncomputable section
namespace SignProjection.Polytope.Wedge

open Set Module
open scoped Classical

variable {m k : ℕ}

abbrev Point (m k : ℕ) := Option (Fin m) × (Fin k → Bool)
abbrev Side (m k : ℕ) := Option (Fin m) ⊕ (Fin k × Bool)

/-- The origin and the unit vectors. -/
def corner (o : Option (Fin m)) : Fin m → ℝ := o.elim 0 fun i => Pi.single i 1

def point (p : Point m k) : Space (m + k) := Fin.append (corner p.1) fun j => digit (p.2 j)

def normal : Side m k → Space (m + k)
  | .inl none => Fin.append 1 0
  | .inl (some i) => Fin.append (Pi.single i (-1)) 0
  | .inr (j, false) => Fin.append 0 (Pi.single j (-1))
  | .inr (j, true) => Fin.append 0 (Pi.single j 1)

def bound : Side m k → ℝ
  | .inl none => 1
  | .inl (some _) => 0
  | .inr (_, b) => digit b

theorem corner_injective : Function.Injective (corner : Option (Fin m) → _) := by
  rintro (_ | i) (_ | j) e
  · rfl
  · have := congrFun e j; simp [corner] at this
  · have := congrFun e i; simp [corner] at this
  · by_cases h : i = j
    · rw [h]
    · have := congrFun e i; simp [corner, h] at this

theorem point_injective : Function.Injective (point : Point m k → _) := by
  rintro ⟨o, v⟩ ⟨o', v'⟩ e
  obtain ⟨a, b⟩ := append_inj e
  rw [Prod.mk.injEq]
  exact ⟨corner_injective a, funext fun j => digit_inj (congrFun b j)⟩

theorem mem_iff (x : Space (m + k)) : (∀ j : Side m k, normal j ⬝ᵥ x ≤ bound j) ↔
    x ∈ wedge (d := m + k) m := by
  have s : ∑ i : Fin (m + k) with i.val < m, x i = ∑ i, x (Fin.castAdd k i) := by
    rw [Finset.sum_filter, Fin.sum_univ_add]; simp
  change _ ↔ (_ ∧ _ ∧ _)
  rw [s]
  constructor
  · intro h
    rw [split x] at h
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · have := h (.inl (some i))
        simp only [normal, bound, dot_append, single_dotProduct, zero_dotProduct] at this
        linarith
      · have := h (.inr (j, false))
        simp only [normal, bound, dot_append, single_dotProduct, zero_dotProduct, digit] at this
        simp at this; linarith
    · have := h (.inl none)
      simp only [normal, bound, dot_append, one_dotProduct, zero_dotProduct] at this
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd m j := ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
      have := h (.inr (j, true))
      simp only [normal, bound, dot_append, single_dotProduct, zero_dotProduct, digit] at this
      simp at this; linarith
  · rintro ⟨pos, sum, hi⟩ j
    rw [split x]
    rcases j with (_ | i) | ⟨j, b⟩
    · simp only [normal, bound, dot_append, one_dotProduct, zero_dotProduct]; linarith
    · simp only [normal, bound, dot_append, single_dotProduct, zero_dotProduct]
      linarith [pos (Fin.castAdd k i)]
    · have a := pos (Fin.natAdd m j)
      have b' := hi (Fin.natAdd m j) (by simp)
      cases b <;> simp only [normal, bound, dot_append, single_dotProduct, zero_dotProduct, digit] <;>
        simp <;> linarith

theorem hull (x : Space (m + k)) (h : ∀ j : Side m k, normal j ⬝ᵥ x ≤ bound j) :
    x ∈ convexHull ℝ (range (point : Point m k → _)) := by
  obtain ⟨pos, le, hi⟩ := (mem_iff x).1 h
  have s : ∑ i : Fin (m + k) with i.val < m, x i = ∑ i, x (Fin.castAdd k i) := by
    rw [Finset.sum_filter, Fin.sum_univ_add]; simp
  rw [s] at le
  set C := convexHull ℝ (range (point : Point m k → Space (m + k))) with hC
  set z := fun j => x (Fin.natAdd m j) with hz
  have base : ∀ o : Option (Fin m), (Fin.append (corner o) z : Space (m + k)) ∈ C := by
    intro o
    refine cube_hull (S := {y | (Fin.append (corner o) y : Space (m + k)) ∈ C}) ?_ ?_
      fun j => ⟨pos _, hi _ (by simp)⟩
    · intro a ha b hb s t sn tn st
      have := (convex_convexHull ℝ _) ha hb sn tn st
      change (Fin.append (corner o) (s • a + t • b) : Space (m + k)) ∈ C
      convert this using 1
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [← add_mul, st]
      · simp
    · intro w
      exact subset_convexHull ℝ _ ⟨(o, w), rfl⟩
  let w : Option (Fin m) → ℝ := fun o => o.elim (1 - ∑ i, x (Fin.castAdd k i))
    fun i => x (Fin.castAdd k i)
  have total : ∑ o, w o = 1 := by rw [Fintype.sum_option]; simp [w]
  have sum : ∑ o, w o • (Fin.append (corner o) z : Space (m + k)) = x := by
    funext i
    rw [Finset.sum_apply]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Pi.smul_apply, Fin.append_left, smul_eq_mul, Fintype.sum_option]
      simp only [w, corner, Option.elim, Pi.zero_apply, mul_zero, zero_add]
      rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb.symm, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one]
    · simp only [Pi.smul_apply, Fin.append_right, smul_eq_mul]
      rw [← Finset.sum_mul, total, one_mul]
  rw [← sum]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) total fun o _ => base o
  rcases o with _ | i
  · exact sub_nonneg.2 le
  · exact pos _

theorem levels : ∀ (j : Side m k), ∀ x ∈ range (point : Point m k → _),
    normal j ⬝ᵥ x = bound j ∨ normal j ⬝ᵥ x = bound j - 1 := by
  rintro ((_ | i) | ⟨j, b⟩) _ ⟨⟨o, w⟩, rfl⟩
  · rcases o with _ | l <;> simp [normal, point, bound, dot_append, corner]
  · rcases o with _ | l
    · simp [normal, point, bound, dot_append, corner]
    · by_cases h : i = l
      · subst h; simp [normal, point, bound, dot_append, corner]
      · simp [normal, point, bound, dot_append, corner, h]
  · cases b <;> cases e : w j <;> simp [normal, point, bound, dot_append, digit, e]

theorem full (z : Space (m + k)) (t : ℝ)
    (h : ∀ x ∈ range (point : Point m k → _), z ⬝ᵥ x = t) : z = 0 := by
  rw [split z] at h ⊢
  set p := fun i => z (Fin.castAdd k i)
  set q := fun j => z (Fin.natAdd m j)
  have t0 : t = 0 := by
    have := h _ ⟨(none, fun _ => false), rfl⟩
    simp only [point, corner, Option.elim, dot_append, digit, dotProduct_zero] at this
    simpa [dotProduct] using this.symm
  have hp : p = 0 := by
    funext i
    have := h _ ⟨(some i, fun _ => false), rfl⟩
    simp only [point, corner, Option.elim, dot_append, digit] at this
    simp [t0, dotProduct_single] at this
    simpa [dotProduct] using this
  have hq : q = 0 := by
    funext j
    have := h (Fin.append (corner none) (Pi.single j 1)) ⟨(none, fun l => decide (l = j)), by
      simp only [point]; congr 1; funext l
      by_cases e : l = j
      · subst e; simp [digit]
      · simp [digit, e]⟩
    rw [dot_append, dotProduct_single, t0, hp, zero_dotProduct] at this
    simpa using this
  rw [hp, hq, append_zero]

theorem frame (hm : 1 ≤ m) :
    Frame (range (point : Point m k → _)) (normal : Side m k → _) bound where
  finite := finite_range _
  nonempty := ⟨_, (none, fun _ => false), rfl⟩
  binary := by
    rintro _ ⟨⟨o, w⟩, rfl⟩ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rcases o with _ | l
      · simp [point, corner]
      · by_cases h : i = l
        · subst h; simp [point, corner]
        · simp [point, corner, h]
    · simpa [point] using digit_or (w i)
  hull := hull
  levels := levels
  ne := by
    rintro ((_ | i) | ⟨j, b⟩) e
    · have := congrFun (append_inj (e.trans append_zero.symm)).1 ⟨0, hm⟩; simp at this
    · have := congrFun e (Fin.castAdd k i); simp [normal] at this
    · cases b <;> · have := congrFun e (Fin.natAdd m j); simp [normal] at this
  full := full
  rigid := by
    intro j z t h
    rw [split z] at h ⊢
    set p := fun i => z (Fin.castAdd k i)
    set q := fun j => z (Fin.natAdd m j)
    have one : ∀ j : Fin k, (fun l => digit (decide (l = j))) = (Pi.single j 1 : Fin k → ℝ) := by
      intro j; funext l
      by_cases e : l = j
      · subst e; simp [digit]
      · simp [digit, e]
    have none' : (fun _ : Fin k => digit false) = 0 := by funext l; simp [digit]
    -- values at the points with a word equal to zero or to a unit vector
    have z0 : ∀ o : Option (Fin m), normal j ⬝ᵥ (Fin.append (corner o) 0 : Space (m + k)) = bound j →
        p ⬝ᵥ corner o = t := by
      intro o e
      have := h (Fin.append (corner o) 0) ⟨(o, fun _ => false), by simp only [point, none']⟩ e
      simpa [dot_append] using this
    have z1 : ∀ (o : Option (Fin m)) (l : Fin k),
        normal j ⬝ᵥ (Fin.append (corner o) (Pi.single l 1) : Space (m + k)) = bound j →
        p ⬝ᵥ corner o + q l = t := by
      intro o l e
      have := h (Fin.append (corner o) (Pi.single l 1)) ⟨(o, fun n => decide (n = l)), by
        simp only [point, one]⟩ e
      simpa [dot_append] using this
    rcases j with (_ | i) | ⟨j, b⟩
    · have a : ∀ i, p i = t := fun i => by
        simpa [corner] using z0 (some i) (by simp [normal, bound, dot_append, corner])
      have c : q = 0 := by
        funext l
        have := z1 (some ⟨0, hm⟩) l (by simp [normal, bound, dot_append, corner])
        simp only [corner, Option.elim, dotProduct_single, mul_one, a] at this
        simpa using this
      refine ⟨t, ?_, by simp [bound]⟩
      rw [normal, append_smul, c, smul_zero]
      congr 1; funext i; simp [a]
    · have t0 : t = 0 := by
        simpa [corner] using (z0 none (by simp [normal, bound, dot_append, corner])).symm
      have a : ∀ l, l ≠ i → p l = 0 := fun l ne => by
        simpa [corner, t0] using z0 (some l) (by simp [normal, bound, dot_append, corner, ne.symm])
      have c : q = 0 := by
        funext l
        simpa [corner, t0] using z1 none l (by simp [normal, bound, dot_append, corner])
      refine ⟨-p i, ?_, by simp [t0, bound]⟩
      rw [normal, append_smul, c, smul_zero]
      congr 1; funext l
      by_cases e : l = i
      · subst e; simp
      · simp [a l e, e]
    · cases b
      · have t0 : t = 0 := by
          simpa [corner] using (z0 none (by simp [normal, bound, dot_append, corner, digit])).symm
        have a : p = 0 := by
          funext l
          simpa [corner, t0] using z0 (some l) (by simp [normal, bound, dot_append, digit])
        have c : ∀ l, l ≠ j → q l = 0 := fun l ne => by
          simpa [corner, t0] using z1 none l (by simp [normal, bound, dot_append, digit, ne.symm])
        refine ⟨-q j, ?_, by simp [t0, bound, digit]⟩
        rw [normal, append_smul, a, smul_zero]
        congr 1; funext l
        by_cases e : l = j
        · subst e; simp
        · simp [c l e, e]
      · have tj : q j = t := by
          simpa [corner] using z1 none j (by simp [normal, bound, dot_append, digit])
        have a : p = 0 := by
          funext l
          have := z1 (some l) j (by simp [normal, bound, dot_append, digit])
          simpa [corner, tj] using this
        have c : ∀ l, l ≠ j → q l = 0 := fun l ne => by
          have := h (point (none, fun n => decide (n = j ∨ n = l))) ⟨_, rfl⟩ (by
            simp [normal, point, bound, dot_append, digit])
          rw [point, dot_append, a, zero_dotProduct, zero_add] at this
          have s : q ⬝ᵥ (fun n => digit (decide (n = j ∨ n = l))) = q j + q l := by
            rw [show (fun n => digit (decide (n = j ∨ n = l))) =
              (Pi.single j 1 + Pi.single l 1 : Fin k → ℝ) by
                funext n
                by_cases a : n = j
                · subst a; simp [digit, ne.symm]
                · by_cases b : n = l
                  · subst b; simp [digit, a]
                  · simp [digit, a, b]]
            simp [dotProduct_add]
          rw [s, tj] at this; linarith
        refine ⟨t, ?_, by simp [bound, digit]⟩
        rw [normal, append_smul, a, smul_zero]
        congr 1; funext l
        by_cases e : l = j
        · subst e; simp [tj]
        · simp [c l e, e]

/-- The direction of an inequality. Only the two bounds of one cube coordinate agree. -/
def way : Side m k → Option (Fin m) ⊕ Fin k := Sum.map id Prod.fst

theorem apart (hm : 2 ≤ m) (i j : Side m k) (r : ℝ) (e : normal j = r • normal i) :
    way i = way j := by
  have on : ∀ {n : ℕ} (i j : Fin n) (x y : ℝ), x ≠ 0 →
      (Pi.single j x : Fin n → ℝ) = r • Pi.single i y → i = j := by
    intro n i j x y ne e
    by_contra h
    have := congrFun e j
    rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h), smul_zero] at this
    exact ne this
  have other : ∀ i : Fin m, ∃ l, l ≠ i := fun i => by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨_, Ne.symm h⟩
  have right : ∀ (j : Fin k) b, normal (.inr (j, b) : Side m k) =
      Fin.append 0 (Pi.single j (if b then 1 else -1)) := by
    intro j b; cases b <;> simp [normal]
  rcases i with (_ | i) | ⟨i, b⟩ <;> rcases j with (_ | j) | ⟨j, b'⟩ <;>
    (try rw [right] at e) <;> (try rw [right] at e) <;> (try simp only [normal] at e) <;>
    rw [append_smul] at e <;> obtain ⟨a, c⟩ := append_inj e
  · obtain ⟨l, ne⟩ := other j
    have x := congrFun a l
    have y := congrFun a j
    simp [ne] at x y
    linarith
  · have x := congrFun a ⟨0, by omega⟩
    have y := congrFun c j
    cases b' <;> simp at x y
  · obtain ⟨l, ne⟩ := other i
    have x := congrFun a l
    simp [ne] at x
  · rw [on i j _ _ (by norm_num) a]
  · have y := congrFun c j
    cases b' <;> simp at y
  · have x := congrFun a ⟨0, by omega⟩
    simp at x
  · have x := congrFun a j
    simp at x
  · have : i = j := on i j _ _ (by cases b' <;> norm_num) c
    rw [this]; rfl

theorem hull_eq : convexHull ℝ (range (point : Point m k → _)) = wedge (d := m + k) m := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => hull x ((mem_iff x).2 hx)
  refine (mem_iff x).1 fun j => convexHull_min (fun x hx => ?_) (halfspace (normal j) (bound j)) hx
  change normal j ⬝ᵥ x ≤ bound j
  rcases levels j x hx with e | e <;> rw [e]
  linarith

theorem counts (hm : 2 ≤ m) : TwoLevel (wedge (d := m + k) m) ∧
    (vertices (wedge (d := m + k) m)).ncard = (m + 1) * 2 ^ k ∧
    (directions (wedge (d := m + k) m)).ncard = m + 1 + k ∧
    (facets (wedge (d := m + k) m)).ncard = m + 1 + 2 * k := by
  have F := frame (k := k) (by omega : 1 ≤ m)
  rw [← hull_eq]
  refine ⟨F.twoLevel, ?_, ?_, ?_⟩
  · rw [F.vertices_eq, ← image_univ, point_injective.injOn.ncard_image, ncard_univ,
      Nat.card_eq_fintype_card]
    simp
  · rw [F.directions_card way ?_ ?_ (apart hm)]
    · simp
    · rintro (o | j)
      · exact ⟨.inl o, rfl⟩
      · exact ⟨.inr (j, false), rfl⟩
    · rintro (o | ⟨i, b⟩) (o' | ⟨j, b'⟩) e
      · obtain rfl : o = o' := by simpa [way] using e
        exact ⟨1, one_ne_zero, by rw [one_smul]⟩
      · simp [way] at e
      · simp [way] at e
      · obtain rfl : i = j := by simpa [way] using e
        by_cases h : b = b'
        · exact ⟨1, one_ne_zero, by rw [one_smul, h]⟩
        · refine ⟨-1, by norm_num, ?_⟩
          cases b <;> cases b' <;> simp only [normal, neg_one_smul, neg_append, neg_zero,
            ← Pi.single_neg, neg_neg, not_true] at h ⊢
  · rw [F.facets_card fun i j r e e' => ?_]
    · simp [mul_comm]
    · have w := apart hm i j r e
      rcases i with (o | ⟨i, b⟩) <;> rcases j with (o' | ⟨j, b'⟩)
      · rw [show o = o' by simpa [way] using w]
      · simp [way] at w
      · simp [way] at w
      · obtain rfl : i = j := by simpa [way] using w
        cases b <;> cases b' <;> simp only [normal, bound, append_smul] at e e'
        · rfl
        · simp [digit] at e'
        · have := congrFun (append_inj e).2 i
          simp [digit] at e' this
          rw [← this] at e'; norm_num at e'
        · rfl

end SignProjection.Polytope.Wedge
