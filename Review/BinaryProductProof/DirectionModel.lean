module

public import Review.BinaryProductProof.DirectionFrame

@[expose] public section

/-! # Pyramids over a cube, and a simplex times a cube

Both polytopes are the hulls of zero-one points in `m + k` coordinates. Each inequality is
determined by its tight points. This gives the numbers of vertices, facets and directions. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

/-- Successive pyramids over the cube in the first `m` coordinates. -/
def pyramid {d : ℕ} (m : ℕ) : Set (Space d) :=
  convexHull ℝ ({x | (∀ i, i.val < m → x i = 0 ∨ x i = 1) ∧ ∀ i, m ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, m ≤ i.val ∧ x = Pi.single i 1})

/-- A simplex in the first `m` coordinates times a cube in the others. -/
def wedge {d : ℕ} (m : ℕ) : Set (Space d) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i with i.val < m, x i ≤ 1 ∧ ∀ i, m ≤ i.val → x i ≤ 1}

variable {m k : ℕ}

def digit (b : Bool) : ℝ := if b then 1 else 0

theorem digit_or (b : Bool) : digit b = 0 ∨ digit b = 1 := by cases b <;> simp [digit]

theorem digit_inj : Function.Injective digit := by
  intro a b; cases a <;> cases b <;> simp [digit]

theorem digit_surj {x : ℝ} (h : x = 0 ∨ x = 1) : ∃ b, digit b = x := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem append_inj {a a' : Fin m → ℝ} {b b' : Fin k → ℝ}
    (e : (Fin.append a b : Space (m + k)) = Fin.append a' b') : a = a' ∧ b = b' := by
  constructor
  · funext i; simpa using congrFun e (Fin.castAdd k i)
  · funext i; simpa using congrFun e (Fin.natAdd m i)

theorem append_smul (r : ℝ) (a : Fin m → ℝ) (b : Fin k → ℝ) :
    r • (Fin.append a b : Space (m + k)) = Fin.append (r • a) (r • b) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem append_zero : (Fin.append 0 0 : Space (m + k)) = 0 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The cube of zero-one words has the expected hull. -/
theorem cube_hull {n : ℕ} {S : Set (Space n)} (cv : Convex ℝ S)
    (words : ∀ w : Fin n → Bool, (fun i => digit (w i)) ∈ S) {x : Space n}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : x ∈ S := by
  have mem : x ∈ convexHull ℝ (univ.pi fun _ : Fin n => ({0, 1} : Set ℝ)) := by
    rw [convexHull_pi]
    intro i _
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
    exact hx i
  refine convexHull_min (fun w hw => ?_) cv mem
  choose b hb using fun i => digit_surj (hw i trivial)
  have := words b
  rwa [show (fun i => digit (b i)) = w from funext hb] at this

/-! ## Pyramids -/

namespace Pyramid

abbrev Point (m k : ℕ) := (Fin m → Bool) ⊕ Fin k
abbrev Side (m k : ℕ) := (Fin m × Bool) ⊕ Fin k

def point : Point m k → Space (m + k)
  | .inl w => Fin.append (fun i => digit (w i)) 0
  | .inr j => Fin.append 0 (Pi.single j 1)

def normal : Side m k → Space (m + k)
  | .inl (i, false) => Fin.append (Pi.single i (-1)) 0
  | .inl (i, true) => Fin.append (Pi.single i 1) 1
  | .inr j => Fin.append 0 (Pi.single j (-1))

def bound : Side m k → ℝ
  | .inl (_, b) => digit b
  | .inr _ => 0

theorem point_injective : Function.Injective (point : Point m k → _) := by
  rintro (v | i) (w | j) e
  · congr 1; funext i
    exact digit_inj (congrFun (append_inj e).1 i)
  · have := congrFun (append_inj e).2 j
    simp at this
  · have := congrFun (append_inj e).2 i
    simp at this
  · have := congrFun (append_inj e).2 i
    simp only [Pi.single_eq_same] at this
    by_cases h : i = j
    · rw [h]
    · rw [Pi.single_eq_of_ne h] at this; norm_num at this

theorem words {i : Fin m} : (Fin.append (Pi.single i 1) 0 : Space (m + k)) =
    point (.inl fun l => decide (l = i)) := by
  simp only [point]; congr 1; funext l
  by_cases h : l = i
  · subst h; simp [digit]
  · simp [digit, h]

theorem hull (hm : 1 ≤ m) (x : Space (m + k)) (h : ∀ j, normal j ⬝ᵥ x ≤ bound j) :
    x ∈ convexHull ℝ (range (point : Point m k → _)) := by
  rw [split x] at h ⊢
  set p := fun i => x (Fin.castAdd k i) with hp
  set z := fun j => x (Fin.natAdd m j) with hz
  set τ := ∑ j, z j with hτ
  have lo : ∀ i, 0 ≤ p i := fun i => by
    have := h (.inl (i, false))
    simp only [normal, bound, dot_append, digit, single_dotProduct, zero_dotProduct] at this
    simp at this; linarith
  have hi : ∀ i, p i ≤ 1 - τ := fun i => by
    have := h (.inl (i, true))
    simp only [normal, bound, dot_append, digit, single_dotProduct, one_dotProduct] at this
    simp at this; linarith
  have zp : ∀ j, 0 ≤ z j := fun j => by
    have := h (.inr j)
    simp only [normal, bound, dot_append, single_dotProduct, zero_dotProduct] at this
    simp at this; linarith
  have τ1 : 0 ≤ 1 - τ := (lo ⟨0, hm⟩).trans (hi ⟨0, hm⟩)
  set C := convexHull ℝ (range (point : Point m k → Space (m + k))) with hC
  have base : ∀ y : Space m, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (Fin.append y 0 : Space (m + k)) ∈ C := by
    intro y hy
    refine cube_hull (S := {y | (Fin.append y 0 : Space (m + k)) ∈ C}) ?_ ?_ hy
    · intro a ha b hb s t sn tn st
      have := (convex_convexHull ℝ _) ha hb sn tn st
      change (Fin.append (s • a + t • b) 0 : Space (m + k)) ∈ C
      convert this using 1
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · intro w
      exact subset_convexHull ℝ _ ⟨.inl w, rfl⟩
  let w : Option (Fin k) → ℝ := fun j => j.elim (1 - τ) z
  let q : Option (Fin k) → Space (m + k) := fun j =>
    j.elim (Fin.append (fun i => (1 - τ)⁻¹ * p i) 0) fun j => point (.inr j)
  have sum : ∑ j, w j • q j = Fin.append p z := by
    rw [Fintype.sum_option]
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [w, q, Option.elim, point, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Fin.append_left, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rcases τ1.eq_or_lt with e | e
      · have := hi i
        rw [← e] at this ⊢
        rw [zero_mul]; exact (lo i).antisymm this
      · rw [mul_inv_cancel_left₀ e.ne']
    · simp only [w, q, Option.elim, point, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Fin.append_right, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb.symm, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one]
  rw [← sum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => ?_) ?_ fun j _ => ?_
  · rcases j with _ | j
    · exact τ1
    · exact zp j
  · rw [Fintype.sum_option]; change 1 - τ + τ = 1; ring
  · rcases j with _ | j
    · refine base _ fun i => ?_
      rcases τ1.eq_or_lt with e | e
      · rw [← e, inv_zero, zero_mul]; norm_num
      · exact ⟨mul_nonneg (inv_pos.2 e).le (lo i), by rw [inv_mul_le_one₀ e]; exact hi i⟩
    · exact subset_convexHull ℝ _ ⟨.inr j, rfl⟩

theorem full (z : Space (m + k)) (t : ℝ)
    (h : ∀ x ∈ range (point : Point m k → _), z ⬝ᵥ x = t) : z = 0 := by
  rw [split z] at h ⊢
  set p := fun i => z (Fin.castAdd k i)
  set q := fun j => z (Fin.natAdd m j)
  have t0 : t = 0 := by
    have := h _ ⟨.inl fun _ => false, rfl⟩
    simp only [point, dot_append, dotProduct_zero, digit] at this
    simp [dotProduct] at this; exact this.symm
  have hp : p = 0 := by
    funext i
    have := h (Fin.append (Pi.single i 1) 0) ⟨_, words.symm⟩
    rw [dot_append, dotProduct_single, dotProduct_zero] at this
    simpa [t0] using this
  have hq : q = 0 := by
    funext j
    have := h _ ⟨.inr j, rfl⟩
    simp only [point, dot_append, dotProduct_zero, dotProduct_single] at this
    simpa [t0] using this
  rw [hp, hq, append_zero]

theorem frame (hm : 1 ≤ m) :
    Frame (range (point : Point m k → _)) (normal : Side m k → _) bound where
  finite := finite_range _
  nonempty := ⟨_, .inl fun _ => false, rfl⟩
  binary := by
    rintro _ ⟨w | j, rfl⟩ i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [point] using digit_or (w i)
      · simp [point]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [point]
      · by_cases h : i = j
        · subst h; simp [point]
        · simp [point, h]
  hull := hull hm
  levels := by
    rintro (⟨i, b⟩ | j) _ ⟨w | l, rfl⟩
    · cases b <;> rcases digit_or (w i) with e | e <;>
        simp [normal, point, bound, dot_append, digit] at e ⊢
    · cases b <;> simp [normal, point, bound, dot_append, digit]
    · simp [normal, point, bound, dot_append]
    · by_cases h : j = l
      · subst h; simp [normal, point, bound, dot_append]
      · simp [normal, point, bound, dot_append, h]
  ne := by
    rintro (⟨i, b⟩ | j) e
    · cases b
      · have := congrFun e (Fin.castAdd k i); simp [normal] at this
      · have := congrFun e (Fin.castAdd k i); simp [normal] at this
    · have := congrFun e (Fin.natAdd m j); simp [normal] at this
  full := full
  rigid := by
    intro j z t h
    rw [split z] at h ⊢
    set p := fun i => z (Fin.castAdd k i)
    set q := fun j => z (Fin.natAdd m j)
    rcases j with ⟨i, b⟩ | j
    · cases b
      · have t0 : t = 0 := by
          have := h _ ⟨.inl fun _ => false, rfl⟩ (by
            simp [normal, point, bound, dot_append, digit])
          simp only [point, dot_append, dotProduct_zero, digit] at this
          simp [dotProduct] at this; exact this.symm
        have hp : ∀ l, l ≠ i → p l = 0 := by
          intro l ne
          have := h (Fin.append (Pi.single l 1) 0) ⟨_, words.symm⟩ (by
            simp [normal, bound, dot_append, digit, ne.symm])
          rw [dot_append, dotProduct_single, dotProduct_zero] at this
          simpa [t0] using this
        have hq : q = 0 := by
          funext j
          have := h _ ⟨.inr j, rfl⟩ (by simp [normal, point, bound, dot_append, digit])
          simp only [point, dot_append, dotProduct_zero, dotProduct_single] at this
          simpa [t0] using this
        refine ⟨-p i, ?_, by simp [t0, bound, digit]⟩
        rw [normal, append_smul, hq, smul_zero]
        congr 1; funext l
        by_cases e : l = i
        · subst e; simp
        · simp [hp l e, e]
      · have one : p i = t := by
          have := h (Fin.append (Pi.single i 1) 0) ⟨_, words.symm⟩ (by
            simp [normal, bound, dot_append, digit])
          rw [dot_append, dotProduct_single, dotProduct_zero] at this
          simpa using this
        have hp : ∀ l, l ≠ i → p l = 0 := by
          intro l ne
          have := h (point (.inl fun n => decide (n = i ∨ n = l))) ⟨_, rfl⟩ (by
            simp [normal, point, bound, dot_append, digit])
          rw [point, dot_append, dotProduct_zero, add_zero] at this
          have s : p ⬝ᵥ (fun n => digit (decide (n = i ∨ n = l))) = p i + p l := by
            rw [show (fun n => digit (decide (n = i ∨ n = l))) =
              (Pi.single i 1 + Pi.single l 1 : Fin m → ℝ) by
                funext n
                by_cases a : n = i
                · subst a; simp [digit, ne.symm]
                · by_cases b : n = l
                  · subst b; simp [digit, a]
                  · simp [digit, a, b]]
            simp [dotProduct_add]
          rw [s, one] at this; linarith
        have hq : q = t • 1 := by
          funext j
          have := h _ ⟨.inr j, rfl⟩ (by simp [normal, point, bound, dot_append, digit])
          simp only [point, dot_append, dotProduct_zero, dotProduct_single] at this
          simpa using this
        refine ⟨t, ?_, by simp [bound, digit]⟩
        rw [normal, append_smul, hq]
        congr 1; funext l
        by_cases e : l = i
        · subst e; simp [one]
        · simp [hp l e, e]
    · have t0 : t = 0 := by
        have := h _ ⟨.inl fun _ => false, rfl⟩ (by
          simp [normal, point, bound, dot_append])
        simp only [point, dot_append, dotProduct_zero, digit] at this
        simp [dotProduct] at this; exact this.symm
      have hp : p = 0 := by
        funext i
        have := h (Fin.append (Pi.single i 1) 0) ⟨_, words.symm⟩ (by
          simp [normal, bound, dot_append])
        rw [dot_append, dotProduct_single, dotProduct_zero] at this
        simpa [t0] using this
      have hq : ∀ l, l ≠ j → q l = 0 := by
        intro l ne
        have := h _ ⟨.inr l, rfl⟩ (by simp [normal, point, bound, dot_append, ne.symm])
        simp only [point, dot_append, dotProduct_zero, dotProduct_single] at this
        simpa [t0] using this
      refine ⟨-q j, ?_, by simp [t0, bound]⟩
      rw [normal, append_smul, hp, smul_zero]
      congr 1; funext l
      by_cases e : l = j
      · subst e; simp
      · simp [hq l e, e]

/-- Two inequalities are never parallel, once there is an apex. -/
theorem apart (hk : 1 ≤ k) (i j : Side m k) (r : ℝ) (e : normal j = r • normal i) : i = j := by
  have on : ∀ {n : ℕ} (i j : Fin n) (x y : ℝ), x ≠ 0 →
      (Pi.single j x : Fin n → ℝ) = r • Pi.single i y → i = j := by
    intro n i j x y ne e
    by_contra h
    have := congrFun e j
    rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h), smul_zero] at this
    exact ne this
  rcases i with ⟨i, b⟩ | i <;> rcases j with ⟨j, b'⟩ | j
  · cases b <;> cases b' <;> simp only [normal, append_smul] at e <;>
      obtain ⟨a, c⟩ := append_inj e
    · rw [on i j _ _ (by norm_num) a]
    · have := congrFun c ⟨0, hk⟩
      simp at this
    · have z : r = 0 := by simpa using (congrFun c ⟨0, hk⟩).symm
      have := congrFun a j
      simp [z] at this
    · rw [on i j _ _ (by norm_num) a]
  · have a : (0 : Fin m → ℝ) = r • Pi.single i (if b then 1 else -1) := by
      cases b <;> simp only [normal, append_smul] at e <;> simpa using (append_inj e).1
    have z : r = 0 := by
      have := congrFun a i
      cases b <;> simp at this <;> linarith
    have := congrFun e (Fin.natAdd m j)
    simp [normal, z] at this
  · have a : (Pi.single j (if b' then 1 else -1) : Fin m → ℝ) = r • 0 := by
      cases b' <;> simp only [normal, append_smul] at e <;> simpa using (append_inj e).1
    have := congrFun a j
    cases b' <;> simp at this
  · simp only [normal, append_smul] at e
    rw [on i j _ _ (by norm_num) (append_inj e).2]

theorem hull_eq : convexHull ℝ (range (point : Point m k → _)) = pyramid (d := m + k) m := by
  unfold pyramid
  congr 1; ext x; constructor
  · rintro ⟨w | j, rfl⟩
    · refine Or.inl ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨i, rfl⟩ : ∃ l, i = Fin.castAdd k l := ⟨⟨i.val, hi⟩, rfl⟩
        simpa [point] using digit_or (w i)
      · obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd m j := ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
        simp [point]
    · refine Or.inr ⟨Fin.natAdd m j, by simp, ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [point, Pi.single_apply, Fin.ext_iff]; omega
      · simp [point, Pi.single_apply, Fin.ext_iff]
  · rintro (⟨h, h'⟩ | ⟨i, hi, rfl⟩)
    · choose w hw using fun i : Fin m => digit_surj (h (Fin.castAdd k i) i.isLt)
      refine ⟨.inl w, ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [point, hw]
      · simp [point, h' (Fin.natAdd m i) (by simp)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd m j := ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
      refine ⟨.inr j, ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [point, Pi.single_apply, Fin.ext_iff]; omega
      · simp [point, Pi.single_apply, Fin.ext_iff]

theorem counts (hm : 1 ≤ m) (hk : 1 ≤ k) : TwoLevel (pyramid (d := m + k) m) ∧
    (vertices (pyramid (d := m + k) m)).ncard = 2 ^ m + k ∧
    (directions (pyramid (d := m + k) m)).ncard = 2 * m + k ∧
    (facets (pyramid (d := m + k) m)).ncard = 2 * m + k := by
  have F := frame (k := k) hm
  have c : Fintype.card (Side m k) = 2 * m + k := by simp [mul_comm]
  rw [← hull_eq]
  refine ⟨F.twoLevel, ?_, ?_, ?_⟩
  · rw [F.vertices_eq, ← image_univ, point_injective.injOn.ncard_image, ncard_univ,
      Nat.card_eq_fintype_card]
    simp
  · rw [F.directions_card id Function.surjective_id
      (fun i j e => ⟨1, one_ne_zero, by rw [one_smul, show i = j from e]⟩) (apart hk), c]
  · rw [F.facets_card fun i j r e _ => apart hk i j r e, c]

end Pyramid

end SignProjection.Polytope
