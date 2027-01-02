module

public import Review.BinaryProductProof.GrowRows

@[expose] public section

/-! # The forms of one representative and their column lists -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-! ## Supports -/

theorem bits6 : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ i < 6,
    (Nat.add (cond b0 0 1) (Nat.add (cond b1 0 2) (Nat.add (cond b2 0 4) (Nat.add (cond b3 0 8)
      (Nat.add (cond b4 0 16) (cond b5 0 32)))))).testBit i = !([b0, b1, b2, b3, b4, b5].getD i false) ∧
    Nat.add (cond b0 0 1) (Nat.add (cond b1 0 2) (Nat.add (cond b2 0 4) (Nat.add (cond b3 0 8)
      (Nat.add (cond b4 0 16) (cond b5 0 32))))) < 64 := by decide +kernel

theorem support_bit (f : Form) (i : Fin 6) : (support f).testBit i.val = true ↔ vec 384 f i ≠ 0 := by
  have h := (bits6 (Nat.beq f.a0 384) (Nat.beq f.a1 384) (Nat.beq f.a2 384) (Nat.beq f.a3 384) (Nat.beq f.a4 384)
    (Nat.beq (Nat.add (Nat.mul 2 f.c) (Nat.add f.a0 (Nat.add f.a1 (Nat.add f.a2 (Nat.add f.a3 f.a4))))) 4224) i.val i.isLt).1
  have five : ∀ a : ℕ, (!Nat.beq a 384) = true ↔ (((384 : ℕ) : ℝ) - a)/2 ≠ 0 := fun a => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, not_iff_not]
    constructor
    · intro e; rw [e]; norm_num
    · intro e; exact_mod_cast (show (a : ℝ) = (384 : ℕ) by push_cast at e ⊢; linarith)
  change (support f).testBit i.val = _ at h
  rw [h]
  fin_cases i
  · exact five _
  · exact five _
  · exact five _
  · exact five _
  · exact five _
  · change (!Nat.beq (2 * f.c + (f.a0 + (f.a1 + (f.a2 + (f.a3 + f.a4))))) 4224) = true ↔ (f.c : ℝ) - 3*(384 : ℕ) -
      ((((384 : ℕ) : ℝ) - f.a0)/2 + (((384 : ℕ) : ℝ) - f.a1)/2 + (((384 : ℕ) : ℝ) - f.a2)/2 + (((384 : ℕ) : ℝ) - f.a3)/2 +
        (((384 : ℕ) : ℝ) - f.a4)/2) ≠ 0
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, not_iff_not]
    constructor
    · intro e
      have : (2 * f.c + (f.a0 + (f.a1 + (f.a2 + (f.a3 + f.a4)))) : ℝ) = 4224 := by exact_mod_cast e
      push_cast; linarith
    · intro e
      push_cast at e
      have : (2 * f.c + (f.a0 + (f.a1 + (f.a2 + (f.a3 + f.a4)))) : ℝ) = 4224 := by linarith
      exact_mod_cast this

theorem support_lt (f : Form) : support f < 64 :=
  (bits6 (Nat.beq f.a0 384) (Nat.beq f.a1 384) (Nat.beq f.a2 384) (Nat.beq f.a3 384) (Nat.beq f.a4 384)
    (Nat.beq (Nat.add (Nat.mul 2 f.c) (Nat.add f.a0 (Nat.add f.a1 (Nat.add f.a2 (Nat.add f.a3 f.a4))))) 4224) 0 (by norm_num)).2

theorem single_iff : ∀ u < 64, single u = true ↔ ∃ i : Fin 6, ∀ j : Fin 6, u.testBit j.val = true ↔ j = i := by
  decide +kernel

theorem supports_eq (F : List Form) : supports F = (F.map support).filter fun u => !single u := by
  induction F with
  | nil => rfl
  | cons f l ih =>
    have e : supports (f::l) = cond (single (support f)) (supports l) (support f :: supports l) := rfl
    rw [e, ih, List.map_cons, List.filter_cons]
    cases single (support f) <;> simp

/-! ## The normal forms -/

/-- The orientation with a positive first coefficient. -/
def oriented' (h : ℕ) (B : List (ℕ × ℕ)) (y : ℕ) : Space 6 := if Normal (form h B y) then form h B y else -form h B y

theorem oriented_or (h : ℕ) (B : List (ℕ × ℕ)) (y : ℕ) : oriented' h B y = form h B y ∨ oriented' h B y = -form h B y := by
  unfold oriented'; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace Sound

variable {r : Rep} {b k : Fin 6 → ℕ} (S : Sound r b k)
include S

omit S in
theorem whole_eq (h : r.extras = []) : r.whole = r.mask := by rw [Rep.whole, h]; rfl

theorem form_ne {y : ℕ} : form r.size r.basis y ≠ 0 := fun h => by
  have := form_dot S.dual S.pos y 0
  rw [h, zero_dotProduct] at this
  have s := sign_sign y 0
  rw [← this] at s
  rcases s with s | s <;> norm_num at s

/-- The sign patterns are the projective tests. -/
theorem tests_eq (h : r.extras = []) : tests (pts r.mask) =
    ((chosen (patterns r.size r.basis r.others) 32).toFinset.image (oriented' r.size r.basis) : Finset (Space 6)) := by
  ext f
  have good := S.good_iff (f := f)
  rw [whole_eq h] at good
  change Normal f ∧ Good f (pts r.mask) ↔ _
  rw [good, mem_coe, mem_image]
  constructor
  · rintro ⟨n, y, hy, e⟩
    refine ⟨y, List.mem_toFinset.mpr hy, ?_⟩
    unfold oriented'
    rcases e with rfl | rfl
    · rw [ite_eq_left n]
    · rw [ite_eq_right fun n' => n'.not_neg n]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, y, List.mem_toFinset.mp hy, oriented_or _ _ _⟩
    unfold oriented'
    split_ifs with n
    · exact n
    · exact (normal_or S.form_ne).resolve_left n

theorem oriented_inj {y w : ℕ} (hy : y < 32) (hw : w < 32) (e : oriented' r.size r.basis y = oriented' r.size r.basis w) :
    y = w := by
  refine form_inj S.dual S.pos hy hw ?_
  rcases oriented_or r.size r.basis y with a | a <;> rcases oriented_or r.size r.basis w with c | c <;> rw [a, c] at e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inr (by rw [← e, neg_neg])
  · exact Or.inl (neg_injective e)

theorem support_oriented (y : ℕ) (i : Fin 6) :
    (support (comb y r.basis)).testBit i.val = true ↔ oriented' r.size r.basis y i ≠ 0 := by
  have h' : (1/(r.size : ℝ)) ≠ 0 := by have := S.pos; positivity
  rw [support_bit]
  have e : form r.size r.basis y i = (1/(r.size : ℝ)) * vec 384 (comb y r.basis) i := rfl
  rcases oriented_or r.size r.basis y with a | a <;> rw [a]
  · rw [e, mul_ne_zero_iff]; exact ⟨fun h => ⟨h', h⟩, fun h => h.2⟩
  · rw [Pi.neg_apply, neg_ne_zero, e, mul_ne_zero_iff]; exact ⟨fun h => ⟨h', h⟩, fun h => h.2⟩

/-- A form with one nonzero coefficient is an axis. -/
theorem axis_iff (h : r.extras = []) {f : Space 6} (hf : f ∈ tests (pts r.mask)) :
    (∃ i, ∀ j, f j ≠ 0 ↔ j = i) ↔ ∃ i, f = Pi.single i 1 := by
  constructor
  · rintro ⟨i, hi⟩
    have fe : f = Pi.single i (f i) := by
      funext j
      by_cases e : j = i
      · subst e; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]; by_contra n; exact e ((hi j).mp n)
    have pos : 0 < f i := by
      obtain ⟨⟨j, hj, -⟩, -⟩ := hf
      rwa [(hi j).mp hj.ne'] at hj
    have mem : pt (b 0) ∈ pts r.mask := (pt_mem (S.dual.below 0)).mpr (whole_eq h ▸ S.dual.mem 0)
    have s := hf.2 _ mem
    rw [fe, single_dotProduct] at s
    have t := (mem_half.mp (pt_half (b 0))).1 i
    refine ⟨i, ?_⟩
    rw [fe]
    congr 1
    rcases t with t | t <;> rw [t] at s <;> rcases s with s | s <;> linarith
  · rintro ⟨i, rfl⟩
    refine ⟨i, fun j => ?_⟩
    by_cases e : j = i
    · subst e; simp
    · simp [e]

def lift' (K : Finset ℕ) : Finset (Fin 6) := univ.filter fun i => i.val ∈ K

omit S in
theorem mem_lift {K : Finset ℕ} {i : Fin 6} : i ∈ lift' K ↔ i.val ∈ K := by simp [lift']

/-- The number of other forms on a set of axes. -/
theorem count (h : r.extras = []) (K : Finset ℕ) :
    e (tests (pts r.mask)) (lift' K) = (above (supports r.forms) 0 K).length := by
  set ys := chosen (patterns r.size r.basis r.others) 32
  have nd : ys.Nodup := List.nodup_range.filter _
  let p : ℕ → Bool := fun y => !single (support (comb y r.basis)) && decide (Upper 0 K (support (comb y r.basis)))
  have right : (above (supports r.forms) 0 K).length = #(ys.toFinset.filter fun y => p y = true) := by
    rw [above, supports_eq, forms_eq, List.filter_filter, List.map_map, List.filter_map, List.length_map,
      List.filter_reverse, List.length_reverse, ← List.toFinset_filter, List.toFinset_card_of_nodup (nd.filter _)]
    congr 1
    refine List.filter_congr fun y _ => ?_
    exact Bool.and_comm _ _
  have left : {f | f ∈ tests (pts r.mask) ∧ (∀ i ∉ lift' K, f i = 0) ∧ f ∉ axesOf (lift' K)} =
      ((ys.toFinset.filter fun y => p y = true).image (oriented' r.size r.basis) : Finset (Space 6)) := by
    ext f
    rw [mem_coe, mem_image]
    have mem : f ∈ tests (pts r.mask) ↔ ∃ y ∈ ys.toFinset, oriented' r.size r.basis y = f := by
      rw [S.tests_eq h, mem_coe, mem_image]
    have key : ∀ y ∈ ys.toFinset, oriented' r.size r.basis y = f →
        (p y = true ↔ (∀ i ∉ lift' K, f i = 0) ∧ f ∉ axesOf (lift' K)) := by
      intro y hy e
      have hf := mem.mpr ⟨y, hy, e⟩
      have bit : ∀ i : Fin 6, (support (comb y r.basis)).testBit i.val = true ↔ f i ≠ 0 := fun i => e ▸ S.support_oriented y i
      have up : Upper 0 K (support (comb y r.basis)) ↔ ∀ i ∉ lift' K, f i = 0 := by
        constructor
        · intro u i hi
          by_contra n
          exact hi (mem_lift.mpr (u i.val i.isLt (Nat.zero_le _) ((bit i).mpr n)))
        · intro u i hi _ ht
          by_contra n
          exact (bit ⟨i, hi⟩).mp ht (u ⟨i, hi⟩ fun m => n (mem_lift.mp m))
      have one : single (support (comb y r.basis)) = true ↔ ∃ i, f = Pi.single i 1 := by
        rw [single_iff _ (support_lt _), ← S.axis_iff h hf]
        simp only [bit]
      change (!single (support (comb y r.basis)) && decide (Upper 0 K (support (comb y r.basis)))) = true ↔ _
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, one, up, and_comm]
      refine and_congr_right fun u => not_congr ?_
      constructor
      · rintro ⟨i, rfl⟩
        refine mem_image.mpr ⟨i, ?_, rfl⟩
        by_contra n
        have := u i n
        rw [Pi.single_eq_same] at this
        exact one_ne_zero this
      · intro hf
        obtain ⟨i, -, e⟩ := mem_image.mp hf
        exact ⟨i, e.symm⟩
    constructor
    · rintro ⟨hf, h'⟩
      obtain ⟨y, hy, e⟩ := mem.mp hf
      exact ⟨y, mem_filter.mpr ⟨hy, (key y hy e).mpr h'⟩, e⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨h1, h2⟩ := mem_filter.mp hy
      exact ⟨mem.mpr ⟨y, h1, e⟩, (key y h1 e).mp h2⟩
  rw [e, left, Set.ncard_coe_finset, right, card_image_of_injOn]
  intro y hy w hw e
  have lt : ∀ {y}, y ∈ (ys.toFinset.filter fun y => p y = true : Set ℕ) → y < 32 := fun hy =>
    (mem_chosen.mp (List.mem_toFinset.mp (mem_filter.mp (mem_coe.mp hy)).1)).1
  exact S.oriented_inj (lt hy) (lt hw) e

omit S in
theorem lift_erase (K : Finset ℕ) (j : Fin 6) : lift' (K.erase j.val) = (lift' K).erase j := by
  ext i
  rw [mem_lift, mem_erase, mem_erase, mem_lift, Fin.ne_iff_vne]

omit S in
theorem lift_sum {M : Type*} [AddCommMonoid M] {K : Finset ℕ} (hK : K ⊆ range 6) (F : Finset (Fin 6) → M) :
    ∑ j ∈ K, F (lift' (K.erase j)) = ∑ j ∈ lift' K, F ((lift' K).erase j) := by
  symm
  refine sum_bij (fun j _ => j.val) (fun j hj => mem_lift.mp hj) (fun i _ j _ e => Fin.ext e) (fun j hj => ?_)
    fun j _ => by rw [lift_erase]
  exact ⟨⟨j, mem_range.mp (hK hj)⟩, mem_lift.mpr hj, rfl⟩

omit S in
theorem lift_empty {K : Finset ℕ} (hK : K ⊆ range 6) : lift' K = ∅ ↔ K = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun j hj => ?_
    have := mem_lift.mpr (show (⟨j, mem_range.mp (hK hj)⟩ : Fin 6).val ∈ K from hj)
    rw [h] at this
    exact absurd this (notMem_empty _)
  · rintro rfl
    exact eq_empty_of_forall_notMem fun j hj => absurd (mem_lift.mp hj) (notMem_empty _)

theorem recurrence (h : r.extras = []) :
    Recurrence (fun K t => A (tests (pts r.mask)) (lift' K) t) fun K => (above (supports r.forms) 0 K).length := by
  obtain ⟨h1, h2, h3, h4⟩ := ordering (pts_half r.mask) (S.spans_iff.mpr h)
  refine ⟨fun K hK => ?_, fun K hK t ht => ?_, fun K _ t ht => h2 _ t (by rw [S.count h]; exact ht)⟩
  · by_cases c : K = ∅
    · subst c
      have : lift' ∅ = ∅ := (lift_empty (empty_subset _)).mpr rfl
      rw [ite_eq_left rfl, sum_empty, this, h1, add_zero]
    · rw [ite_eq_right c, zero_add, lift_sum hK fun K => A (tests (pts r.mask)) K 0]
      exact h3 _ (nonempty_of_ne_empty fun e => c ((lift_empty hK).mp e))
  · have := h4 (lift' K) (t+1) (by omega)
    rw [S.count h, Nat.add_sub_cancel, ← lift_sum hK fun K => (A (tests (pts r.mask)) K (t+1) : ℤ)] at this
    have e : (((above (supports r.forms) 0 K).length : ℤ) - (t+1 : ℕ) + 1) =
        (((above (supports r.forms) 0 K).length - t : ℕ) : ℤ) := by
      rw [Nat.cast_sub ht.le]; push_cast; ring
    rw [e] at this
    exact_mod_cast this

/-- The recorded row for the forms of a spanning set. -/
theorem col_eq (h : r.extras = []) : (tests (pts r.mask)).ncard = r.col.length + 5 ∧
    ∀ t, A (tests (pts r.mask)) univ t = r.col.getD t 0 := by
  have row := columnRow_get (S.recurrence h)
  have col := same_eq (S.col.1 h)
  have top : lift' (range 6) = univ := by
    ext i; rw [mem_lift]; exact iff_of_true (mem_range.mpr i.isLt) (mem_univ i)
  refine ⟨?_, fun t => ?_⟩
  · have sp := S.spans_iff.mpr h
    have fin := tests_finite sp
    have e1 := e_eq (T := fin.toFinset) (fun j => fin.mem_toFinset.mpr
      (axes_tests (pts_half r.mask) (mem_coe.mpr (mem_axes.mpr ⟨j, rfl⟩)))) univ
    rw [fin.coe_toFinset, card_univ, Fintype.card_fin] at e1
    have w : within fin.toFinset univ = fin.toFinset := filter_true_of_mem fun f _ i hi => (hi (mem_univ i)).elim
    rw [w, ← Set.ncard_eq_toFinset_card _ fin] at e1
    have c := S.count h (range 6)
    rw [top] at c
    have all : above (supports r.forms) 0 (range 6) = supports r.forms := by
      rw [above, List.filter_eq_self]
      exact fun u _ => decide_eq_true fun i hi _ _ => mem_range.mpr hi
    rw [all] at c
    have len := (row 0).2
    rw [col] at len
    omega
  · have := (row t).1
    rw [col, top] at this
    exact this.symm

/-- The weight of one representative. -/
theorem weight_eq (q t : ℕ) : columnWeight q t (pts r.mask) = if r.col.length + 5 = q then (r.col.getD t 0 : ℚ) else 0 := by
  rw [columnWeight]
  by_cases h : r.extras = []
  · obtain ⟨h1, h2⟩ := S.col_eq h
    rw [h1, h2]
    simp only [S.spans_iff.mpr h, true_and]
  · have := same_eq (S.col.2 h)
    rw [ite_eq_right fun c => h (S.spans_iff.mp c.1), ← this]
    simp

end Sound

end SignProjection.Grow.Six
