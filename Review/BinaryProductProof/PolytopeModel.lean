module

public import Review.BinaryProductProof.PolytopeCount
public import Review.BinaryProductProof.Model

@[expose] public section

/-! # The cross-polytope times a cube, and its polar

`point` and `test` are the vectors behind the canonical signed table. Their hulls
are polar to each other. General facts about finite symmetric spanning sets with
pairings `±1` then give the vertices, facets and the two-level property. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

/-- The first `s` coordinates have absolute sum at most one, the others absolute value
at most one. -/
def prism {d : ℕ} (s : ℕ) : Set (Space d) :=
  {x | ∑ i with i.val < s, |x i| ≤ 1 ∧ ∀ i, s ≤ i.val → |x i| ≤ 1}

def polar {d : ℕ} (P : Set (Space d)) : Set (Space d) := {y | ∀ x ∈ P, y ⬝ᵥ x ≤ 1}

/-! ## Finite symmetric sets with pairings `±1` -/

structure Pairing {d : ℕ} (X N : Set (Space d)) : Prop where
  finite : X.Finite
  finite' : N.Finite
  neg : ∀ x ∈ X, -x ∈ X
  neg' : ∀ y ∈ N, -y ∈ N
  span : Submodule.span ℝ X = ⊤
  span' : Submodule.span ℝ N = ⊤
  sign : ∀ x ∈ X, ∀ y ∈ N, IsSign (y ⬝ᵥ x)

namespace Pairing
variable {d : ℕ} {X N : Set (Space d)}

theorem symm (p : Pairing X N) : Pairing N X :=
  ⟨p.finite', p.finite, p.neg', p.neg, p.span', p.span, fun y hy x hx => by
    rw [dotProduct_comm]; exact p.sign x hx y hy⟩

theorem nonempty (p : Pairing X N) (dp : 1 ≤ d) : X.Nonempty := by
  by_contra no
  have := p.span
  rw [not_nonempty_iff_eq_empty.1 no, Submodule.span_empty] at this
  have := congrArg (fun U : Submodule ℝ (Space d) => finrank ℝ U) this
  simp only [finrank_bot, finrank_top, finrank_fin_fun] at this
  omega

theorem le_one (p : Pairing X N) {x y : Space d} (hx : x ∈ convexHull ℝ X) (hy : y ∈ N) :
    y ⬝ᵥ x ≤ 1 := by
  have cv : Convex ℝ {x : Space d | y ⬝ᵥ x ≤ 1} :=
    convex_halfSpace_le ⟨fun a b => dotProduct_add y a b, fun c a => dotProduct_smul c y a⟩ 1
  refine convexHull_min (fun x hx => ?_) cv hx
  rcases p.sign x hx y hy with e | e
  · exact e.le
  · change y ⬝ᵥ x ≤ 1; rw [e]; norm_num

theorem zero_mem (p : Pairing X N) (dp : 1 ≤ d) : (0 : Space d) ∈ convexHull ℝ X := by
  obtain ⟨x, hx⟩ := p.nonempty dp
  have := (convex_convexHull ℝ X) (subset_convexHull ℝ X hx) (subset_convexHull ℝ X (p.neg x hx))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using this

/-- No point of `X` is an average of two others in the hull. -/
theorem extreme (p : Pairing X N) : (convexHull ℝ X).extremePoints ℝ = X := by
  refine extremePoints_convexHull_subset.antisymm fun x hx => ?_
  refine ⟨subset_convexHull ℝ X hx, fun a ha b hb seg => ?_⟩
  obtain ⟨s, t, sp, tp, st, e⟩ := seg
  refine sub_eq_zero.1 (zero_of_span p.span' fun y hy => ?_)
  have a1 := p.le_one ha hy
  have b1 := p.le_one hb hy
  have a2 := p.le_one ha (p.neg' y hy)
  have b2 := p.le_one hb (p.neg' y hy)
  rw [neg_dotProduct] at a2 b2
  have v : s * (y ⬝ᵥ a) + t * (y ⬝ᵥ b) = y ⬝ᵥ x := by
    rw [← e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [dotProduct_sub, sub_eq_zero]
  rcases p.sign x hx y hy with one | one <;> rw [one] at v ⊢ <;> nlinarith

/-- One description by inequalities implies the polar one. -/
theorem bipolar (p : Pairing X N) (dp : 1 ≤ d)
    (rep : convexHull ℝ X = {x | ∀ y ∈ N, y ⬝ᵥ x ≤ 1}) :
    convexHull ℝ N = {y | ∀ x ∈ X, x ⬝ᵥ y ≤ 1} := by
  refine Subset.antisymm (fun y hy x hx => p.symm.le_one hy hx) fun z hz => ?_
  by_contra no
  obtain ⟨f, u, lo, hi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ N)
    (p.finite'.isClosed_convexHull ℝ) no
  have up : 0 < u := by simpa using lo 0 (p.symm.zero_mem dp)
  obtain ⟨a, eval⟩ := functional f.toLinearMap
  have eval : ∀ x, a ⬝ᵥ x = f x := eval
  have mem : u⁻¹ • a ∈ convexHull ℝ X := by
    rw [rep]; intro y hy
    rw [dotProduct_smul, dotProduct_comm, eval, smul_eq_mul, inv_mul_le_one₀ up]
    exact (lo y (subset_convexHull ℝ N hy)).le
  have cv : Convex ℝ {x : Space d | x ⬝ᵥ z ≤ 1} :=
    convex_halfSpace_le ⟨fun a b => add_dotProduct a b z, fun c a => smul_dotProduct c a z⟩ 1
  have := convexHull_min (fun x hx => hz x hx) cv mem
  change (u⁻¹ • a) ⬝ᵥ z ≤ 1 at this
  rw [smul_dotProduct, eval, smul_eq_mul, inv_mul_le_one₀ up] at this
  linarith

theorem twoLevel (p : Pairing X N) (dp : 1 ≤ d)
    (rep : convexHull ℝ X = {x | ∀ y ∈ N, y ⬝ᵥ x ≤ 1}) :
    TwoLevel (convexHull ℝ X) ∧ (vertices (convexHull ℝ X)).ncard = X.ncard ∧
      (facets (convexHull ℝ X)).ncard = N.ncard := by
  have inner : (0 : Space d) ∈ interior (convexHull ℝ X) := by
    rw [rep, mem_interior]
    refine ⟨⋂ y ∈ N, {x | y ⬝ᵥ x < 1}, ?_, p.finite'.isOpen_biInter fun y _ => ?_, ?_⟩
    · intro x hx y hy
      exact (mem_iInter₂.1 hx y hy).le
    · exact isOpen_lt (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply i)) continuous_const
    · exact mem_iInter₂.2 fun y _ => by change y ⬝ᵥ (0 : Space d) < 1; simp
  have body : Body (convexHull ℝ X) := by
    refine ⟨⟨p.finite.toFinset, by rw [Finite.coe_toFinset]⟩, ?_⟩
    exact (convex_convexHull ℝ X).interior_nonempty_iff_affineSpan_eq_top.1 ⟨0, inner⟩
  have verts : vertices (convexHull ℝ X) = X := p.extreme
  have norms : normals (convexHull ℝ X) 0 = N := by
    have : dual (convexHull ℝ X) 0 = convexHull ℝ N := by
      rw [p.bipolar dp rep]
      ext y
      rw [body.mem_dual, verts]
      simp only [sub_zero, mem_ofPred_eq, dotProduct_comm y]
    rw [normals, this, p.symm.extreme]
  refine ⟨⟨body, fun a b le hF => ?_⟩, by rw [verts], by rw [body.facets_card dp inner, norms]⟩
  obtain ⟨pos, mem, -⟩ := body.support inner le hF
  rw [dotProduct_zero, sub_zero] at pos mem
  rw [norms] at mem
  refine ⟨-b, fun x hx => ?_⟩
  rw [verts] at hx
  rcases p.sign x hx _ mem with e | e <;>
    rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ pos.ne'] at e
  · left; linarith
  · right; linarith

end Pairing

/-! ## The model vectors -/

open Model (Point Test bit entry)

variable {s k : ℕ}

def point : Point s k → Space (s + k)
  | .inl v => Fin.append (fun i => bit (v i)) 0
  | .inr e => Fin.append 0 (Pi.single e.1 (bit e.2))

def test (j : Test s k) : Space (s + k) :=
  Fin.append (Pi.single j.1.1 (bit j.1.2)) (fun i => bit (j.2 i))

theorem dot_append (a a' : Fin s → ℝ) (b b' : Fin k → ℝ) :
    (Fin.append a b : Space (s + k)) ⬝ᵥ Fin.append a' b' = a ⬝ᵥ a' + b ⬝ᵥ b' := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem split (z : Space (s + k)) :
    z = Fin.append (fun i => z (Fin.castAdd k i)) (fun j => z (Fin.natAdd s j)) :=
  (Fin.append_castAdd_natAdd (f := z)).symm

theorem test_point (i : Point s k) (j : Test s k) : test j ⬝ᵥ point i = entry i j := by
  rcases i with v | e
  · rw [test, point, dot_append, dotProduct_zero, add_zero, single_dotProduct, mul_comm]; rfl
  · rw [test, point, dot_append, dotProduct_zero, zero_add, dotProduct_single, mul_comm]; rfl

/-- The word that turns a sum into the sum of absolute values. -/
def word {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : Bool := decide (z i < 0)

theorem bit_word (x : ℝ) : bit (decide (x < 0)) * x = |x| := by
  by_cases h : x < 0
  · simp [bit, h, abs_of_neg h]
  · simp [bit, h, abs_of_nonneg (not_lt.1 h)]

theorem bit_le (b : Bool) (x : ℝ) : bit b * x ≤ |x| := by
  cases b
  · simpa [bit] using le_abs_self x
  · simpa [bit] using neg_le_abs x

theorem word_dot {n : ℕ} (z : Fin n → ℝ) : (fun i => bit (word z i)) ⬝ᵥ z = ∑ i, |z i| :=
  Finset.sum_congr rfl fun i _ => bit_word (z i)

theorem dot_le {n : ℕ} (v : Fin n → Bool) (z : Fin n → ℝ) :
    (fun i => bit (v i)) ⬝ᵥ z ≤ ∑ i, |z i| :=
  Finset.sum_le_sum fun i _ => bit_le (v i) (z i)

theorem dot_word (v : Fin s → Bool) (z : Space (s + k)) :
    point (.inl v) ⬝ᵥ z = (fun i => bit (v i)) ⬝ᵥ fun i => z (Fin.castAdd k i) := by
  conv_lhs => rw [split z, point, dot_append, zero_dotProduct, add_zero]

theorem dot_unit (e : Fin k × Bool) (z : Space (s + k)) :
    point (.inr e) ⬝ᵥ z = bit e.2 * z (Fin.natAdd s e.1) := by
  conv_lhs => rw [split z, point, dot_append, zero_dotProduct, zero_add, single_dotProduct]

theorem dot_test (j : Test s k) (z : Space (s + k)) :
    test j ⬝ᵥ z = bit j.1.2 * z (Fin.castAdd k j.1.1) +
      (fun i => bit (j.2 i)) ⬝ᵥ fun i => z (Fin.natAdd s i) := by
  conv_lhs => rw [split z, test, dot_append, single_dotProduct]

theorem point_dot (z : Space (s + k)) : (∀ i : Point s k, point i ⬝ᵥ z ≤ 1) ↔
    ∑ i, |z (Fin.castAdd k i)| ≤ 1 ∧ ∀ j, |z (Fin.natAdd s j)| ≤ 1 := by
  constructor
  · intro h
    constructor
    · have := h (.inl (word fun i => z (Fin.castAdd k i)))
      rwa [dot_word, word_dot] at this
    · intro j
      have := h (.inr (j, decide (z (Fin.natAdd s j) < 0)))
      rwa [dot_unit, bit_word] at this
  · rintro ⟨a, b⟩ (v | e)
    · rw [dot_word]; exact (dot_le _ _).trans a
    · rw [dot_unit]; exact (bit_le _ _).trans (b _)

theorem test_dot (z : Space (s + k)) : (∀ j : Test s k, test j ⬝ᵥ z ≤ 1) ↔
    ∀ i, |z (Fin.castAdd k i)| + ∑ j, |z (Fin.natAdd s j)| ≤ 1 := by
  constructor
  · intro h i
    have := h ((i, decide (z (Fin.castAdd k i) < 0)), word fun j => z (Fin.natAdd s j))
    rwa [dot_test, word_dot, bit_word] at this
  · rintro h ⟨⟨i, b⟩, v⟩
    rw [dot_test]
    exact (add_le_add (bit_le _ _) (dot_le _ _)).trans (h i)

theorem prism_iff (z : Space (s + k)) : z ∈ prism (d := s + k) s ↔
    ∀ i : Point s k, point i ⬝ᵥ z ≤ 1 := by
  rw [point_dot]
  have : ∑ i : Fin (s + k) with i.val < s, |z i| = ∑ i, |z (Fin.castAdd k i)| := by
    rw [Finset.sum_filter, Fin.sum_univ_add]
    simp
  change (_ ∧ _) ↔ _
  rw [this]
  refine and_congr_right fun _ => ⟨fun h j => h _ (by simp), fun h i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd s j := ⟨⟨i.val - s, by omega⟩, Fin.ext (by simp; omega)⟩
  exact h j

theorem point_injective (hs : 1 ≤ s) : Function.Injective (point : Point s k → _) := by
  have ne : ∀ b, bit b ≠ 0 := fun b => by cases b <;> norm_num [bit]
  rintro (v | ⟨j, b⟩) (w | ⟨j', b'⟩) e
  · congr 1; funext i
    have := congrFun e (Fin.castAdd k i)
    simp only [point, Fin.append_left] at this
    exact Model.bit_inj this
  · have := congrFun e (Fin.castAdd k ⟨0, hs⟩)
    simp only [point, Fin.append_left, Pi.zero_apply] at this
    exact (ne _ this).elim
  · have := congrFun e (Fin.castAdd k ⟨0, hs⟩)
    simp only [point, Fin.append_left, Pi.zero_apply] at this
    exact (ne _ this.symm).elim
  · have := congrFun e (Fin.natAdd s j)
    simp only [point, Fin.append_right, Pi.single_eq_same] at this
    by_cases h : j = j'
    · subst h
      rw [Pi.single_eq_same] at this
      rw [Model.bit_inj this]
    · rw [Pi.single_eq_of_ne h] at this
      exact (ne _ this).elim

theorem test_injective : Function.Injective (test : Test s k → _) := by
  have ne : ∀ b, bit b ≠ 0 := fun b => by cases b <;> norm_num [bit]
  rintro ⟨⟨i, b⟩, v⟩ ⟨⟨i', b'⟩, v'⟩ e
  have hv : v = v' := by
    funext j
    have := congrFun e (Fin.natAdd s j)
    simp only [test, Fin.append_right] at this
    exact Model.bit_inj this
  have := congrFun e (Fin.castAdd k i)
  simp only [test, Fin.append_left, Pi.single_eq_same] at this
  by_cases h : i = i'
  · subst h
    rw [Pi.single_eq_same] at this
    rw [Model.bit_inj this, hv]
  · rw [Pi.single_eq_of_ne h] at this
    exact (ne _ this).elim

theorem bit_not (b : Bool) : bit (!b) = -bit b := by cases b <;> simp [bit]

theorem neg_append (a : Fin s → ℝ) (b : Fin k → ℝ) :
    -(Fin.append a b : Space (s + k)) = Fin.append (-a) (-b) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem model_pairing (hs : 1 ≤ s) :
    Pairing (range (point : Point s k → _)) (range (test : Test s k → _)) := by
  have p : ∀ z : Space (s + k), (∀ y ∈ range (point : Point s k → _), y ⬝ᵥ z = 0) → z = 0 := by
    intro z hz
    have all : ∀ c : ℝ, (∑ i, |(c • z) (Fin.castAdd k i)| ≤ 1) ∧
        ∀ j, |(c • z) (Fin.natAdd s j)| ≤ 1 := fun c => (point_dot (c • z)).1 fun i => by
      rw [dotProduct_smul, hz _ ⟨i, rfl⟩, smul_zero]; exact zero_le_one
    have small : ∀ x : ℝ, (∀ c : ℝ, |c * x| ≤ 1) → x = 0 := by
      intro x hx; by_contra ne
      have := hx (2 * x⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ ne] at this
      norm_num at this
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine small _ fun c => le_trans ?_ (all c).1
      exact Finset.single_le_sum (f := fun i => |(c • z) (Fin.castAdd k i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    · exact small _ fun c => (all c).2 j
  have t : ∀ z : Space (s + k), (∀ y ∈ range (test : Test s k → _), y ⬝ᵥ z = 0) → z = 0 := by
    intro z hz
    have all : ∀ (c : ℝ) i, |(c • z) (Fin.castAdd k i)| + ∑ j, |(c • z) (Fin.natAdd s j)| ≤ 1 :=
      fun c => (test_dot (c • z)).1 fun i => by
        rw [dotProduct_smul, hz _ ⟨i, rfl⟩, smul_zero]; exact zero_le_one
    have small : ∀ x : ℝ, (∀ c : ℝ, |c * x| ≤ 1) → x = 0 := by
      intro x hx; by_contra ne
      have := hx (2 * x⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ ne] at this
      norm_num at this
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine small _ fun c => le_trans ?_ (all c i)
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · refine small _ fun c => le_trans ?_ (all c ⟨0, hs⟩)
      refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
      exact Finset.single_le_sum (f := fun j => |(c • z) (Fin.natAdd s j)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  refine ⟨finite_range _, finite_range _, ?_, ?_, span_top p, span_top t, ?_⟩
  · rintro _ ⟨v | e, rfl⟩
    · refine ⟨.inl fun i => !v i, ?_⟩
      simp only [point, neg_append, neg_zero, bit_not]; rfl
    · refine ⟨.inr (e.1, !e.2), ?_⟩
      simp only [point, neg_append, neg_zero, bit_not, Pi.single_neg]
  · rintro _ ⟨j, rfl⟩
    refine ⟨((j.1.1, !j.1.2), fun i => !j.2 i), ?_⟩
    simp only [test, neg_append, bit_not, Pi.single_neg]; rfl
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [test_point]
    rcases i with v | e
    · have a := Model.bit_sign (v j.1.1)
      have b := Model.bit_sign j.1.2
      simp only [entry, IsSign] at *
      rcases a with a | a <;> rcases b with b | b <;> simp [a, b]
    · have a := Model.bit_sign e.2
      have b := Model.bit_sign (j.2 e.1)
      simp only [entry, IsSign] at *
      rcases a with a | a <;> rcases b with b | b <;> simp [a, b]

/-- The hull of the points, by an explicit convex combination. -/
theorem point_hull (hs : 1 ≤ s) : convexHull ℝ (range (point : Point s k → _)) =
    {z | ∀ y ∈ range (test : Test s k → _), y ⬝ᵥ z ≤ 1} := by
  refine Subset.antisymm (fun z hz y hy => (model_pairing hs).le_one hz hy) fun z hz => ?_
  have h := (test_dot z).1 fun j => hz _ ⟨j, rfl⟩
  set τ := ∑ j, |z (Fin.natAdd s j)| with hτ
  set C := convexHull ℝ (range (point : Point s k → Space (s + k))) with hC
  have cube : ∀ x : Fin s → ℝ, (∀ i, |x i| ≤ 1) → (Fin.append x 0 : Space (s + k)) ∈ C := by
    intro x hx
    let L : (Fin s → ℝ) →ₗ[ℝ] Space (s + k) :=
      { toFun := fun x => Fin.append x 0
        map_add' := fun a b => by
          funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
        map_smul' := fun a b => by
          funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }
    have mem : x ∈ convexHull ℝ (univ.pi fun _ : Fin s => ({-1, 1} : Set ℝ)) := by
      rw [convexHull_pi]
      intro i _
      rw [convexHull_pair, segment_eq_Icc (by norm_num)]
      exact abs_le.1 (hx i)
    have : L x ∈ C := by
      have im : L x ∈ L '' convexHull ℝ (univ.pi fun _ : Fin s => ({-1, 1} : Set ℝ)) := ⟨x, mem, rfl⟩
      rw [L.image_convexHull] at im
      refine convexHull_mono ?_ im
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨.inl fun i => decide (w i < 0), ?_⟩
      change Fin.append _ 0 = Fin.append w 0
      congr 1; funext i
      rcases hw i trivial with e | e
      · simp only [e]; norm_num [bit]
      · have e : w i = 1 := e
        simp only [e]; norm_num [bit]
    exact this
  have hi : ∀ i, |z (Fin.castAdd k i)| ≤ 1 - τ := fun i => by linarith [h i]
  have τ1 : 0 ≤ 1 - τ := (abs_nonneg _).trans (hi ⟨0, hs⟩)
  let w : Option (Fin k) → ℝ := fun j => j.elim (1 - τ) fun j => |z (Fin.natAdd s j)|
  let p : Option (Fin k) → Space (s + k) := fun j =>
    j.elim (Fin.append (fun i => (1 - τ)⁻¹ * z (Fin.castAdd k i)) 0) fun j =>
      point (.inr (j, decide (z (Fin.natAdd s j) < 0)))
  have sum : ∑ j, w j • p j = z := by
    rw [Fintype.sum_option]
    conv_rhs => rw [split z]
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [w, p, Option.elim, point, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Fin.append_left, Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rcases τ1.eq_or_lt with e | e
      · have := hi i
        rw [← e] at this
        rw [abs_nonpos_iff.1 this, mul_zero, mul_zero]
      · rw [mul_inv_cancel_left₀ e.ne']
    · simp only [w, p, Option.elim, point, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Fin.append_right, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb.symm, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
      by_cases neg : z (Fin.natAdd s j) < 0
      · simp [bit, neg, abs_of_neg neg]
      · simp [bit, neg, abs_of_nonneg (not_lt.1 neg)]
  rw [← sum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => ?_) ?_ fun j _ => ?_
  · rcases j with _ | j
    · exact τ1
    · exact abs_nonneg _
  · rw [Fintype.sum_option]; change 1 - τ + τ = 1; ring
  · rcases j with _ | j
    · refine cube _ fun i => ?_
      rw [abs_mul, abs_inv, abs_of_nonneg τ1]
      rcases τ1.eq_or_lt with e | e
      · rw [← e, inv_zero, zero_mul]; exact zero_le_one
      · rw [inv_mul_le_one₀ e]; exact hi i
    · exact subset_convexHull ℝ _ ⟨.inr (j, _), rfl⟩

theorem test_hull (hs : 1 ≤ s) : convexHull ℝ (range (test : Test s k → _)) =
    prism (d := s + k) s := by
  rw [(model_pairing hs).bipolar (by omega) (point_hull hs)]
  ext z
  rw [prism_iff]
  exact forall_mem_range

theorem polar_hull (hs : 1 ≤ s) : convexHull ℝ (range (point : Point s k → _)) =
    polar (prism (d := s + k) s) := by
  rw [← test_hull hs, point_hull hs]
  ext z
  constructor
  · intro h x hx
    have cv : Convex ℝ {x : Space (s + k) | z ⬝ᵥ x ≤ 1} :=
      convex_halfSpace_le ⟨fun a b => dotProduct_add z a b, fun c a => dotProduct_smul c z a⟩ 1
    exact convexHull_min (fun x hx => by
      change z ⬝ᵥ x ≤ 1; rw [dotProduct_comm]; exact h x hx) cv hx
  · intro h y hy
    rw [dotProduct_comm]
    exact h y (subset_convexHull ℝ _ hy)

theorem point_ncard (hs : 1 ≤ s) : (range (point : Point s k → _)).ncard = 2 ^ s + 2 * k := by
  rw [← image_univ, (point_injective hs).injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card,
    Model.card_points]

theorem test_ncard : (range (test : Test s k → _)).ncard = 2 * (s * 2 ^ k) := by
  rw [← image_univ, test_injective.injOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card,
    Model.card_tests]

/-- Both models are two-level, with the sizes in the paper. -/
theorem models {d s : ℕ} (hs : 1 ≤ s) (le : s ≤ d) :
    (TwoLevel (prism (d := d) s) ∧ (vertices (prism (d := d) s)).ncard = 2 * (s * 2 ^ (d - s)) ∧
      (facets (prism (d := d) s)).ncard = 2 ^ s + 2 * (d - s)) ∧
    (TwoLevel (polar (prism (d := d) s)) ∧
      (vertices (polar (prism (d := d) s))).ncard = 2 ^ s + 2 * (d - s) ∧
      (facets (polar (prism (d := d) s))).ncard = 2 * (s * 2 ^ (d - s))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  have p := model_pairing (k := k) hs
  have a := p.twoLevel (by omega) (point_hull hs)
  have b := p.symm.twoLevel (by omega) (p.bipolar (by omega) (point_hull hs))
  rw [polar_hull hs, point_ncard hs, test_ncard] at a
  rw [test_hull hs, point_ncard hs, test_ncard] at b
  exact ⟨b, a⟩

end SignProjection.Polytope
