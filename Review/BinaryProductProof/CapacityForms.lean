module

public import Review.BinaryProductProof.CapacityMany
public import Review.BinaryProductProof.SpanningFormula

@[expose] public section

/-! # Five extra forms with a large domain are a star -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical

variable {r : ℕ} {P : Finset (Space r)}

/-! ## The sign system of a spanning set of points -/

/-- The forms with sign values on `P`, in both orientations. -/
def allForms (P : Finset (Space r)) : Finset (Space r) :=
  (axes r ∪ extra P) ∪ (axes r ∪ extra P).image Neg.neg

theorem mem_tests (sub : P ⊆ half r) (sp : Spans P) {f : Space r} :
    f ∈ axes r ∪ extra P ↔ Normal f ∧ ∀ x ∈ P, IsSign (f ⬝ᵥ x) := by
  rw [← mem_coe, coe_union, ← tests_eq sub sp]; rfl

theorem spans_nonempty (hr : 1 ≤ r) (sp : Spans P) : P.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  rw [Spans, h, coe_empty, Submodule.span_empty] at sp
  have : (Pi.single ⟨0, hr⟩ 1 : Space r) ∈ (⊥ : Submodule ℝ (Space r)) := by rw [sp]; trivial
  have := congrFun ((Submodule.mem_bot ℝ).mp this) ⟨0, hr⟩
  simp at this

theorem mem_allForms (hr : 1 ≤ r) (sub : P ⊆ half r) (sp : Spans P) {f : Space r} :
    f ∈ allForms P ↔ ∀ x ∈ P, IsSign (f ⬝ᵥ x) := by
  rw [allForms, mem_union, mem_image]
  constructor
  · rintro (h | ⟨g, hg, rfl⟩)
    · exact ((mem_tests sub sp).mp h).2
    · intro x hx
      rw [neg_dotProduct, isSign_neg]
      exact ((mem_tests sub sp).mp hg).2 x hx
  · intro h
    obtain ⟨y, hy⟩ := spans_nonempty hr sp
    have nz : f ≠ 0 := by
      rintro rfl
      exact sign_ne_zero (h y hy) (zero_dotProduct _)
    rcases normal_or nz with n | n
    · exact Or.inl ((mem_tests sub sp).mpr ⟨n, h⟩)
    · refine Or.inr ⟨-f, (mem_tests sub sp).mpr ⟨n, fun x hx => ?_⟩, neg_neg f⟩
      rw [neg_dotProduct, isSign_neg]
      exact h x hx

theorem forms_ext (sp : Spans P) {f g : Space r} (h : ∀ x ∈ P, f ⬝ᵥ x = g ⬝ᵥ x) : f = g := by
  by_contra ne
  exact not_spans (sub_ne_zero.mpr ne) (fun x hx => by rw [sub_dotProduct, h x hx, sub_self]) sp

/-- The points of `P` in both orientations. -/
def allPoints (P : Finset (Space r)) : Finset (Space r) := P ∪ P.image Neg.neg

theorem allPoints_sign {f : Space r} (h : ∀ x ∈ P, IsSign (f ⬝ᵥ x)) {x : Space r}
    (hx : x ∈ allPoints P) : IsSign (f ⬝ᵥ x) := by
  rcases mem_union.mp hx with hx | hx
  · exact h x hx
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [dotProduct_neg]
    exact (h y hy).opp

theorem allPoints_neg {x : Space r} (hx : x ∈ allPoints P) : -x ∈ allPoints P := by
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_right _ (mem_image_of_mem _ hx)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [neg_neg]; exact mem_union_left _ hy

theorem allPoints_card (hr : 1 ≤ r) (sub : P ⊆ half r) : #(allPoints P) = 2 * #P := by
  rw [allPoints, card_union_of_disjoint, card_image_of_injective _ neg_injective, two_mul]
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
  exact half_proj hr y (sub hy') (sub hx)

theorem allForms_card (sub : P ⊆ half r) (sp : Spans P) : #(allForms P) = 2 * (r + #(extra P)) := by
  rw [allForms, card_union_of_disjoint, card_image_of_injective _ neg_injective, two_mul,
    card_union_of_disjoint (extra_disjoint P), axes_card]
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
  exact ((mem_tests sub sp).mp hy').1.not_neg ((mem_tests sub sp).mp hx).1

/-- Evaluation at the points of `P`. -/
def evalAt (P : Finset (Space r)) : Space r →ₗ[ℝ] (allPoints P → ℝ) where
  toFun f x := f ⬝ᵥ x.val
  map_add' _ _ := funext fun _ => add_dotProduct ..
  map_smul' _ _ := funext fun _ => smul_dotProduct ..

theorem evalAt_injective (sp : Spans P) : Function.Injective (evalAt P) := fun _ _ h =>
  forms_ext sp fun x hx => congrFun h ⟨x, mem_union_left _ hx⟩

theorem axis_form (hr : 1 ≤ r) (sub : P ⊆ half r) (sp : Spans P) (k : Fin r) :
    Pi.single k 1 ∈ allForms P := (mem_allForms hr sub sp).mpr fun x hx => by
  rw [single_one_dotProduct]
  exact (mem_half.mp (sub hx)).1 k

def system (hr : 1 ≤ r) (sub : P ⊆ half r) (sp : Spans P) : System where
  I := allPoints P
  inh := ((spans_nonempty hr sp).mono subset_union_left).to_subtype
  B := (allForms P).image (evalAt P)
  has := ⟨_, mem_image_of_mem _ (axis_form hr sub sp ⟨0, hr⟩)⟩
  signs := by
    intro f hf x
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    exact allPoints_sign ((mem_allForms hr sub sp).mp hg) x.property
  closed := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨-g, (mem_allForms hr sub sp).mpr fun x hx => ?_, map_neg _ _⟩
    rw [neg_dotProduct, isSign_neg]
    exact (mem_allForms hr sub sp).mp hg x hx
  sep := by
    intro x y h
    refine Subtype.ext (funext fun k => ?_)
    have := h _ (mem_image_of_mem _ (axis_form hr sub sp k))
    change Pi.single k 1 ⬝ᵥ x.val = Pi.single k 1 ⬝ᵥ y.val at this
    rwa [single_one_dotProduct, single_one_dotProduct] at this
  refl := by
    intro x
    refine ⟨⟨-x.val, allPoints_neg x.property⟩, fun f hf => ?_⟩
    obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact dotProduct_neg g x.val

variable (hr : 1 ≤ r) (sub : P ⊆ half r) (sp : Spans P)

theorem system_card : Fintype.card (system hr sub sp).I = 2 * #P := by
  rw [← allPoints_card hr sub]; exact Fintype.card_coe _

theorem system_b : (system hr sub sp).b = r + #(extra P) := by
  have h := (system hr sub sp).card_b
  have e : #(system hr sub sp).B = #(allForms P) := card_image_of_injective _ (evalAt_injective sp)
  rw [e, allForms_card sub sp] at h
  omega

theorem system_rank : (system hr sub sp).rank = r := by
  have top : Submodule.span ℝ (allForms P : Set (Space r)) = ⊤ := by
    have h := axes_spans r
    unfold Spans at h
    rw [eq_top_iff, ← h]
    refine Submodule.span_mono fun f hf => ?_
    exact mem_coe.mpr (mem_union_left _ (mem_union_left _ (mem_coe.mp hf)))
  change finrank ℝ (Submodule.span ℝ (((allForms P).image (evalAt P) : Finset _) : Set (allPoints P → ℝ))) = r
  rw [coe_image, ← Submodule.map_span, top, Submodule.map_top,
    LinearMap.finrank_range_of_inj (evalAt_injective sp)]
  simp

/-- The conclusion of `common_sum` for forms. The point `y` orients the partners. -/
theorem common_form {hr : 1 ≤ r} (sub : P ⊆ half r) (sp : Spans P) (many : 5 ≤ #(extra P))
    (large : 15*2^(r-1) ≤ 32*#P) :
    ∃ (s y : Space r) (p : Space r), y ∈ allPoints P ∧ p ∈ allForms P ∧ s - p ∈ allForms P ∧ p ≠ s - p ∧
      (∀ u ∈ allForms P, s - u ∈ allForms P → u ⬝ᵥ y = 1) ∧
      2*(#(extra P) + 1) ≤ #((allForms P).filter fun u => s - u ∈ allForms P) := by
  obtain ⟨p', q', c, h⟩ := (system hr sub sp).common_sum (by rw [system_rank, system_b]; omega) (by
    rw [system_rank, system_card, show 2^r = 2*2^(r-1) by rw [← pow_succ', show r-1+1 = r by omega]]
    omega)
  obtain ⟨p, hp, rfl⟩ := mem_image.mp c.left
  obtain ⟨q, hq, rfl⟩ := mem_image.mp c.right
  rw [system_b, system_rank, Nat.add_sub_cancel_left] at h
  obtain ⟨y, hy, two⟩ : ∃ y ∈ allPoints P, (p+q) ⬝ᵥ y = 2 := by
    obtain ⟨i, hi⟩ := c.nonzero
    rcases c.out (mem_compl.mp hi) with e | e
    · exact ⟨i.val, i.property, by rw [add_dotProduct]; exact e⟩
    · refine ⟨-i.val, allPoints_neg i.property, ?_⟩
      have e : p ⬝ᵥ i.val + q ⬝ᵥ i.val = -2 := e
      rw [dotProduct_neg, add_dotProduct, e, neg_neg]
  refine ⟨p+q, y, p, hy, hp, by rwa [add_sub_cancel_left], ?_, fun u hu hu' => ?_, h.trans ?_⟩
  · rw [add_sub_cancel_left]
    exact fun e => c.ne (congrArg _ e)
  · have a := allPoints_sign ((mem_allForms hr sub sp).mp hu) hy
    have b := allPoints_sign ((mem_allForms hr sub sp).mp hu') hy
    rw [sub_dotProduct, two] at b
    rcases a with a | a
    · exact a
    · rw [a] at b; rcases b with b | b <;> norm_num at b
  · refine (card_le_card fun x hx => ?_).trans (card_image_le (f := evalAt P))
    obtain ⟨h1, h2⟩ := System.mem_partners.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
    obtain ⟨v, hv, e⟩ := mem_image.mp h2
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hu, ?_⟩)
    have e : evalAt P v = evalAt P (p+q-u) := by rw [map_sub, map_add]; exact e
    rwa [← evalAt_injective sp e]

end SignProjection.Spanning
