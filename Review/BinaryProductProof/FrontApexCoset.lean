module

public import Review.BinaryProductProof.FrontComplete
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

/-! # Many points in one coset

Let one function `h` of a tight configuration be the indicator of a point `ρ` among the points
where the first function is zero. If `h` is not constant on the other points, then differences of
these can be added to `ρ`. This gives at least as many points as there are where the first
function is one. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical Pointwise

variable {m : ℕ} {X : Type} [Fintype X] {Φ : Set (X → ℝ)} {φ : Fin (m+1) → X → ℝ}
  {h : X → ℝ} {ρ : X}

/-- The value at `ρ` of a function of the cut can be changed. -/
theorem change_value (c : Config (m+1) Φ) (f : Flag Φ φ)
    (t : TightAt (trace Φ {x | φ 0 x = 0}) (fun i x => φ i.succ x.val)) (hh : h ∈ Φ)
    (one : h ρ = 1) (rest : ∀ x, φ 0 x = 0 → x ≠ ρ → h x = 0)
    {g : X → ℝ} (hg : g ∈ Φ) {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    ∃ g' ∈ Φ, ∃ s : ℝ, ∀ x, g' x = g x + (ε - g ρ) * h x + s * φ 0 x := by
  have nonzero : φ 0 ≠ 0 := by
    obtain ⟨-, -, q, -, -, diag⟩ := f
    intro e
    have := diag 0
    rw [e] at this
    exact zero_ne_one this
  have mem : g + (ε - g ρ) • h ∈ Submodule.span ℝ Φ := Submodule.add_mem _
    (Submodule.subset_span hg) (Submodule.smul_mem _ _ (Submodule.subset_span hh))
  obtain ⟨g', hg', same⟩ := t.complete (c.cut (f.1 0) nonzero) f.cut
    (g := fun x => (g + (ε - g ρ) • h) x.val)
    (by rw [trace_span]; exact Submodule.mem_map_of_mem mem) (by
      intro x
      by_cases e : x.val = ρ
      · have : (g + (ε - g ρ) • h) x.val = ε := by
          rw [Pi.add_apply, Pi.smul_apply, e, one, smul_eq_mul]; ring
        rw [this]; exact hε
      · have : (g + (ε - g ρ) • h) x.val = g x.val := by
          rw [Pi.add_apply, Pi.smul_apply, rest _ x.property e, smul_zero, add_zero]
        rw [this]; exact c.bin g hg _)
  obtain ⟨s, hs⟩ := c.kernel f (Submodule.sub_mem _ (Submodule.subset_span hg') mem) fun x hx =>
    sub_eq_zero.2 (congrFun same ⟨x, hx⟩)
  refine ⟨g', hg', s, fun x => ?_⟩
  have := congrFun hs x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- (exchange), l. 884, as a statement on the values of the functions. -/
theorem exchange (c : Config (m+1) Φ) (f : Flag Φ φ) (t : TightAt Φ φ)
    (t' : TightAt (trace Φ {x | φ 0 x = 0}) (fun i x => φ i.succ x.val)) (hh : h ∈ Φ)
    (one : h ρ = 1) (rest : ∀ x, φ 0 x = 0 → x ≠ ρ → h x = 0)
    {a b : X} (ha : φ 0 a = 1) (hb : φ 0 b = 1) (ha' : h a = 1) (hb' : h b = 0) :
    ∃ x, ∀ g ∈ Submodule.span ℝ Φ, g x = g ρ - g a + g b := by
  let e : X → (X → ℝ) →ₗ[ℝ] ℝ := fun x => LinearMap.proj x
  let L := e ρ - e a + e b
  have value : ∀ g, L g = g ρ - g a + g b := fun g => rfl
  obtain ⟨x, hx⟩ := t.point c f L (by rw [value]; simp) fun g hg => by
    obtain ⟨g₀, h₀, s₀, e₀⟩ := change_value c f t' hh one rest hg (.inl rfl)
    obtain ⟨g₁, h₁, s₁, e₁⟩ := change_value c f t' hh one rest hg (.inr rfl)
    have a₀ := e₀ a; have b₀ := e₀ b; have a₁ := e₁ a; have b₁ := e₁ b
    rw [ha, ha'] at a₀ a₁
    rw [hb, hb'] at b₀ b₁
    rw [value]
    rcases c.bin g hg ρ with r | r <;> rcases c.bin g hg a with p | p <;>
      rcases c.bin g hg b with q | q <;> rw [r, p, q] <;> rw [r, p] at a₀ a₁ <;>
      rw [r, q] at b₀ b₁
    · left; norm_num
    · right; norm_num
    · exfalso
      rcases c.bin g₁ h₁ a with u | u <;> rcases c.bin g₁ h₁ b with v | v <;>
        rw [u] at a₁ <;> rw [v] at b₁ <;> linarith
    · left; norm_num
    · right; norm_num
    · exfalso
      rcases c.bin g₀ h₀ a with u | u <;> rcases c.bin g₀ h₀ b with v | v <;>
        rw [u] at a₀ <;> rw [v] at b₀ <;> linarith
    · left; norm_num
    · right; norm_num
  refine ⟨x, fun g hg => ?_⟩
  induction hg using Submodule.span_induction with
  | mem g hg => rw [← hx g hg, value]
  | zero => simp
  | add g g' _ _ e e' => simp only [Pi.add_apply, e, e']; ring
  | smul s g _ e => simp only [Pi.smul_apply, e, smul_eq_mul]; ring

/-- The points of the cut at which every combination that is constant on `R` has the value that
it has at `ρ`. -/
def coset (Φ : Set (X → ℝ)) (φ : X → ℝ) (ρ : X) : Finset X :=
  Finset.univ.filter fun x => φ x = 0 ∧
    ∀ g ∈ Submodule.span ℝ Φ, (∃ s, ∀ y, φ y = 1 → g y = s) → g x = g ρ

/-- (coset), l. 890. -/
theorem coset_card (c : Config (m+1) Φ) (f : Flag Φ φ) (t : TightAt Φ φ)
    (t' : TightAt (trace Φ {x | φ 0 x = 0}) (fun i x => φ i.succ x.val)) (hh : h ∈ Φ)
    (zero : φ 0 ρ = 0) (one : h ρ = 1) (rest : ∀ x, φ 0 x = 0 → x ≠ ρ → h x = 0)
    {a b : X} (ha : φ 0 a = 1) (hb : φ 0 b = 1) (ha' : h a = 1) (hb' : h b = 0) :
    Fintype.card {x | φ 0 x = 1} ≤ (coset Φ (φ 0) ρ).card := by
  let ev : X → (Φ → ℝ) := fun x g => g.val x
  have inj : Function.Injective ev := fun x y e => c.sep x y fun g hg => congrFun e ⟨g, hg⟩
  let P := Finset.univ.filter fun x => φ 0 x = 1 ∧ h x = 1
  let Q := Finset.univ.filter fun x => φ 0 x = 1 ∧ h x = 0
  have split : Fintype.card {x | φ 0 x = 1} = P.card + Q.card := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← Finset.filter_or]
      change Fintype.card {x // φ 0 x = 1} = _
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← and_or_left]
      exact (and_iff_left (c.bin h hh x).symm).symm
    · rw [Finset.disjoint_left]
      intro x h1 h2
      have e1 := (Finset.mem_filter.1 h1).2.2
      rw [(Finset.mem_filter.1 h2).2.2] at e1
      exact zero_ne_one e1
  let S := P.image fun x => -ev x
  let T := Q.image ev
  have cardS : S.card = P.card := Finset.card_image_of_injective _ (neg_injective.comp inj)
  have cardT : T.card = Q.card := Finset.card_image_of_injective _ inj
  have neS : S.Nonempty := ⟨-ev a, Finset.mem_image.2
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha, ha'⟩, rfl⟩⟩
  have neT : T.Nonempty := ⟨ev b, Finset.mem_image.2
    ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hb, hb'⟩, rfl⟩⟩
  have sum := cauchy_davenport_of_isAddTorsionFree neS neT
  have mem : ρ ∈ coset Φ (φ 0) ρ := Finset.mem_filter.2 ⟨Finset.mem_univ ρ, zero, fun _ _ _ => rfl⟩
  have sub : (S + T).image (fun v => ev ρ + v) ⊆ ((coset Φ (φ 0) ρ).erase ρ).image ev := by
    intro v hv
    obtain ⟨_, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨_, hs, _, ht, rfl⟩ := Finset.mem_add.1 hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨-, p1, p2⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, q1, q2⟩ := Finset.mem_filter.1 hq
    obtain ⟨x, hx⟩ := exchange c f t t' hh one rest p1 q1 p2 q2
    refine Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2
      ⟨Finset.mem_univ x, ?_, ?_⟩⟩, ?_⟩
    · rintro rfl
      have := hx h (Submodule.subset_span hh)
      rw [one, p2, q2] at this
      norm_num at this
    · have := hx _ (Submodule.subset_span (f.1 0))
      rw [zero, p1, q1] at this
      rw [this]; norm_num
    · rintro g hg ⟨s, hs⟩
      rw [hx g hg, hs p p1, hs q q1]; ring
    · funext g
      change g.val x = g.val ρ + (-g.val p + g.val q)
      rw [hx g.val (Submodule.subset_span g.property)]; ring
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (add_right_injective _),
    Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem mem] at this
  have := Finset.card_pos.2 ⟨ρ, mem⟩
  have := Finset.card_pos.2 neS
  omega

end SignProjection.Front
