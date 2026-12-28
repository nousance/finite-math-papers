module

public import Review.BinaryProductProof.PolytopeModel
public import Review.BinaryProductProof.Classification

@[expose] public section

/-! # Equality up to affine equivalence

At equality the vertices and normals, seen from the centre, form a symmetric pairing
with all values `±1`. Half of it is a reduced sign table at the bound, so the canonical
table applies. Matching tables induce a linear isomorphism, which carries the polytope
to the model. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d l s k : ℕ} {K : Set (Space d)} {o : Space d}

def AffineEquivalent (K L : Set (Space d)) : Prop := ∃ e : Space d ≃ᵃ[ℝ] Space d, e '' K = L

/-! ## Half of a symmetric pairing -/

open Model (bit)
open SignProjection.Hierarchy (threshold target)

theorem bit_smul_mem {X N : Set (Space d)} (p : Pairing X N) (b : Bool) {x : Space d}
    (hx : x ∈ X) : bit b • x ∈ X := by
  cases b
  · simpa [bit] using hx
  · simpa [bit] using p.neg x hx

namespace Pairing
variable {X N : Set (Space d)}

abbrev Half (X : Set (Space d)) (y : Space d) := {x // x ∈ X ∧ y ⬝ᵥ x = 1}

def double (p : Pairing X N) (y : Space d) (q : Bool × Half X y) : X :=
  ⟨bit q.1 • q.2.val, bit_smul_mem p q.1 q.2.property.1⟩

theorem double_bijective (p : Pairing X N) {y : Space d} (hy : y ∈ N) :
    Function.Bijective (p.double y) := by
  constructor
  · rintro ⟨b, x⟩ ⟨b', x'⟩ e
    have e : bit b • x.val = bit b' • x'.val := congrArg Subtype.val e
    have v := congrArg (fun z => y ⬝ᵥ z) e
    simp only [dotProduct_smul, x.property.2, x'.property.2, smul_eq_mul, mul_one] at v
    obtain rfl := Model.bit_inj v
    have ne : bit b ≠ 0 := by cases b <;> norm_num [bit]
    rw [Subtype.ext (smul_right_injective _ ne e)]
  · rintro ⟨x, hx⟩
    rcases p.sign x hx y hy with e | e
    · exact ⟨(false, ⟨x, hx, e⟩), Subtype.ext (by simp [double, bit])⟩
    · exact ⟨(true, ⟨-x, p.neg x hx, by rw [dotProduct_neg, e, neg_neg]⟩),
        Subtype.ext (by simp [double, bit])⟩

theorem finite_half (p : Pairing X N) (y : Space d) : Finite (Half X y) :=
  (p.finite.subset (fun _ h => h.1 : {x | x ∈ X ∧ y ⬝ᵥ x = 1} ⊆ X)).to_subtype

theorem half_card (p : Pairing X N) {y : Space d} (hy : y ∈ N) [Fintype (Half X y)] :
    2 * Fintype.card (Half X y) = X.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ (p.double_bijective hy)),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

theorem half_span (p : Pairing X N) {y : Space d} (hy : y ∈ N) :
    Submodule.span ℝ (range fun x : Half X y => x.val) = ⊤ := by
  rw [eq_top_iff, ← p.span, Submodule.span_le]
  intro x hx
  obtain ⟨⟨b, x'⟩, e⟩ := (p.double_bijective hy).2 ⟨x, hx⟩
  have e : bit b • x'.val = x := congrArg Subtype.val e
  rw [← e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x', rfl⟩)

theorem large (p : Pairing X N) (dp : 1 ≤ d) : 2 * d ≤ X.ncard := by
  obtain ⟨y, hy⟩ := p.symm.nonempty dp
  have := p.finite_half y
  have := Fintype.ofFinite (Half X y)
  rw [← p.half_card hy]
  have c := finrank_range_le_card (R := ℝ) (fun x : Half X y => x.val)
  rw [Set.finrank, p.half_span hy, finrank_top, finrank_fin_fun] at c
  omega

/-- The canonical table for a symmetric pairing at the bound. -/
theorem classify (p : Pairing X N) (dp : 1 ≤ d) (hs : 1 ≤ s) (rk : d ≤ s + k)
    (a : threshold s k < X.ncard) (b : threshold s k < N.ncard)
    (eq : X.ncard * N.ncard = 4 * target s k) :
    Model.Classified (fun (x : X) (y : N) => y.val ⬝ᵥ x.val) s k := by
  obtain ⟨x₀, hx₀⟩ := p.nonempty dp
  obtain ⟨y₀, hy₀⟩ := p.symm.nonempty dp
  have := p.finite_half y₀
  have := p.symm.finite_half x₀
  have := Fintype.ofFinite (Half X y₀)
  have := Fintype.ofFinite (Half N x₀)
  have ca := p.half_card hy₀
  have cb := p.symm.half_card hx₀
  let M : Matrix (Half X y₀) (Half N x₀) ℝ := Matrix.of fun x y => y.val ⬝ᵥ x.val
  have sg : ∀ i j, IsSign (M i j) := fun i j => p.sign _ i.property.1 _ j.property.1
  have table : ∀ i j, (p.symm.double x₀ j).val ⬝ᵥ (p.double y₀ i).val =
      Model.signedTable M i j := by
    rintro ⟨b, x⟩ ⟨b', y⟩
    change (bit b' • y.val) ⬝ᵥ (bit b • x.val) = bit b * (bit b' * (y.val ⬝ᵥ x.val))
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have red : ∀ {X N : Set (Space d)} (p : Pairing X N) {x₀ y₀ : Space d} (_ : x₀ ∈ X)
      (hy₀ : y₀ ∈ N), Reduced fun (x : Half X y₀) (y : Half N x₀) => y.val ⬝ᵥ x.val := by
    intro X N p x₀ y₀ hx₀ hy₀
    have sp := p.symm.half_span hx₀
    constructor
    · intro x x' e
      refine Subtype.ext (sub_eq_zero.1 (zero_of_span sp ?_))
      rintro _ ⟨y, rfl⟩
      have e : y.val ⬝ᵥ x.val = y.val ⬝ᵥ x'.val := e y
      change y.val ⬝ᵥ (x.val - x'.val) = 0
      rw [dotProduct_sub, e, sub_self]
    · intro x x' e
      have : x.val + x'.val = 0 := by
        refine zero_of_span sp ?_
        rintro _ ⟨y, rfl⟩
        have e : y.val ⬝ᵥ x.val = -(y.val ⬝ᵥ x'.val) := e y
        change y.val ⬝ᵥ (x.val + x'.val) = 0
        rw [dotProduct_add, e, neg_add_cancel]
      have := congrArg (fun z => y₀ ⬝ᵥ z) this
      simp only [dotProduct_add, x.property.2, x'.property.2, dotProduct_zero] at this
      norm_num at this
  have rows : Reduced M.row := red p hx₀ hy₀
  have cols : Reduced M.col := by
    have h := red p.symm hy₀ hx₀
    constructor
    · intro y y' e
      exact h.1 y y' fun x => by
        change x.val ⬝ᵥ y.val = x.val ⬝ᵥ y'.val
        rw [dotProduct_comm, dotProduct_comm x.val]; exact e x
    · intro y y' e
      exact h.2 y y' fun x => by
        change x.val ⬝ᵥ y.val = -(x.val ⬝ᵥ y'.val)
        rw [dotProduct_comm, dotProduct_comm x.val]; exact e x
  have rank : M.rank ≤ s + k := by
    have fac : M = (Matrix.of fun (x : Half X y₀) i => x.val i) *
        (Matrix.of fun i (y : Half N x₀) => y.val i) := by
      ext x y
      exact dotProduct_comm y.val x.val
    rw [fac]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans
      (by rwa [Fintype.card_fin])
  have m := Model.equality_sign M sg rows cols hs rank (by omega) (by omega)
    (by rw [← ca, ← cb] at eq; nlinarith)
  let u := Equiv.ofBijective _ (p.double_bijective hy₀)
  let v := Equiv.ofBijective _ (p.symm.double_bijective hx₀)
  rcases m with m | ⟨x, y, m⟩
  · exact Or.inl (Model.transport_either u v table m)
  · exact Or.inr ⟨x, y, Model.transport_either u v table m⟩

end Pairing

/-! ## A table determines the vectors -/

theorem transfer {ι κ : Type} {n : ℕ} (a : ι → Space d) (b : κ → Space d) (p : ι → Space n)
    (t : κ → Space n) (sa : Submodule.span ℝ (range a) = ⊤) (sb : Submodule.span ℝ (range b) = ⊤)
    (sp : Submodule.span ℝ (range p) = ⊤) (st : Submodule.span ℝ (range t) = ⊤)
    (e : ∀ i j, b j ⬝ᵥ a i = t j ⬝ᵥ p i) :
    ∃ T : Space d ≃ₗ[ℝ] Space n, ∀ j w, t j ⬝ᵥ T w = b j ⬝ᵥ w := by
  have ib := evaluate_injective sb
  have it := evaluate_injective st
  have r : LinearMap.range (evaluate b) = LinearMap.range (evaluate t) := by
    rw [LinearMap.range_eq_map, LinearMap.range_eq_map, ← sa, ← sp, Submodule.map_span,
      Submodule.map_span, ← range_comp, ← range_comp]
    congr 2; funext i j
    change a i ⬝ᵥ b j = p i ⬝ᵥ t j
    rw [dotProduct_comm, e, dotProduct_comm]
  let T := ((LinearEquiv.ofInjective _ ib).trans (LinearEquiv.ofEq _ _ r)).trans
    (LinearEquiv.ofInjective _ it).symm
  refine ⟨T, fun j w => ?_⟩
  have : LinearEquiv.ofInjective _ it (T w) =
      LinearEquiv.ofEq _ _ r (LinearEquiv.ofInjective _ ib w) := by
    simp [T]
  have := congrFun (congrArg Subtype.val this) j
  change T w ⬝ᵥ t j = w ⬝ᵥ b j at this
  rw [dotProduct_comm, this, dotProduct_comm]

theorem realize {X N : Set (Space d)} (p : Pairing X N) (hs : 1 ≤ s)
    (m : Model.Either (fun (x : X) (y : N) => y.val ⬝ᵥ x.val) s k) :
    (∃ T : Space d ≃ₗ[ℝ] Space (s + k), ∀ w, (∀ y ∈ N, y ⬝ᵥ w ≤ 1) ↔ T w ∈ prism s) ∨
    (∃ T : Space d ≃ₗ[ℝ] Space (s + k), ∀ w, (∀ y ∈ N, y ⬝ᵥ w ≤ 1) ↔ T w ∈ polar (prism s)) := by
  have q := model_pairing (k := k) hs
  have rng : ∀ {A : Type} {Y : Set (Space d)} (u : A ≃ Y), range (fun i => (u i).val) = Y := by
    intro A Y u
    have := u.surjective.range_comp (fun y : Y => y.val)
    rw [Subtype.range_coe] at this; exact this
  rcases m with ⟨u, v, e⟩ | ⟨u, v, e⟩
  · right
    obtain ⟨T, hT⟩ := transfer (fun i => (u i).val) (fun j => (v j).val) point test
      (by rw [rng]; exact p.span) (by rw [rng]; exact p.span') q.span q.span'
      (fun i j => by rw [test_point]; exact e i j)
    refine ⟨T, fun w => ?_⟩
    rw [← polar_hull hs, point_hull hs]
    change _ ↔ ∀ y ∈ range test, y ⬝ᵥ T w ≤ 1
    rw [forall_mem_range]
    simp only [hT]
    exact ⟨fun h j => h _ (v j).property, fun h y hy => by
      have := h (v.symm ⟨y, hy⟩); rwa [v.apply_symm_apply] at this⟩
  · left
    obtain ⟨T, hT⟩ := transfer (fun j => (v j).val) (fun i => (u i).val) test point
      (by rw [rng]; exact p.span) (by rw [rng]; exact p.span') q.span' q.span
      (fun j i => by rw [dotProduct_comm (point i), test_point]; exact e i j)
    refine ⟨T, fun w => ?_⟩
    rw [prism_iff]
    simp only [hT]
    exact ⟨fun h j => h _ (u j).property, fun h y hy => by
      have := h (u.symm ⟨y, hy⟩); rwa [u.apply_symm_apply] at this⟩

/-! ## The polytope from its normals -/

theorem Body.mem_iff (h : Body K) (ho : o ∈ interior K) {x : Space d} :
    x ∈ K ↔ ∀ y ∈ normals K o, y ⬝ᵥ (x - o) ≤ 1 := by
  refine ⟨fun hx y hy => hy.1 x hx, fun hx => ?_⟩
  by_contra no
  obtain ⟨f, u, lo, hi⟩ := geometric_hahn_banach_closed_point h.convex h.compact.isClosed no
  obtain ⟨a, eval⟩ := functional f.toLinearMap
  have eval : ∀ x, a ⬝ᵥ x = f x := eval
  have cp : 0 < u - f o := sub_pos.2 (lo o (interior_subset ho))
  have mem : (u - f o)⁻¹ • a ∈ dual K o := by
    intro w hw
    rw [smul_dotProduct, dotProduct_sub, eval, eval, smul_eq_mul, inv_mul_le_one₀ cp]
    linarith [lo w hw]
  rw [← closure_convexHull_extremePoints (dual_compact ho) dual_convex] at mem
  have cv : Convex ℝ {y : Space d | y ⬝ᵥ (x - o) ≤ 1} :=
    convex_halfSpace_le ⟨fun a b => add_dotProduct a b _, fun c a => smul_dotProduct c a _⟩ 1
  have cl : IsClosed {y : Space d | y ⬝ᵥ (x - o) ≤ 1} := isClosed_le
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const) continuous_const
  have := closure_minimal (convexHull_min (fun y hy => hx y hy) cv) cl mem
  change ((u - f o)⁻¹ • a) ⬝ᵥ (x - o) ≤ 1 at this
  rw [smul_dotProduct, dotProduct_sub, eval, eval, smul_eq_mul, inv_mul_le_one₀ cp] at this
  linarith

theorem Body.equivalent (h : Body K) (ho : o ∈ interior K) {L : Set (Space d)}
    (T : Space d ≃ₗ[ℝ] Space d) (e : ∀ w, (∀ y ∈ normals K o, y ⬝ᵥ w ≤ 1) ↔ T w ∈ L) :
    AffineEquivalent K L := by
  refine ⟨(AffineEquiv.constVAdd ℝ (Space d) (-o)).trans T.toAffineEquiv, ?_⟩
  have val : ∀ x, (AffineEquiv.constVAdd ℝ (Space d) (-o)).trans T.toAffineEquiv x = T (x - o) := by
    intro x
    change T (-o + x) = _
    rw [neg_add_eq_sub]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [val]
    exact (e _).1 ((h.mem_iff ho).1 hx)
  · intro hz
    refine ⟨T.symm z + o, (h.mem_iff ho).2 ((e _).2 ?_), ?_⟩
    · rwa [add_sub_cancel_right, T.apply_symm_apply]
    · rw [val, add_sub_cancel_right, T.apply_symm_apply]

/-- Vertices and normals seen from a centre of symmetry. -/
theorem TwoLevel.pairing (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K)
    (sym : ∀ x ∈ vertices K, (2 : ℝ) • o - x ∈ vertices K) :
    Pairing ((fun x => x - o) '' vertices K) (normals K o) := by
  have flip : ∀ x : Space d, (2 : ℝ) • o - x - o = -(x - o) := fun x => by rw [two_smul]; abel
  have negd : ∀ y ∈ dual K o, -y ∈ dual K o := by
    intro y hy
    rw [h.1.mem_dual] at hy ⊢
    intro x hx
    have := hy _ (sym x hx)
    rwa [flip, dotProduct_neg, ← neg_dotProduct] at this
  refine ⟨h.1.finite.image _, h.1.normals_finite, ?_, ?_, ?_, h.1.normals_span ho, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, sym x hx, flip x⟩
  · intro y hy
    have img : (LinearEquiv.neg ℝ : Space d ≃ₗ[ℝ] Space d) '' dual K o = dual K o := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact negd y hy
      · intro hz; exact ⟨-z, negd z hz, neg_neg z⟩
    have := image_extremePoints (𝕜 := ℝ) (LinearEquiv.neg ℝ : Space d ≃ₗ[ℝ] Space d) (dual K o)
    rw [img] at this
    rw [normals, ← this]
    exact ⟨y, hy, rfl⟩
  · refine span_top fun z hz => (h.1.vanish ho (t := 0) (u := z) fun x hx => ?_).2
    rw [zero_add, dotProduct_comm]; exact hz _ ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy
    obtain ⟨c, lt, two, -⟩ := h.level dp ho hy
    obtain ⟨w, hw, one⟩ := tight_nonempty dp (h.1.tight_span hy)
    have v : y ⬝ᵥ ((2 : ℝ) • o - w - o) = -1 := by rw [flip, dotProduct_neg, one]
    have : c = -1 := by
      rcases two _ (sym w hw) with e | e
      · rw [v] at e; norm_num at e
      · rw [← e, v]
    rw [this] at two
    exact two x hx

/-- In dimension one the normals are opposite, and a scaling suffices. -/
theorem segment {X N : Set (Space 1)} (p : Pairing X N) :
    ∃ T : Space 1 ≃ₗ[ℝ] Space 1, ∀ w, (∀ y ∈ N, y ⬝ᵥ w ≤ 1) ↔ T w ∈ prism 1 := by
  obtain ⟨x, hx⟩ := p.nonempty le_rfl
  obtain ⟨y, hy⟩ := p.symm.nonempty le_rfl
  have dot : ∀ a b : Space 1, a ⬝ᵥ b = a 0 * b 0 := fun a b => by simp [dotProduct]
  have xy := p.sign x hx y hy
  rw [dot] at xy
  have y0 : y 0 ≠ 0 := by
    intro e; rw [e, zero_mul] at xy
    rcases xy with e | e <;> norm_num at e
  refine ⟨LinearEquiv.smulOfNeZero ℝ (Space 1) (y 0) y0, fun w => ?_⟩
  have mem : (LinearEquiv.smulOfNeZero ℝ (Space 1) (y 0) y0) w ∈ prism 1 ↔ |y 0 * w 0| ≤ 1 := by
    change (∑ i : Fin 1 with i.val < 1, |y 0 * w i| ≤ 1 ∧
      ∀ i : Fin 1, 1 ≤ i.val → |y 0 * w i| ≤ 1) ↔ _
    rw [Finset.sum_filter]
    simp
  rw [mem, abs_le]
  constructor
  · intro h
    have a := h y hy
    have b := h _ (p.neg' y hy)
    rw [dot] at a b
    rw [Pi.neg_apply] at b
    exact ⟨by linarith, a⟩
  · rintro ⟨a, b⟩ z hz
    have xz := p.sign x hx z hz
    rw [dot] at xz ⊢
    have x0 : x 0 ≠ 0 := by
      intro e; rw [e, mul_zero] at xy
      rcases xy with e | e <;> norm_num at e
    have : z 0 = y 0 ∨ z 0 = -y 0 := by
      rcases xy with e | e <;> rcases xz with e' | e'
      · left; exact mul_right_cancel₀ x0 (e'.trans e.symm)
      · right; refine mul_right_cancel₀ x0 ?_; rw [e', neg_mul, e]
      · right; refine mul_right_cancel₀ x0 ?_; rw [e', neg_mul, e, neg_neg]
      · left; exact mul_right_cancel₀ x0 (e'.trans e.symm)
    rcases this with e | e <;> rw [e]
    · exact b
    · linarith

/-- The complete list at equality. -/
theorem TwoLevel.classify (h : TwoLevel K)
    (test : Slab.Eligible d l (vertices K).ncard (facets K).ncard)
    (eq : (vertices K).ncard * (facets K).ncard = 4 * Slab.value d l) :
    AffineEquivalent K (prism (d - l)) ∨ AffineEquivalent K (polar (prism (d - l))) ∨
    (d = 5 ∧ l = 1 ∧ (AffineEquivalent K (prism 3) ∨ AffineEquivalent K (polar (prism 3)))) := by
  obtain ⟨-, -, c, hc, sym, -⟩ := h.centre test eq
  have ld := test.1
  have dp : 1 ≤ d := by omega
  have p := h.pairing dp hc sym
  have cx : ((fun x => x - c) '' vertices K).ncard = (vertices K).ncard :=
    (sub_left_injective.injOn).ncard_image
  have cn : (normals K c).ncard = (facets K).ncard := (h.1.facets_card dp hc).symm
  rcases dp.eq_or_lt with rfl | two
  · obtain rfl : l = 0 := by omega
    obtain ⟨T, hT⟩ := segment p
    exact Or.inl (h.1.equivalent hc T hT)
  obtain ⟨s, rfl⟩ : ∃ s, d = s + l := ⟨d - l, by omega⟩
  rw [Nat.add_sub_cancel]
  have hs : 1 ≤ s := by omega
  have val : Slab.value (s + l) l = target s l := by
    rw [Slab.value, Nat.add_sub_cancel]; rfl
  have m := p.classify (s := s) (k := l) dp hs le_rfl ?_ ?_ (by rw [cx, cn, eq, val])
  · rcases m with m | ⟨rfl, rfl, m⟩
    · rcases realize p hs m with ⟨T, hT⟩ | ⟨T, hT⟩
      · exact Or.inl (h.1.equivalent hc T hT)
      · exact Or.inr (Or.inl (h.1.equivalent hc T hT))
    · refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
      rcases realize p (by norm_num) m with ⟨T, hT⟩ | ⟨T, hT⟩
      · exact Or.inl (h.1.equivalent hc T hT)
      · exact Or.inr (h.1.equivalent hc T hT)
  · rw [cx, threshold]
    rcases test.2 with rfl | ⟨a, -⟩
    · have := p.large dp; rw [cx] at this; simp; omega
    · rwa [Nat.add_sub_cancel] at a
  · rw [cn, threshold]
    rcases test.2 with rfl | ⟨-, b⟩
    · have := p.symm.large dp; rw [cn] at this; simp; omega
    · rwa [Nat.add_sub_cancel] at b

/-! ## Affine equivalence preserves the counts -/

theorem image_vertices (e : Space d ≃ᵃ[ℝ] Space d) (K : Set (Space d)) :
    vertices (e '' K) = e '' vertices K := by
  have seg : ∀ x y, e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toAffineMap
  ext b
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    refine ⟨a, ⟨ha, fun x hx y hy m => e.injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ?_)⟩, rfl⟩
    rw [← seg]; exact ⟨a, m, rfl⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ m
    rw [← seg] at m
    obtain ⟨w, hw, e'⟩ := m
    rw [e.injective e'] at hw
    rw [h hx hy hw]

theorem Facet.image (e : Space d ≃ᵃ[ℝ] Space d) {F : Set (Space d)} (h : Facet K F) :
    Facet (e '' K) (e '' F) := by
  obtain ⟨ne, ⟨a, b, le, rfl⟩, dim⟩ := h
  obtain ⟨a', ha⟩ := functional ((dotProductBilin ℝ ℝ a) ∘ₗ e.symm.linear.toLinearMap)
  have val : ∀ x, a' ⬝ᵥ e x = a ⬝ᵥ x + a' ⬝ᵥ e 0 := by
    intro x
    have h : a' ⬝ᵥ (e x - e 0) = a ⬝ᵥ x := by
      rw [ha]
      have lin : e x - e 0 = e.linear x := by
        simpa using (e.toAffineMap.linear_apply_vsub x 0).symm
      change a ⬝ᵥ e.linear.symm (e x - e 0) = _
      rw [lin, LinearEquiv.symm_apply_apply]
    rw [dotProduct_sub] at h; linarith
  refine ⟨ne.image e, ⟨a', b + a' ⬝ᵥ e 0, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [val]; linarith [le x hx]
  · ext z; constructor
    · rintro ⟨x, ⟨hx, v⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [val, v]⟩
    · rintro ⟨⟨x, hx, rfl⟩, v⟩
      rw [val, add_left_inj] at v
      exact ⟨x, ⟨hx, v⟩, rfl⟩
  · refine Eq.trans (congrArg (· + 1) ?_) dim
    have : vectorSpan ℝ (e '' {x ∈ K | a ⬝ᵥ x = b}) =
        (vectorSpan ℝ {x ∈ K | a ⬝ᵥ x = b}).map e.linear.toLinearMap := by
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
      exact congrArg _ e.toAffineMap.image_vsub_image
    rw [this]
    exact LinearEquiv.finrank_map_eq e.linear _

theorem AffineEquivalent.counts {L : Set (Space d)} (h : AffineEquivalent K L) :
    (vertices L).ncard = (vertices K).ncard ∧ (facets L).ncard = (facets K).ncard := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨by rw [image_vertices, e.injective.injOn.ncard_image], ?_⟩
  have : facets (e '' K) = (fun F => e '' F) '' facets K := by
    ext G; constructor
    · intro hG
      have back : ∀ S : Set (Space d), e.symm '' (e '' S) = S := fun S => by
        rw [← image_comp]; simp
      have forth : e '' (e.symm '' G) = G := by rw [← image_comp]; simp
      have := Facet.image e.symm hG
      rw [back] at this
      exact ⟨_, this, forth⟩
    · rintro ⟨F, hF, rfl⟩
      exact Facet.image e hF
  rw [this, (image_injective.2 e.injective).injOn.ncard_image]

/-- Equality holds exactly for the listed polytopes. -/
theorem TwoLevel.equality_iff (h : TwoLevel K)
    (test : Slab.Eligible d l (vertices K).ncard (facets K).ncard) :
    (vertices K).ncard * (facets K).ncard = 4 * Slab.value d l ↔
    AffineEquivalent K (prism (d - l)) ∨ AffineEquivalent K (polar (prism (d - l))) ∨
    (d = 5 ∧ l = 1 ∧ (AffineEquivalent K (prism 3) ∨ AffineEquivalent K (polar (prism 3)))) := by
  refine ⟨h.classify test, fun list => ?_⟩
  have ld := test.1
  have pow : 2 ^ (d - l) = 2 * 2 ^ (d - l - 1) := by
    rw [← pow_succ']; congr 1; omega
  have val : 2 * ((d - l) * 2 ^ (d - (d - l))) * (2 ^ (d - l) + 2 * (d - (d - l))) =
      4 * Slab.value d l := by
    rw [show d - (d - l) = l by omega, pow, Slab.value]; ring
  obtain ⟨⟨-, a, b⟩, -, a', b'⟩ := models (d := d) (s := d - l) (by omega) (by omega)
  rcases list with e | e | ⟨rfl, rfl, e⟩
  · rw [← e.counts.1, ← e.counts.2, a, b, val]
  · rw [← e.counts.1, ← e.counts.2, a', b', mul_comm, val]
  · obtain ⟨⟨-, a, b⟩, -, a', b'⟩ := models (d := 5) (s := 3) (by norm_num) (by norm_num)
    rcases e with e | e
    · rw [← e.counts.1, ← e.counts.2, a, b]; norm_num [Slab.value]
    · rw [← e.counts.1, ← e.counts.2, a', b']; norm_num [Slab.value]

/-- One value on either side of the test cannot be allowed. -/
theorem strict (pos : 1 ≤ l) (ld : l < d) (test : (d - l + 1) * 2 ^ l < 2 ^ (d - l) + 2 * l) :
    ∃ K L : Set (Space d), TwoLevel K ∧ TwoLevel L ∧
      (vertices K).ncard = (d - l + 1) * 2 ^ l ∧ (d - l + 1) * 2 ^ l < (facets K).ncard ∧
      (facets L).ncard = (d - l + 1) * 2 ^ l ∧ (d - l + 1) * 2 ^ l < (vertices L).ncard ∧
      4 * Slab.value d l < (vertices K).ncard * (facets K).ncard ∧
      4 * Slab.value d l < (vertices L).ncard * (facets L).ncard := by
  obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := models (d := d) (s := d - l + 1) (by omega) (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pos
  obtain ⟨s, rfl⟩ : ∃ s, d = s + 1 + (k + 1) := ⟨d - (k + 1) - 1, by omega⟩
  rw [show s + 1 + (k + 1) - (k + 1) = s + 1 by omega] at *
  rw [show s + 1 + (k + 1) - (s + 1 + 1) = k by omega] at *
  have v : 2 * ((s + 1 + 1) * 2 ^ k) = (s + 1 + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring
  rw [v] at b c'
  have kp : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have f : (s + 1 + 1) * 2 ^ (k + 1) < 2 ^ (s + 1 + 1) + 2 * k := by
    have : 2 ≤ 2 ^ (s + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
    rw [pow_succ 2 (s + 1)]; omega
  have g : 4 * Slab.value (s + 1 + (k + 1)) (k + 1) <
      (s + 1 + 1) * 2 ^ (k + 1) * (2 ^ (s + 1 + 1) + 2 * k) := by
    rw [Slab.value, show s + 1 + (k + 1) - (k + 1) = s + 1 by omega, Nat.add_sub_cancel]
    rw [pow_succ 2 (s + 1), pow_succ 2 s, pow_succ 2 k] at *
    set A := 2 ^ s
    set B := 2 ^ k
    have key : 2 * (s + 1) * (k + 1) < 4 * A + (s + 2) * k := by nlinarith
    have : 0 < B := by omega
    nlinarith
  refine ⟨_, _, a, a', b, by rw [c]; exact f, c', by rw [b']; exact f, by rw [b, c]; exact g, ?_⟩
  rw [b', c']; exact g.trans_eq (Nat.mul_comm _ _)

end SignProjection.Polytope
