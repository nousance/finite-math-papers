module

public import Review.BinaryProductProof.FrontSpan
public import Review.BinaryProductProof.FrontOrders

@[expose] public section

/-! # Sets of zero-one functions with a triangle

The functions of a triangle, with the constant one, are a basis of the space that the functions
span. A cut by one of the functions lowers the dimension by one. The numbers of points and of
functions are at most the numbers of cliques and of stable sets of one graph. If there are more
than half as many points as the dimension allows, there is a triangle. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## Triangular systems -/

theorem triangular_zero {m : ℕ} {D : Fin m → Fin m → ℝ} (low : ∀ i j, j < i → D i j = 0)
    (diag : ∀ i, D i i = 1) {b : Fin m → ℝ} (i : Fin m)
    (h : ∀ k, i ≤ k → ∑ j, b j * D k j = 0) : b i = 0 := by
  induction i using WellFoundedGT.induction with
  | _ i ih =>
    have := h i le_rfl
    rw [Finset.sum_eq_single i] at this
    · simpa [diag] using this
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with g | g
      · rw [low i j g, mul_zero]
      · rw [ih j g fun k hk => h k (g.le.trans hk), zero_mul]
    · simp

/-- The inverse of a triangular matrix with ones on the diagonal. -/
theorem triangular_inverse {m : ℕ} {D : Fin m → Fin m → ℝ} (low : ∀ i j, j < i → D i j = 0)
    (diag : ∀ i, D i i = 1) : ∃ C : Fin m → Fin m → ℝ, (∀ k l, l < k → C k l = 0) ∧
      (∀ k, C k k = 1) ∧
      ∀ b v : Fin m → ℝ, (∀ i, v i = ∑ j, D i j * b j) → ∀ k, b k = ∑ l, C k l * v l := by
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of D
  have tri : M.BlockTriangular id := fun i j h => low i j h
  have det : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    exact Finset.prod_eq_one fun i _ => diag i
  have unit : IsUnit M.det := by rw [det]; exact isUnit_one
  let _ := Matrix.invertibleOfIsUnitDet M unit
  have inv := Matrix.blockTriangular_inv_of_blockTriangular tri
  refine ⟨fun k l => M⁻¹ k l, fun k l h => inv h, fun k => ?_, fun b v h k => ?_⟩
  · have one : (M * M⁻¹) k k = 1 := by rw [Matrix.mul_nonsing_inv M unit, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at one
    · rwa [show M k k = 1 from diag k, one_mul] at one
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with g | g
      · rw [show M k j = 0 from low k j g, zero_mul]
      · rw [inv g, mul_zero]
    · simp
  · have hv : v = M.mulVec b := funext h
    have : M⁻¹.mulVec v = b := by
      rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M unit, Matrix.one_mulVec]
    exact (congrFun this k).symm

section Config
variable {m : ℕ} {X : Type} {Φ : Set (X → ℝ)}

/-! ## The basis -/

theorem Config.one (c : Config m Φ) : (1 : X → ℝ) ∈ Φ := by simpa using c.compl 0 c.zero

theorem Config.mul_self (c : Config m Φ) {φ : X → ℝ} (h : φ ∈ Φ) : φ * φ = φ := by
  funext x; rcases c.bin φ h x with e | e <;> simp [e]

theorem Config.finite [Finite X] (c : Config m Φ) : Φ.Finite := by
  refine (Set.Finite.pi (t := fun _ : X => ({0, 1} : Set ℝ)) fun _ => toFinite _).subset ?_
  intro φ h x _
  exact c.bin φ h x

theorem flag_independent {φ : Fin m → X → ℝ} (f : Flag Φ φ) :
    LinearIndependent ℝ (Fin.cons 1 φ : Fin (m+1) → X → ℝ) := by
  obtain ⟨-, p, q, hp, low, diag⟩ := f
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have value : ∀ x, g 0 + ∑ i : Fin m, g i.succ * φ i x = 0 := by
    intro x
    have := congrFun hg x
    simpa [Fin.sum_univ_succ, Finset.sum_apply] using this
  have g0 : g 0 = 0 := by simpa [hp] using value p
  refine fun i => Fin.cases g0 (fun i => ?_) i
  refine triangular_zero (D := fun i j => φ j (q i)) low diag (b := fun j => g j.succ) i
    fun k _ => ?_
  simpa [g0] using value (q k)

/-- The functions of a triangle, with one, are a basis of the span. -/
theorem Config.basis [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) :
    LinearIndependent ℝ (Fin.cons 1 φ : Fin (m+1) → X → ℝ) ∧
      Submodule.span ℝ (insert 1 (range φ)) = Submodule.span ℝ Φ := by
  refine ⟨flag_independent f, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · refine Submodule.span_mono (insert_subset c.one ?_)
    rintro _ ⟨i, rfl⟩
    exact f.1 i
  · have := finrank_span_eq_card (flag_independent f)
    rw [Fin.range_cons, Fintype.card_fin] at this
    rw [this]; exact c.rank

/-- Every combination in the basis of a triangle. -/
theorem Config.expand [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ)
    {g : X → ℝ} (hg : g ∈ Submodule.span ℝ Φ) :
    ∃ (a : ℝ) (b : Fin m → ℝ), ∀ x, g x = a + ∑ j, b j * φ j x := by
  rw [← (c.basis f).2, Submodule.mem_span_insert] at hg
  obtain ⟨a, h, hh, rfl⟩ := hg
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hh
  exact ⟨a, b, fun x => by simp [Finset.sum_apply]⟩

/-- A combination that vanishes where the first function does is a multiple of it. -/
theorem Config.kernel [Fintype X] {Φ : Set (X → ℝ)} (c : Config (m+1) Φ)
    {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ)
    {g : X → ℝ} (hg : g ∈ Submodule.span ℝ Φ) (zero : ∀ x, φ 0 x = 0 → g x = 0) :
    ∃ t : ℝ, g = t • φ 0 := by
  obtain ⟨a, b, h⟩ := c.expand f hg
  obtain ⟨-, p, q, hp, low, diag⟩ := f
  have a0 : a = 0 := by
    have := h p
    rw [zero p (hp 0)] at this
    simpa [hp] using this.symm
  have b0 : ∀ i : Fin m, b i.succ = 0 := fun i => by
    refine triangular_zero (D := fun i j => φ j (q i)) low diag (b := b) i.succ fun k hk => ?_
    have := h (q k)
    rw [zero (q k) (low k 0 (lt_of_lt_of_le (Fin.succ_pos i) hk)), a0, zero_add] at this
    exact this.symm
  refine ⟨b 0, funext fun x => ?_⟩
  simp [h, a0, b0, Fin.sum_univ_succ]

/-- The functions separate the points already on a triangle. -/
theorem Config.flag_sep [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ)
    {x x' : X} (h : ∀ i, φ i x = φ i x') : x = x' := by
  refine c.sep x x' fun g hg => ?_
  obtain ⟨a, b, e⟩ := c.expand f (Submodule.subset_span hg)
  simp [e, h]

/-! ## Cuts -/

theorem trace_span (Φ : Set (X → ℝ)) (S : Set X) : Submodule.span ℝ (trace Φ S) =
    (Submodule.span ℝ Φ).map (LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)) := by
  rw [Submodule.map_span]; rfl

/-- The restriction to a set where some function vanishes lowers the dimension. -/
theorem trace_rank [Finite X] {φ : X → ℝ} (h : φ ∈ Submodule.span ℝ Φ) (ne : φ ≠ 0) {S : Set X}
    (zero : ∀ x ∈ S, φ x = 0) :
    finrank ℝ (Submodule.span ℝ (trace Φ S)) + 1 ≤ finrank ℝ (Submodule.span ℝ Φ) := by
  let V := Submodule.span ℝ Φ
  let R : V →ₗ[ℝ] (S → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)).domRestrict V
  have range : LinearMap.range R = Submodule.span ℝ (trace Φ S) := by
    rw [trace_span, LinearMap.range_domRestrict]
  let v : V := ⟨φ, h⟩
  have hv : v ∈ LinearMap.ker R := funext fun x : S => zero x x.property
  have ker : LinearMap.ker R ≠ ⊥ := by
    intro e
    rw [e, Submodule.mem_bot] at hv
    exact ne (congrArg Subtype.val hv)
  have pos := Submodule.one_le_finrank_iff.2 ker
  have sum := LinearMap.finrank_range_add_finrank_ker R
  rw [range] at sum
  change _ ≤ finrank ℝ V
  rw [← sum]
  exact Nat.add_le_add_left pos _

/-- The cut by a function that is not zero lowers the dimension. -/
theorem Config.cut [Fintype X] {Φ : Set (X → ℝ)} (c : Config (m+1) Φ) {φ : X → ℝ} (h : φ ∈ Φ)
    (ne : φ ≠ 0) : Config m (trace Φ {x | φ x = 0}) where
  bin := by rintro _ ⟨g, hg, rfl⟩ x; exact c.bin g hg _
  compl := by rintro _ ⟨g, hg, rfl⟩; exact ⟨1 - g, c.compl g hg, rfl⟩
  zero := ⟨0, c.zero, rfl⟩
  sep x x' h := Subtype.ext (c.sep _ _ fun g hg => h _ ⟨g, hg, rfl⟩)
  rank := by
    have := trace_rank (Submodule.subset_span h) ne (S := {x | φ x = 0}) fun x hx => hx
    have := c.rank
    omega

theorem Flag.cut {Φ : Set (X → ℝ)} {φ : Fin (m+1) → X → ℝ} (f : Flag Φ φ) :
    Flag (trace Φ {x | φ 0 x = 0}) (fun i x => φ i.succ x.val) := by
  obtain ⟨mem, p, q, hp, low, diag⟩ := f
  exact ⟨fun i => ⟨_, mem i.succ, rfl⟩, ⟨p, hp 0⟩,
    fun i => ⟨q i.succ, low _ _ (Fin.succ_pos i)⟩, fun i => hp _,
    fun i j h => low _ _ (Fin.succ_lt_succ_iff.2 h), fun i => diag _⟩

/-- A triangle on the points where a function vanishes gives one that begins with it. -/
theorem Flag.lift {φ : X → ℝ} (h : φ ∈ Φ) {q : X} (hq : φ q = 1)
    {ψ : Fin m → {x | φ x = 0} → ℝ} (f : Flag (trace Φ {x | φ x = 0}) ψ) :
    ∃ φ' : Fin m → X → ℝ, Flag Φ (Fin.cons φ φ' : Fin (m+1) → X → ℝ) ∧
      ∀ i x, φ' i x.val = ψ i x := by
  obtain ⟨mem, p, r, hp, low, diag⟩ := f
  choose φ' mem' eq using mem
  have eq' : ∀ i x, φ' i x.val = ψ i x := fun i x => congrFun (eq i) x
  refine ⟨φ', ⟨fun i => ?_, p.val, Fin.cons q fun i => (r i).val, fun i => ?_, fun i j => ?_,
    fun i => ?_⟩, eq'⟩
  · refine Fin.cases h (fun i => ?_) i
    exact mem' i
  · refine Fin.cases p.property (fun i => ?_) i
    simp [eq', hp]
  · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero j)) (fun i => ?_) i
    refine Fin.cases (fun _ => (r i).property) (fun j h => ?_) j
    simp [eq', low i j (Fin.succ_lt_succ_iff.1 h)]
  · refine Fin.cases hq (fun i => ?_) i
    simp [eq', diag]

/-! ## The two sizes -/

/-- Half of the functions vanish at a given point. -/
theorem Config.half [Finite X] (c : Config m Φ) (p : X) :
    Φ.ncard = 2 * {φ : X → ℝ | φ ∈ Φ ∧ φ p = 0}.ncard := by
  let Y := {φ : X → ℝ | φ ∈ Φ ∧ φ p = 0}
  have fin : Y.Finite := c.finite.subset fun φ h => h.1
  have eq : Φ = Y ∪ (fun φ => 1 - φ) '' Y := by
    ext φ
    constructor
    · intro h
      rcases c.bin φ h p with e | e
      · exact .inl ⟨h, e⟩
      · exact .inr ⟨1 - φ, ⟨c.compl φ h, by simp [e]⟩, by simp⟩
    · rintro (h | ⟨φ, h, rfl⟩)
      · exact h.1
      · exact c.compl φ h.1
  have disj : Disjoint Y ((fun φ => 1 - φ) '' Y) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨φ, h', rfl⟩
    have := h.2
    simp [h'.2] at this
  have inj : InjOn (fun φ : X → ℝ => 1 - φ) Y := fun φ _ ψ _ h => sub_right_injective h
  change Φ.ncard = 2 * Y.ncard
  rw [eq, ncard_union_eq disj fin (fin.image _), inj.ncard_image]
  ring

/-- The functions that vanish at the point of a triangle in terms of their values at the other
points of the triangle. -/
theorem Config.coordinates [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ}
    (mem : ∀ i, φ i ∈ Φ) {p : X} {q : Fin m → X} (hp : ∀ i, φ i p = 0)
    (low : ∀ i j, j < i → φ j (q i) = 0) (diag : ∀ i, φ i (q i) = 1) :
    ∃ C : Fin m → Fin m → ℝ, (∀ k l, l < k → C k l = 0) ∧ (∀ k, C k k = 1) ∧
      ∀ ψ ∈ Submodule.span ℝ Φ, ψ p = 0 → ∀ x, ψ x = ∑ k, ∑ l, C k l * φ k x * ψ (q l) := by
  obtain ⟨C, upper, one, inv⟩ := triangular_inverse (D := fun i j => φ j (q i)) low diag
  refine ⟨C, upper, one, fun ψ h zero x => ?_⟩
  obtain ⟨a, b, e⟩ := c.expand ⟨mem, p, q, hp, low, diag⟩ h
  have a0 : a = 0 := by simpa [zero, hp] using (e p).symm
  have e' : ∀ x, ψ x = ∑ j, φ j x * b j := fun x => by
    rw [e, a0, zero_add]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inv b (fun i => ψ (q i)) (fun i => e' (q i)) k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem cl_le {V : Type} [Fintype V] {G H : SimpleGraph V} (S : Finset V)
    (le : ∀ v w, G.Adj v w → H.Adj v w) : cl G S ≤ cl H S := by
  refine Finset.card_le_card fun K hK => ?_
  rw [Finset.mem_filter] at hK ⊢
  exact ⟨hK.1, fun v hv w hw ne => le v w (hK.2 hv hw ne)⟩

/-- Lemma 10 for a configuration. -/
theorem Config.sizes [Fintype X] (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ)
    {w : Fin m → ℤ} (hw : Weight w) : Fintype.card X ≤ cl (graph w φ) Finset.univ ∧
      Φ.ncard ≤ 2 * cl (graph w φ)ᶜ Finset.univ := by
  have sep := fun x x' => c.flag_sep f (x := x) (x' := x')
  have binp : ∀ i, φ i * φ i = φ i := fun i => c.mul_self (f.1 i)
  refine ⟨card_le binp sep (N := Finset.univ) (fun i h => absurd (Finset.mem_univ i) h)
    fun i _ j _ h => h, ?_⟩
  obtain ⟨mem, p, q, hp, low, diag⟩ := f
  obtain ⟨C, upper, one, eval⟩ := c.coordinates mem hp low diag
  rw [c.half p]
  let Y := {φ : X → ℝ | φ ∈ Φ ∧ φ p = 0}
  have fin : Y.Finite := c.finite.subset fun φ h => h.1
  let _ : Fintype Y := fin.fintype
  let e : Fin m → Y → ℝ := fun i ψ => ψ.val (q i)
  have bine : ∀ i, e i * e i = e i := fun i => funext fun ψ =>
    congrFun (c.mul_self ψ.property.1) (q i)
  have eval' : ∀ x (ψ : Y), ψ.val x = ∑ k, ∑ l, C k l * φ k x * e l ψ := fun x ψ =>
    eval ψ.val (Submodule.subset_span ψ.property.1) ψ.property.2 x
  have sepe : ∀ ψ ψ' : Y, (∀ i, e i ψ = e i ψ') → ψ = ψ' := fun ψ ψ' h =>
    Subtype.ext (funext fun x => by rw [eval', eval']; simp only [h])
  have disj := two_orders (M := fun x (ψ : Y) => ψ.val x)
    (fun x ψ => congrFun (c.mul_self ψ.property.1) x) binp bine upper one eval' hw
  have card : Fintype.card Y ≤ cl (graph (-w) e) Finset.univ :=
    card_le bine sepe (N := Finset.univ) (fun i h => absurd (Finset.mem_univ i) h)
      fun i _ j _ h => h
  have le : cl (graph (-w) e) Finset.univ ≤ cl (graph w φ)ᶜ Finset.univ :=
    cl_le _ fun i j h => ⟨h.1, fun h' => disj i j ⟨h', h⟩⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left 2 (card.trans le)

/-! ## Many points -/

/-- Proposition 14: many points give a triangle at some point. -/
theorem Config.large [Fintype X] (c : Config m Φ) (h : 2^m < 2 * Fintype.card X) :
    ∃ φ : Fin m → X → ℝ, Flag Φ φ := by
  induction m generalizing X with
  | zero =>
    have : 0 < Fintype.card X := by omega
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 this
    exact ⟨fun i => i.elim0, fun i => i.elim0, p, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    have two : 1 < Fintype.card X := by
      have : 0 < 2^m := by positivity
      rw [pow_succ] at h; omega
    obtain ⟨x, x', ne⟩ := Fintype.one_lt_card_iff.1 two
    obtain ⟨φ, hφ, hx⟩ : ∃ φ ∈ Φ, φ x ≠ φ x' := by
      by_contra g
      push Not at g
      exact ne (c.sep x x' g)
    have split : ∀ ψ : X → ℝ, Fintype.card X = Fintype.card {x | ψ x = 0} +
        Fintype.card {x | ¬ ψ x = 0} := fun ψ => by
      have := Fintype.card_subtype_compl fun x => ψ x = 0
      have := Fintype.card_subtype_le fun x => ψ x = 0
      change _ = Fintype.card {x // ψ x = 0} + Fintype.card {x // ¬ ψ x = 0}
      omega
    -- a function that is not constant and vanishes on half of the points
    obtain ⟨ψ, hψ, ⟨q, hq⟩, half⟩ : ∃ ψ ∈ Φ, (∃ q, ψ q = 1) ∧
        Fintype.card X ≤ 2 * Fintype.card {x | ψ x = 0} := by
      have value : (∃ q, φ q = 1) ∧ ∃ q, φ q = 0 := by
        rcases c.bin φ hφ x with a | a <;> rcases c.bin φ hφ x' with b | b
        · exact absurd (a.trans b.symm) hx
        · exact ⟨⟨x', b⟩, ⟨x, a⟩⟩
        · exact ⟨⟨x, a⟩, ⟨x', b⟩⟩
        · exact absurd (a.trans b.symm) hx
      rcases le_total (Fintype.card {x | ¬ φ x = 0}) (Fintype.card {x | φ x = 0}) with g | g
      · exact ⟨φ, hφ, value.1, by rw [split φ]; omega⟩
      · refine ⟨1 - φ, c.compl φ hφ, ?_, ?_⟩
        · obtain ⟨q, hq⟩ := value.2
          exact ⟨q, by simp [hq]⟩
        · have : Fintype.card {x | (1 - φ) x = 0} = Fintype.card {x | ¬ φ x = 0} := by
            refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
            rcases c.bin φ hφ y with e | e <;> simp [e]
          rw [this, split φ]; omega
    have ne0 : ψ ≠ 0 := fun e => by simp [e] at hq
    obtain ⟨χ, hχ⟩ := ih (c.cut hψ ne0) (by rw [pow_succ] at h; omega)
    obtain ⟨φ', f, -⟩ := Flag.lift hψ hq hχ
    exact ⟨_, f⟩

end Config

/-! ## From pairs of sets to configurations -/

section Pair
variable {m : ℕ} {A B : Set (Fin m → ℝ)}

/-- Vectors with the same products with a spanning set are equal. -/
theorem dot_ext (span : Submodule.span ℝ B = ⊤) {x x' : Fin m → ℝ}
    (h : ∀ y ∈ B, x ⬝ᵥ y = x' ⬝ᵥ y) : x = x' := by
  have all : ∀ y, x ⬝ᵥ y = x' ⬝ᵥ y := fun y => by
    have hy : y ∈ Submodule.span ℝ B := span ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y y' _ _ h h' => rw [dotProduct_add, dotProduct_add, h, h']
    | smul t y _ h => rw [dotProduct_smul, dotProduct_smul, h]
  funext i
  simpa using all (Pi.single i 1)

theorem pair_config (_zA : 0 ∈ A) (zB : 0 ∈ B)
    (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) (spanB : Submodule.span ℝ B = ⊤) :
    Config m (ofPair A B) where
  bin := by
    rintro _ ⟨y, hy, rfl | rfl⟩ x
    · exact bin x x.property y hy
    · rcases bin x x.property y hy with e | e <;> simp [e]
  compl := by
    rintro _ ⟨y, hy, rfl | rfl⟩
    · exact ⟨y, hy, .inr rfl⟩
    · exact ⟨y, hy, .inl (funext fun x => by simp)⟩
  zero := ⟨0, zB, .inl (funext fun x => by simp)⟩
  sep x x' h := Subtype.ext (dot_ext spanB fun y hy => h _ ⟨y, hy, .inl rfl⟩)
  rank := by
    let b : Fin (m+1) → A → ℝ := Fin.cons 1 fun i x => x.val i
    have one : (1 : A → ℝ) ∈ Submodule.span ℝ (range b) := Submodule.subset_span ⟨0, rfl⟩
    have le : Submodule.span ℝ (ofPair A B) ≤ Submodule.span ℝ (range b) := by
      have mem : ∀ y, (fun x : A => x.val ⬝ᵥ y) ∈ Submodule.span ℝ (range b) := fun y => by
        have : (fun x : A => x.val ⬝ᵥ y) = ∑ i, y i • b (Fin.succ i) := by
          funext x; simp [dotProduct, b, Finset.sum_apply, mul_comm]
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i.succ, rfl⟩)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, -, rfl | rfl⟩
      · exact mem y
      · exact Submodule.sub_mem _ one (mem y)
    have fin : FiniteDimensional ℝ (Submodule.span ℝ (range b)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range b)
    refine (Submodule.finrank_mono le).trans ?_
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) b

theorem pair_ncard (zA : 0 ∈ A) (fin : B.Finite)
    (_bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) (spanA : Submodule.span ℝ A = ⊤) :
    (ofPair A B).ncard = 2 * B.ncard := by
  let f : (Fin m → ℝ) → A → ℝ := fun y x => x.val ⬝ᵥ y
  have inj : Function.Injective f := fun y y' h => dot_ext spanA fun x hx => by
    have := congrFun h ⟨x, hx⟩
    simp only [f] at this
    rw [dotProduct_comm y, dotProduct_comm y', this]
  have inj' : Function.Injective fun y => 1 - f y := fun y y' h => inj (sub_right_injective h)
  have eq : ofPair A B = f '' B ∪ (fun y => 1 - f y) '' B := by
    ext g
    constructor
    · rintro ⟨y, hy, rfl | rfl⟩
      · exact .inl ⟨y, hy, rfl⟩
      · exact .inr ⟨y, hy, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨y, hy, .inl rfl⟩
      · exact ⟨y, hy, .inr rfl⟩
  have disj : Disjoint (f '' B) ((fun y => 1 - f y) '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
    have := congrFun h ⟨0, zA⟩
    simp [f] at this
  rw [eq, ncard_union_eq disj (fin.image _) (fin.image _), ncard_image_of_injective _ inj,
    ncard_image_of_injective _ inj']
  ring

/-- A triangle gives a flag, and both sets span. -/
theorem pair_flag (zA : 0 ∈ A) {x y : Fin m → Fin m → ℝ} (hx : ∀ i, x i ∈ A) (hy : ∀ j, y j ∈ B)
    (low : ∀ i j, j < i → x i ⬝ᵥ y j = 0) (diag : ∀ i, x i ⬝ᵥ y i = 1) :
    Flag (ofPair A B) (fun j (p : A) => p.val ⬝ᵥ y j) ∧
      Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ := by
  refine ⟨⟨fun j => ⟨y j, hy j, .inl rfl⟩, ⟨0, zA⟩, fun i => ⟨x i, hx i⟩, fun i => by simp,
    low, diag⟩, ?_⟩
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => x i ⬝ᵥ y j
  have det : M.det ≠ 0 := by
    have tri : M.BlockTriangular id := fun i j h => low i j h
    rw [Matrix.det_of_isUpperTriangular tri]
    exact (Finset.prod_eq_one fun i _ => diag i).trans_ne one_ne_zero
  have indx : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero det (funext fun j => ?_))
    have := congrArg (fun v => v ⬝ᵥ y j) hg
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at this
    exact this
  have indy : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero det (funext fun i => ?_))
    have := congrArg (fun v => x i ⬝ᵥ v) hg
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at this
    change ∑ j, x i ⬝ᵥ y j * g j = 0
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm (x i ⬝ᵥ y j) (g j)
  have card : Fintype.card (Fin m) = finrank ℝ (Fin m → ℝ) := by simp
  constructor
  · rw [eq_top_iff, ← indx.span_eq_top_of_card_eq_finrank' card]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hx i)
  · rw [eq_top_iff, ← indy.span_eq_top_of_card_eq_finrank' card]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hy i)
end Pair

end SignProjection.Front
