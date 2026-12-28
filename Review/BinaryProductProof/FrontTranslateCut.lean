module

public import Review.BinaryProductProof.FrontTranslate
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! # The first cut of a pair of sets of vectors

Lemmas 15 to 17 of the paper, and the second part of Lemma 18, in the words of the statement
file. The points in the hyperplane have coordinates there. This is only another name of the
points where the first function vanishes, so the results for sets of functions apply. -/

noncomputable section
namespace SignProjection.Front.Translate

open Set Module
open scoped Classical

/-! ## The definitions of the statement file -/

section Definitions
variable {m : ℕ}

def Coordinates (e : Space m →ₗ[ℝ] Space (m+1)) (y : Space (m+1)) : Prop :=
  Function.Injective e ∧ range e = {x | x ⬝ᵥ y = 0}

def points (e : Space m →ₗ[ℝ] Space (m+1)) (A : Set (Space (m+1))) : Set (Space m) :=
  {x | e x ∈ A}

def form (e : Space m →ₗ[ℝ] Space (m+1)) (y : Space (m+1)) : Space m :=
  fun j => e (Pi.single j 1) ⬝ᵥ y

def forms (e : Space m →ₗ[ℝ] Space (m+1)) (B : Set (Space (m+1))) : Set (Space m) :=
  form e '' B

def tail (e : Space m →ₗ[ℝ] Space (m+1)) (y : Fin (m+1) → Space (m+1)) : Fin m → Space m :=
  fun l => form e (y l.succ)

def rest (A : Set (Space m)) (y : Space m) : Set (Space m) := {x ∈ A | x ⬝ᵥ y ≠ 0}

def doubles (e : Space m →ₗ[ℝ] Space (m+1)) (B : Set (Space (m+1))) : Set (Space m) :=
  {z | ∃ y ∈ B, ∃ y' ∈ B, y ≠ y' ∧ form e y = z ∧ form e y' = z}

def directions (A : Set (Space (m+1))) (y : Fin (m+1) → Space (m+1)) : Set (Fin m) :=
  {l | (fun v : vectorSpan ℝ (rest A (y 0)) => v.val ⬝ᵥ y l.succ) ∉ Submodule.span ℝ
    {f | ∃ j < l, f = fun v : vectorSpan ℝ (rest A (y 0)) => v.val ⬝ᵥ y j.succ}}
end Definitions

/-! ## The smaller pair -/

section Cut
variable {m : ℕ} {A B : Set (Space (m+1))} {x y : Fin (m+1) → Space (m+1)}
  {e : Space m →ₗ[ℝ] Space (m+1)}

theorem form_spec (e : Space m →ₗ[ℝ] Space (m+1)) (y : Space (m+1)) (x : Space m) :
    x ⬝ᵥ form e y = e x ⬝ᵥ y := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : Space m) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have : e x = ∑ j, x j • e (Pi.single j 1) := by
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul]
  rw [this, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]; rfl

/-- Vectors that give the same form differ by a multiple of `y`. -/
theorem form_eq {y₀ : Space (m+1)} (he : Coordinates e y₀) (ne : y₀ ≠ 0) {y y' : Space (m+1)}
    (h : form e y = form e y') : ∃ t : ℝ, y = y' + t • y₀ := by
  have zero : ∀ v : Space (m+1), v ⬝ᵥ y₀ = 0 → v ⬝ᵥ (y - y') = 0 := by
    intro v hv
    obtain ⟨w, rfl⟩ : v ∈ range e := he.2 ▸ hv
    rw [dotProduct_sub, ← form_spec, ← form_spec, h, sub_self]
  have pos : y₀ ⬝ᵥ y₀ ≠ 0 := fun h => ne (dotProduct_self_eq_zero.1 h)
  let t := (y - y') ⬝ᵥ y₀ / (y₀ ⬝ᵥ y₀)
  let v := (y - y') - t • y₀
  have hv : v ⬝ᵥ y₀ = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ pos, sub_self]
  have : v ⬝ᵥ v = 0 := by
    change v ⬝ᵥ ((y - y') - t • y₀) = 0
    rw [dotProduct_sub, zero v hv, dotProduct_smul, hv, smul_zero, sub_zero]
  refine ⟨t, ?_⟩
  have := dotProduct_self_eq_zero.1 this
  rw [sub_eq_zero] at this
  rw [← this, add_sub_cancel]

theorem first_cut (pair : BinaryPair A B) (tri : Triangle A B x y) (he : Coordinates e (y 0)) :
    BinaryPair (points e A) (forms e B) ∧
    (∃ x', (∀ i, e (x' i) = x i.succ) ∧ Triangle (points e A) (forms e B) x' (tail e y)) ∧
    A.ncard = (points e A).ncard + (rest A (y 0)).ncard ∧
    B.ncard = (forms e B).ncard + (doubles e B).ncard := by
  obtain ⟨fA, fB, zA, zB, bin⟩ := pair
  obtain ⟨hx, hy, low, diag⟩ := tri
  refine ⟨⟨fA.preimage he.1.injOn, fB.image _, ?_, ⟨0, zB, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · change e 0 ∈ A
    rw [map_zero]; exact zA
  · funext j; exact dotProduct_zero _
  · rintro v hv _ ⟨z, hz, rfl⟩
    rw [form_spec]; exact bin _ hv _ hz
  · have ex : ∀ i : Fin m, ∃ v, e v = x i.succ := fun i => by
      change x i.succ ∈ range e
      rw [he.2]; exact low _ _ (Fin.succ_pos i)
    choose x' hx' using ex
    refine ⟨x', hx', fun i => ?_, fun j => ⟨_, hy _, rfl⟩, fun i j h => ?_, fun i => ?_⟩
    · change e (x' i) ∈ A
      rw [hx']; exact hx _
    · rw [tail, form_spec, hx']; exact low _ _ (Fin.succ_lt_succ_iff.2 h)
    · rw [tail, form_spec, hx']; exact diag _
  · have eq : A = e '' points e A ∪ rest A (y 0) := by
      ext v
      constructor
      · intro hv
        by_cases h : v ⬝ᵥ y 0 = 0
        · obtain ⟨w, rfl⟩ : v ∈ range e := he.2 ▸ h
          exact .inl ⟨w, hv, rfl⟩
        · exact .inr ⟨hv, h⟩
      · rintro (⟨w, hw, rfl⟩ | h)
        · exact hw
        · exact h.1
    have disj : Disjoint (e '' points e A) (rest A (y 0)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, -, rfl⟩ h
      have : e w ∈ {x | x ⬝ᵥ y 0 = 0} := he.2 ▸ mem_range_self w
      exact h.2 this
    conv_lhs => rw [eq]
    rw [ncard_union_eq disj ((fA.preimage he.1.injOn).image _) (fA.subset (sep_subset _ _)),
      ncard_image_of_injective _ he.1]
  · -- the two halves of `B`, by the value at the first point
    let H : ℝ → Set (Space (m+1)) := fun t => {z ∈ B | x 0 ⬝ᵥ z = t}
    have ne : y 0 ≠ 0 := fun h => by
      have := diag 0; rw [h, dotProduct_zero] at this; exact zero_ne_one this
    have step : ∀ {z z'}, form e z = form e z' → x 0 ⬝ᵥ z = x 0 ⬝ᵥ z' → z = z' := by
      intro z z' h h'
      obtain ⟨t, rfl⟩ := form_eq he ne h
      rw [dotProduct_add, dotProduct_smul, diag, smul_eq_mul, mul_one, add_eq_left] at h'
      rw [h', zero_smul, add_zero]
    have inj : ∀ t, InjOn (form e) (H t) := fun t z hz z' hz' h => step h (hz.2.trans hz'.2.symm)
    have fin : ∀ t, (H t).Finite := fun t => fB.subset (sep_subset _ _)
    have eqB : B = H 0 ∪ H 1 := by
      ext z
      exact ⟨fun h => (bin _ (hx 0) z h).imp (fun e => ⟨h, e⟩) fun e => ⟨h, e⟩,
        fun h => h.elim (fun h => h.1) fun h => h.1⟩
    have disj : Disjoint (H 0) (H 1) := by
      rw [Set.disjoint_left]; rintro z ⟨-, h⟩ ⟨-, h'⟩
      exact zero_ne_one (h.symm.trans h')
    have eqD : doubles e B = form e '' H 0 ∩ form e '' H 1 := by
      ext z
      constructor
      · rintro ⟨u, hu, u', hu', ne', rfl, h⟩
        rcases bin _ (hx 0) u hu with a | a <;> rcases bin _ (hx 0) u' hu' with b | b
        · exact absurd (step h.symm (a.trans b.symm)) ne'
        · exact ⟨⟨u, ⟨hu, a⟩, rfl⟩, ⟨u', ⟨hu', b⟩, h⟩⟩
        · exact ⟨⟨u', ⟨hu', b⟩, h⟩, ⟨u, ⟨hu, a⟩, rfl⟩⟩
        · exact absurd (step h.symm (a.trans b.symm)) ne'
      · rintro ⟨⟨u, hu, rfl⟩, ⟨u', hu', h⟩⟩
        refine ⟨u, hu.1, u', hu'.1, ?_, rfl, h⟩
        rintro rfl
        exact zero_ne_one (hu.2.symm.trans hu'.2)
    have eqF : forms e B = form e '' H 0 ∪ form e '' H 1 := by
      rw [← image_union, ← eqB]; rfl
    rw [eqD, eqF, ncard_union_add_ncard_inter _ _ ((fin 0).image _) ((fin 1).image _),
      (inj 0).ncard_image, (inj 1).ncard_image, ← ncard_union_eq disj (fin 0) (fin 1), ← eqB]

/-! ## The smaller pair as a set of functions -/

/-- The points of the smaller pair are those where the first function vanishes. -/
def cutPoints (he : Coordinates e (y 0)) (A : Set (Space (m+1))) :
    points e A ≃ {x : A | xi A y 0 x = 0} :=
  Equiv.ofBijective (fun v => ⟨⟨e v.val, v.property⟩, by
      have : e v.val ∈ {x | x ⬝ᵥ y 0 = 0} := he.2 ▸ mem_range_self v.val
      exact this⟩) (by
    refine ⟨fun v w h => Subtype.ext (he.1 ?_), ?_⟩
    · exact congrArg (fun z => z.val.val) h
    · rintro ⟨⟨z, hz⟩, h⟩
      obtain ⟨w, rfl⟩ : z ∈ range e := he.2 ▸ h
      exact ⟨⟨w, hz⟩, rfl⟩)

theorem cutPoints_val (he : Coordinates e (y 0)) (v : points e A) :
    (cutPoints he A v).val.val = e v.val := rfl

theorem ofPair_cut (he : Coordinates e (y 0)) : ofPair (points e A) (forms e B) =
    pull (cutPoints he A) (trace (ofPair A B) {x | xi A y 0 x = 0}) := by
  ext f
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl | rfl⟩
    · exact ⟨_, ⟨_, ⟨z, hz, .inl rfl⟩, rfl⟩, funext fun v => (form_spec e z v.val).symm⟩
    · exact ⟨_, ⟨_, ⟨z, hz, .inr rfl⟩, rfl⟩, funext fun v => by
        simp only [cutPoints_val, form_spec]⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl | rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨z, hz, rfl⟩, .inl (funext fun v => (form_spec e z v.val).symm)⟩
    · exact ⟨_, ⟨z, hz, rfl⟩, .inr (funext fun v => by
        simp only [cutPoints_val, form_spec])⟩

theorem xi_cut (he : Coordinates e (y 0)) : xi (points e A) (tail e y) =
    fun i v => xi A y i.succ (cutPoints he A v).val :=
  funext fun i => funext fun v => form_spec e (y i.succ) v.val

theorem lexGraph_cut (he : Coordinates e (y 0)) : lexGraph (points e A) (tail e y) =
    Front.graph (lex m) fun i (x : {x : A | xi A y 0 x = 0}) => xi A y i.succ x.val := by
  rw [lexGraph_eq, xi_cut he]
  exact graph_equiv (cutPoints he A) (lex m)
    fun i (x : {x : A | xi A y 0 x = 0}) => xi A y i.succ x.val

/-! ## The directions -/

theorem span_coeff {Z : Type} (g : Fin m → Z → ℝ) (f : Z → ℝ) (l : Fin m) :
    f ∈ Submodule.span ℝ {h | ∃ j < l, h = g j} ↔
      ∃ a : Fin m → ℝ, ∀ z, ∑ j ∈ Finset.Iio l, a j * g j z = f z := by
  have : {h | ∃ j < l, h = g j} = g '' (Finset.Iio l : Finset (Fin m)) := by
    ext h; simp [eq_comm]
  rw [this, Submodule.mem_span_image_finset_iff_exists_fun']
  refine exists_congr fun a => ?_
  rw [funext_iff]
  simp [Finset.sum_apply]

/-- A vector is zero on all differences if and only if it is constant on the set. -/
theorem vectorSpan_zero {n : ℕ} (R : Set (Space n)) (u : Space n) :
    (∀ v ∈ vectorSpan ℝ R, v ⬝ᵥ u = 0) ↔ ∃ c : ℝ, ∀ r ∈ R, r ⬝ᵥ u = c := by
  constructor
  · intro h
    rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, h₀⟩
    · exact ⟨0, fun r hr => hr.elim⟩
    · refine ⟨r₀ ⬝ᵥ u, fun r hr => ?_⟩
      have := h _ (vsub_mem_vectorSpan ℝ hr h₀)
      rwa [vsub_eq_sub, sub_dotProduct, sub_eq_zero] at this
  · rintro ⟨c, h⟩ v hv
    rw [vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r, hr, r', hr', rfl⟩ := Set.mem_vsub.1 hv
      rw [vsub_eq_sub, sub_dotProduct, h r hr, h r' hr', sub_self]
    | zero => exact zero_dotProduct u
    | add v w _ _ hv hw => rw [add_dotProduct, hv, hw, add_zero]
    | smul t v _ hv => rw [smul_dotProduct, hv, smul_zero]

theorem mem_rest (pair : BinaryPair A B) (hy : y 0 ∈ B) {z : Space (m+1)} :
    z ∈ rest A (y 0) ↔ z ∈ A ∧ z ⬝ᵥ y 0 = 1 := by
  refine and_congr_right fun h => ⟨(pair.2.2.2.2 z h _ hy).resolve_left, fun e => ?_⟩
  rw [e]; exact one_ne_zero

/-- The set `N` of the paper is that of the functions. -/
theorem directions_iff [Fintype A] (pair : BinaryPair A B) (hy : y 0 ∈ B) (l : Fin m) :
    l ∈ directions A y ↔ l ∈ Front.directions (xi A y) := by
  let u : (Fin m → ℝ) → Space (m+1) := fun a =>
    ∑ j ∈ Finset.Iio l, a j • y j.succ - y l.succ
  have hu : ∀ a z, z ⬝ᵥ u a = ∑ j ∈ Finset.Iio l, a j * (z ⬝ᵥ y j.succ) - z ⬝ᵥ y l.succ := by
    intro a z
    simp only [u, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [Front.directions, Finset.mem_filter, and_iff_right (Finset.mem_univ l), directions,
    mem_ofPred_eq, not_iff_not, singleton_union, Submodule.mem_span_insert,
    span_coeff fun j (v : vectorSpan ℝ (rest A (y 0))) => v.val ⬝ᵥ y j.succ]
  have left : (∃ a : Fin m → ℝ, ∀ v : vectorSpan ℝ (rest A (y 0)),
      ∑ j ∈ Finset.Iio l, a j * (v.val ⬝ᵥ y j.succ) = v.val ⬝ᵥ y l.succ) ↔
      ∃ (a : Fin m → ℝ) (c : ℝ), ∀ r ∈ rest A (y 0), r ⬝ᵥ u a = c := by
    refine exists_congr fun a => ?_
    rw [← vectorSpan_zero]
    refine ⟨fun h v hv => by rw [hu, h ⟨v, hv⟩, sub_self], fun h v => ?_⟩
    have := h v.val v.property
    rwa [hu, sub_eq_zero] at this
  rw [left]
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨-c, fun x => ∑ j ∈ Finset.Iio l, a j * xi A y j.succ x.val,
      (span_coeff (fun j (x : {x : A | xi A y 0 x = 1}) => xi A y j.succ x.val) _ l).2
        ⟨a, fun _ => rfl⟩, funext fun x => ?_⟩
    have := h x.val.val ((mem_rest pair hy).2 ⟨x.val.property, x.property⟩)
    rw [hu] at this
    change x.val.val ⬝ᵥ y l.succ = -c * 1 + ∑ j ∈ Finset.Iio l, a j * (x.val.val ⬝ᵥ y j.succ)
    linarith
  · rintro ⟨c, g, hg, eq⟩
    obtain ⟨a, ha⟩ := (span_coeff (fun j (x : {x : A | xi A y 0 x = 1}) => xi A y j.succ x.val)
      _ l).1 hg
    refine ⟨a, -c, fun r hr => ?_⟩
    have hr := (mem_rest pair hy).1 hr
    let r' : {x : A | xi A y 0 x = 1} := ⟨⟨r, hr.1⟩, hr.2⟩
    have h1 : r ⬝ᵥ y l.succ = c * 1 + g r' := congrFun eq r'
    have h2 : ∑ j ∈ Finset.Iio l, a j * (r ⬝ᵥ y j.succ) = g r' := ha r'
    rw [hu, h1, h2]; ring

/-! ## Lemmas 15 and 16 -/

/-- Cliques and stable sets of an induced subgraph. -/
theorem induce_ncard {V : Type} [Fintype V] (G : SimpleGraph V) {S : Set V} {S' : Finset V}
    (h : ∀ v, v ∈ S ↔ v ∈ S') : (cliques (G.induce S)).ncard = cl G S' ∧
      (stableSets (G.induce S)).ncard = cl Gᶜ S' := by
  have eq : S' = Finset.univ.map (Function.Embedding.subtype (· ∈ S)) := by
    ext v; simp [h]
  rw [cliques, stableSets, cl_cliques, cl_stable, eq, cl_map, cl_map]
  refine ⟨rfl, congrArg (fun H => cl H Finset.univ) ?_⟩
  ext v w
  simp [Subtype.ext_iff]

theorem rest_ncard [Fintype A] (pair : BinaryPair A B) (hy : y 0 ∈ B) :
    (rest A (y 0)).ncard = Fintype.card {x : A | xi A y 0 x = 1} := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  exact ⟨fun z => ⟨⟨z.val, z.property.1⟩, ((mem_rest pair hy).1 z.property).2⟩,
    fun x => ⟨x.val.val, (mem_rest pair hy).2 ⟨x.val.property, x.property⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem cut (pair : BinaryPair A B) (tri : Triangle A B x y) (he : Coordinates e (y 0)) :
    (∀ i j, (lexGraph (points e A) (tail e y)).Adj i j → (lexGraph A y).Adj i.succ j.succ) ∧
    (∀ l ∈ directions A y, (lexGraph A y).Adj 0 l.succ) ∧
    (rest A (y 0)).ncard ≤
      (cliques ((lexGraph A y).induce (Fin.succ '' directions A y))).ncard ∧
    (doubles e B).ncard ≤
      (stableSets ((lexGraph (points e A) (tail e y)).induce (directions A y)ᶜ)).ncard := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨pair', ⟨x', -, tri'⟩, -, sizeB⟩ := first_cut pair tri he
  obtain ⟨f, spanA, spanB⟩ := pair_flag pair.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2
  have spanA' := (pair_flag pair'.2.2.1 tri'.1 tri'.2.1 tri'.2.2.1 tri'.2.2.2).2.1
  have c := pair_config pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2 spanB
  obtain ⟨h1, h2, h3, h4⟩ := c.cut_graph f
  have dir := directions_iff pair (tri.2.1 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lexGraph_cut he, lexGraph_eq]; exact h1
  · rw [lexGraph_eq]; exact fun l hl => h2 l ((dir l).1 hl)
  · rw [rest_ncard pair (tri.2.1 0), lexGraph_eq, (induce_ncard _ fun v => ?_).1]
    · exact h3
    · simp only [mem_image, Finset.mem_map, dir]; rfl
  · rw [lexGraph_cut he, (induce_ncard _ (S' := (Front.directions (xi A y))ᶜ) fun v => ?_).2]
    · have size := pair_ncard pair.2.2.1 pair.2.1 pair.2.2.2.2 spanA
      have size' := pair_ncard pair'.2.2.1 pair'.2.1 pair'.2.2.2.2 spanA'
      rw [ofPair_cut he, pull_ncard] at size'
      have h4 : (ofPair A B).ncard ≤ (trace (ofPair A B) {x | xi A y 0 x = 0}).ncard +
        2 * cl (Front.graph (lex m) fun i (x : {x : A | xi A y 0 x = 0}) =>
          xi A y i.succ x.val)ᶜ (Front.directions (xi A y))ᶜ := h4
      omega
    · rw [Finset.mem_compl, ← dir]; rfl

theorem tight_cut (pair : BinaryPair A B) (tri : Triangle A B x y) (he : Coordinates e (y 0))
    (tight : Tight A B y) :
    (∀ l, l ∈ directions A y ↔ (lexGraph A y).Adj 0 l.succ) ∧
    (rest A (y 0)).ncard =
      (cliques ((lexGraph A y).induce (Fin.succ '' directions A y))).ncard ∧
    lexGraph (points e A) (tail e y) = (lexGraph A y).comap Fin.succ ∧
    Tight (points e A) (forms e B) (tail e y) := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨pair', ⟨x', -, tri'⟩, -, -⟩ := first_cut pair tri he
  let _ : Fintype (points e A) := pair'.1.fintype
  obtain ⟨f, spanA, spanB⟩ := pair_flag pair.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2
  have spanA' := (pair_flag pair'.2.2.1 tri'.1 tri'.2.1 tri'.2.2.1 tri'.2.2.2).2.1
  have c := pair_config pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2 spanB
  obtain ⟨h1, h2, h3, h4⟩ := TightAt.cut c f ((tight_iff pair spanA y).1 tight)
  have adj : ∀ l, l ∈ directions A y ↔ (lexGraph A y).Adj 0 l.succ := fun l => by
    rw [directions_iff pair (tri.2.1 0), lexGraph_eq]; exact h4 l
  refine ⟨adj, ?_, ?_, ?_⟩
  · rw [rest_ncard pair (tri.2.1 0), (induce_ncard _ (S' := Finset.univ.filter
      ((lexGraph A y).Adj 0)) fun v => ?_).1]
    · simp only [lexGraph_eq]; exact h3
    · rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
      constructor
      · rintro ⟨l, hl, rfl⟩; exact (adj l).1 hl
      · intro h
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 h.ne'
        exact ⟨l, (adj l).2 h, rfl⟩
  · rw [lexGraph_cut he, lexGraph_eq]; exact h2
  · rw [tight_iff pair' spanA', ofPair_cut he, xi_cut he]
    exact pull_tightAt (cutPoints he A) h1

/-- The first cut of a fully tight pair is fully tight. -/
theorem fully_tight_cut (pair : BinaryPair A B) (full : FullyTight A B) (tri : Triangle A B x y)
    (he : Coordinates e (y 0)) : FullyTight (points e A) (forms e B) := by
  let _ : Fintype A := pair.1.fintype
  obtain ⟨pair', -, -, -⟩ := first_cut pair tri he
  let _ : Fintype (points e A) := pair'.1.fintype
  have f := (pair_flag pair.2.2.1 tri.1 tri.2.1 tri.2.2.1 tri.2.2.2).1
  rw [fullyTight_iff pair', ofPair_cut he]
  exact pull_tight (cutPoints he A) (Front.Tight.cut ((fullyTight_iff pair).1 full) f)
end Cut

end SignProjection.Front.Translate
