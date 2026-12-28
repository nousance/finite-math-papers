module

public import Review.BinaryProductProof.DirectionWedge

@[expose] public section

/-! # The polytope from its table with the constant column

If the sign table with the constant column is a canonical table, the constant column is
one of the model tests or points. The vertices then correspond to the model vectors on
which it takes the value one, by an affine map. An explicit projection turns these vectors
into a pyramid over a cube, a simplex times a cube, or a cross-polytope times a cube. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical
open Model (bit entry)

variable {d n s k : ℕ} {K L : Set (Space d)} {o : Space d}

/-! ## Affine maps between spanning sets -/

theorem carry (h : Body K) (Q : Space d →ᵃ[ℝ] Space n) (R : Space n →ᵃ[ℝ] Space d)
    {Y : Set (Space d)} (im : R '' (Q '' vertices K) = Y) (hull : convexHull ℝ Y = L)
    (top : affineSpan ℝ L = ⊤) : AffineEquivalent K L := by
  set S := R.comp Q with hS
  have img : S '' K = L := by
    rw [← h.hull, S.image_convexHull, ← hull, ← im, ← image_comp]; rfl
  have onto : Function.Surjective S := by
    have : (affineSpan ℝ K).map S = ⊤ := by rw [AffineSubspace.map_span, img, top]
    rw [h.2] at this
    intro y
    have hy : y ∈ (⊤ : AffineSubspace ℝ (Space d)).map S := by rw [this]; trivial
    obtain ⟨x, -, e⟩ := (AffineSubspace.mem_map).1 hy
    exact ⟨x, e⟩
  have bij : Function.Bijective S := by
    rw [← S.linear_bijective_iff]
    have := S.linear_surjective_iff.2 onto
    exact ⟨LinearMap.injective_iff_surjective.2 this, this⟩
  exact ⟨AffineEquiv.ofBijective bij, img⟩

/-- Every column of the table is an affine function on the vertices. -/
theorem TwoLevel.column (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) (y : Direction K o) :
    ∃ (α : ℝ) (β : Space d), ∀ x : Vertex K, Polytope.table K o x y = α + β ⬝ᵥ (x.val - o) := by
  obtain ⟨c, lt, two, -⟩ := h.level dp ho y.property.1
  have ne : 1 - c ≠ 0 := (sub_pos.2 lt).ne'
  refine ⟨-(1 + c) / (1 - c), (2 / (1 - c)) • y.val, fun x => ?_⟩
  rw [smul_dotProduct, smul_eq_mul]
  rcases two x.val x.property with e | e
  · rw [table_one.2 e, e]; field_simp; ring
  · rw [table_neg.2 (by rw [e]; exact lt.ne), e]; field_simp; ring

theorem TwoLevel.chart (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) {I J : Type}
    (p : I → Space n) (t : J → Space n) (st : Submodule.span ℝ (range t) = ⊤)
    (u : I ≃ Bool × Vertex K) (v : J ≃ Bool × Option (Direction K o))
    (e : ∀ i j, Model.signedTable (Slab.augment (Polytope.table K o)) (u i) (v j) = t j ⬝ᵥ p i) :
    ∃ (j₀ : J) (Q : Space d →ᵃ[ℝ] Space n),
      Q '' vertices K = {w | ∃ i, t j₀ ⬝ᵥ p i = 1 ∧ p i = w} := by
  let q : Vertex K → Space n := fun x => p (u.symm (false, x))
  have aff : ∀ z : Space n, ∃ (α : ℝ) (β : Space d), ∀ x : Vertex K,
      z ⬝ᵥ q x = α + β ⬝ᵥ (x.val - o) := by
    intro z
    have hz : z ∈ Submodule.span ℝ (range t) := by rw [st]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      have val : ∀ x, t j ⬝ᵥ q x =
          bit (v j).1 * Slab.augment (Polytope.table K o) x (v j).2 := by
        intro x
        rw [← e, u.apply_symm_apply]
        simp [Model.signedTable, bit]
      rcases hc : (v j).2 with _ | y
      · refine ⟨bit (v j).1, 0, fun x => ?_⟩
        rw [val, hc, zero_dotProduct, add_zero]
        exact mul_one _
      · obtain ⟨α, β, col⟩ := h.column dp ho y
        refine ⟨bit (v j).1 * α, bit (v j).1 • β, fun x => ?_⟩
        rw [val, hc, smul_dotProduct, smul_eq_mul, ← mul_add, ← col]; rfl
    | zero => exact ⟨0, 0, fun x => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨α, β, h⟩ := ha
      obtain ⟨α', β', h'⟩ := hb
      exact ⟨α + α', β + β', fun x => by rw [add_dotProduct, add_dotProduct, h, h']; ring⟩
    | smul c a _ ha =>
      obtain ⟨α, β, h⟩ := ha
      exact ⟨c * α, c • β, fun x => by
        rw [smul_dotProduct, smul_dotProduct, h, smul_eq_mul, smul_eq_mul]; ring⟩
  choose α β ab using fun i => aff (Pi.single i 1)
  let Q : Space d →ᵃ[ℝ] Space n := (Matrix.mulVecLin (Matrix.of β)).toAffineMap +
    AffineMap.const ℝ (Space d) (fun i => α i - β i ⬝ᵥ o)
  have hQ : ∀ x : Vertex K, Q x.val = q x := by
    intro x; funext i
    have := ab i x
    rw [single_dotProduct, one_mul, dotProduct_sub] at this
    change β i ⬝ᵥ x.val + (α i - β i ⬝ᵥ o) = q x i
    rw [this]; ring
  have one : ∀ i, t (v.symm (false, none)) ⬝ᵥ p i = 1 ↔ (u i).1 = false := by
    intro i
    rw [← e, v.apply_symm_apply]
    change bit (u i).1 * (bit false * 1) = 1 ↔ _
    cases (u i).1 <;> norm_num [bit]
  refine ⟨v.symm (false, none), Q, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨u.symm (false, ⟨x, hx⟩), (one _).2 (by rw [u.apply_symm_apply]), (hQ ⟨x, hx⟩).symm⟩
  · rintro _ ⟨i, hi, rfl⟩
    have b := (one i).1 hi
    refine ⟨(u i).2.val, (u i).2.property, ?_⟩
    rw [hQ]
    change p (u.symm (false, (u i).2)) = p i
    rw [← b]; simp

/-! ## The three kinds of facets of the models -/

theorem half (b : Bool) : (1 - bit b) / 2 = digit b := by cases b <;> norm_num [bit, digit]

theorem bit_mul_one {a b : Bool} : bit a * bit b = 1 ↔ a = b := by
  cases a <;> cases b <;> norm_num [bit]

/-- A facet of the polar model consists of successive pyramids over a cube. -/
theorem facet_points {m : ℕ} (t : Model.Test (m + 1) k) :
    ∃ R : Space (m + 1 + k) →ᵃ[ℝ] Space (m + k),
      R '' {w | ∃ i : Model.Point (m + 1) k, test t ⬝ᵥ point i = 1 ∧ point i = w} =
        range (Pyramid.point : Pyramid.Point m k → _) := by
  obtain ⟨⟨i₀, b⟩, σ⟩ := t
  let R : Space (m + 1 + k) →ₗ[ℝ] Space (m + k) :=
    { toFun := fun w => Fin.append
        (fun i => (bit b * w (Fin.castAdd k i₀) - w (Fin.castAdd k (i₀.succAbove i))) / 2)
        (fun j => bit (σ j) * w (Fin.natAdd (m + 1) j))
      map_add' := fun x y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> ring
      map_smul' := fun c x => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> ring }
  have hR : ∀ w, R w = Fin.append
      (fun i => (bit b * w (Fin.castAdd k i₀) - w (Fin.castAdd k (i₀.succAbove i))) / 2)
      (fun j => bit (σ j) * w (Fin.natAdd (m + 1) j)) := fun _ => rfl
  have word : ∀ v : Fin (m + 1) → Bool, v i₀ = b →
      R (point (.inl v)) = Pyramid.point (.inl fun i => v (i₀.succAbove i)) := by
    intro v hv
    rw [hR, Pyramid.point]
    congr 1
    · funext i
      simp only [point, Fin.append_left]
      rw [hv, bit_mul_one.2 rfl, half]
    · funext j; simp [point]
  have unit : ∀ j, R (point (.inr (j, σ j))) = Pyramid.point (.inr j) := by
    intro j
    rw [hR, Pyramid.point]
    congr 1
    · funext i; simp [point]
    · funext l
      simp only [point, Fin.append_right]
      by_cases e : l = j
      · subst e; rw [Pi.single_eq_same, Pi.single_eq_same, bit_mul_one.2 rfl]
      · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, mul_zero]
  refine ⟨R.toAffineMap, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [test_point] at hi
    rcases i with v | ⟨j, c⟩
    · exact ⟨_, (word v (bit_mul_one.1 hi)).symm⟩
    · obtain rfl : c = σ j := bit_mul_one.1 hi
      exact ⟨_, (unit j).symm⟩
  · rintro _ ⟨w | j, rfl⟩
    · refine ⟨_, ⟨.inl (i₀.insertNth b w), ?_, rfl⟩, ?_⟩
      · rw [test_point]
        exact bit_mul_one.2 (by simp)
      · refine (word _ (by simp)).trans ?_
        simp
    · refine ⟨_, ⟨.inr (j, σ j), ?_, rfl⟩, unit j⟩
      rw [test_point]
      exact bit_mul_one.2 rfl

/-- A facet of the model over a facet of the cross-polytope. -/
theorem facet_word {m : ℕ} (v : Fin (m + 1) → Bool) :
    ∃ R : Space (m + 1 + k) →ᵃ[ℝ] Space (m + k),
      R '' {w | ∃ j : Model.Test (m + 1) k, point (.inl v) ⬝ᵥ test j = 1 ∧ test j = w} =
        range (Wedge.point : Wedge.Point m k → _) := by
  let R : Space (m + 1 + k) →ₗ[ℝ] Space (m + k) :=
    { toFun := fun w => Fin.append
        (fun i => bit (v i.succ) * w (Fin.castAdd k i.succ))
        (fun j => -w (Fin.natAdd (m + 1) j) / 2)
      map_add' := fun x y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> ring
      map_smul' := fun c x => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> ring }
  let S : Space (m + 1 + k) →ᵃ[ℝ] Space (m + k) := R.toAffineMap +
    AffineMap.const ℝ _ (Fin.append 0 fun _ => 1 / 2)
  have hS : ∀ w, S w = Fin.append (fun i => bit (v i.succ) * w (Fin.castAdd k i.succ))
      (fun j => -w (Fin.natAdd (m + 1) j) / 2) + Fin.append 0 fun _ => 1 / 2 := fun _ => rfl
  have val : ∀ (i : Fin (m + 1)) (σ : Fin k → Bool), S (test ((i, v i), σ)) =
      Wedge.point (i.cases none some, σ) := by
    intro i σ
    rw [hS, Wedge.point]
    funext l
    refine Fin.addCases (fun l => ?_) (fun j => ?_) l
    · simp only [test, Pi.add_apply, Fin.append_left, Pi.zero_apply, add_zero]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [Wedge.corner]
      · simp only [Wedge.corner, Fin.cases_succ, Option.elim]
        by_cases e : l = i
        · subst e; rw [Pi.single_eq_same, Pi.single_eq_same, bit_mul_one.2 rfl]
        · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne fun h => e (Fin.succ_injective _ h), mul_zero]
    · simp only [test, Pi.add_apply, Fin.append_right]
      rw [← half]; ring
  have cond : ∀ (i : Fin (m + 1)) (b : Bool) (σ : Fin k → Bool),
      point (.inl v) ⬝ᵥ test ((i, b), σ) = 1 ↔ v i = b := by
    intro i b σ
    rw [dotProduct_comm, test_point]
    exact bit_mul_one
  refine ⟨S, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨⟨⟨i, b⟩, σ⟩, hj, rfl⟩, rfl⟩
    obtain rfl := (cond i b σ).1 hj
    exact ⟨_, (val i σ).symm⟩
  · rintro _ ⟨⟨_ | i, σ⟩, rfl⟩
    · exact ⟨_, ⟨((0, v 0), σ), (cond _ _ _).2 rfl, rfl⟩, val 0 σ⟩
    · exact ⟨_, ⟨((i.succ, v i.succ), σ), (cond _ _ _).2 rfl, rfl⟩, val i.succ σ⟩

/-- A facet of the model over a facet of the cube. -/
theorem facet_unit (e : Fin (k + 1) × Bool) :
    ∃ R : Space (s + (k + 1)) →ᵃ[ℝ] Space (s + k),
      R '' {w | ∃ j : Model.Test s (k + 1), point (.inr e) ⬝ᵥ test j = 1 ∧ test j = w} =
        range (test : Model.Test s k → _) := by
  obtain ⟨j₀, c⟩ := e
  let R : Space (s + (k + 1)) →ₗ[ℝ] Space (s + k) :=
    { toFun := fun w => Fin.append (fun i => w (Fin.castAdd (k + 1) i))
        (fun j => w (Fin.natAdd s (j₀.succAbove j)))
      map_add' := fun x y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c x => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }
  have hR : ∀ w, R w = Fin.append (fun i => w (Fin.castAdd (k + 1) i))
      (fun j => w (Fin.natAdd s (j₀.succAbove j))) := fun _ => rfl
  have val : ∀ (q : Fin s × Bool) (σ : Fin (k + 1) → Bool),
      R (test (q, σ)) = test (q, fun j => σ (j₀.succAbove j)) := by
    intro q σ
    rw [hR, test]
    congr 1
    · funext i; simp
    · funext j; simp
  have cond : ∀ (q : Fin s × Bool) (σ : Fin (k + 1) → Bool),
      point (.inr (j₀, c)) ⬝ᵥ test (q, σ) = 1 ↔ c = σ j₀ := by
    intro q σ
    rw [dotProduct_comm, test_point]
    exact bit_mul_one
  refine ⟨R.toAffineMap, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨⟨q, σ⟩, -, rfl⟩, rfl⟩
    exact ⟨_, (val q σ).symm⟩
  · rintro _ ⟨⟨q, σ⟩, rfl⟩
    refine ⟨_, ⟨(q, j₀.insertNth c σ), (cond _ _).2 (by simp), rfl⟩, ?_⟩
    refine (val _ _).trans ?_
    simp

/-! ## The three polytopes -/

theorem TwoLevel.place (h : TwoLevel K) (dp : 1 ≤ d) (ho : o ∈ interior K) (hs : 1 ≤ s)
    (dim : d + 1 = s + k)
    (m : Model.Either (Model.signedTable (Slab.augment (Polytope.table K o))) s k) :
    AffineEquivalent K (pyramid (s - 1)) ∨ AffineEquivalent K (wedge (s - 1)) ∨
      (1 ≤ k ∧ AffineEquivalent K (prism s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have q := model_pairing (k := k) hs
  rw [Nat.add_sub_cancel]
  rcases m with ⟨u, v, e⟩ | ⟨u, v, e⟩
  · left
    obtain rfl : d = m + k := by omega
    obtain ⟨t, Q, im⟩ := h.chart dp ho point test q.span' u v fun i j => by
      rw [test_point]; exact e i j
    obtain ⟨R, im'⟩ := facet_points t
    rw [← im] at im'
    refine carry h.1 Q R im' Pyramid.hull_eq ?_
    rw [← Pyramid.hull_eq]
    exact affine_top Pyramid.full ⟨_, .inl fun _ => false, rfl⟩
  · right
    obtain ⟨t, Q, im⟩ := h.chart dp ho test point q.span v u fun j i => by
      rw [dotProduct_comm, test_point]; exact e i j
    rcases t with w | t
    · left
      obtain rfl : d = m + k := by omega
      obtain ⟨R, im'⟩ := facet_word w
      rw [← im] at im'
      refine carry h.1 Q R im' Wedge.hull_eq ?_
      rw [← Wedge.hull_eq]
      exact affine_top Wedge.full ⟨_, (none, fun _ => false), rfl⟩
    · right
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := t.1.isLt; omega⟩
      obtain rfl : d = m + 1 + k := by omega
      obtain ⟨R, im'⟩ := facet_unit t
      rw [← im] at im'
      refine ⟨by omega, carry h.1 Q R im' (test_hull hs) ?_⟩
      exact (models (d := m + 1 + k) hs (by omega)).1.1.1.2

end SignProjection.Polytope
