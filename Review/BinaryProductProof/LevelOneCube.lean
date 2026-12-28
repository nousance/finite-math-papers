module

public import Review.BinaryProductProof.DirectionList

@[expose] public section

/-! # The cube and the cross-polytope

A two-level polytope with at most `d` facet directions is a cube. If its vertices are `d`
points and their reflections in one centre, it is a cross-polytope. -/

noncomputable section
namespace SignProjection.Polytope

open Set Module
open scoped Classical

variable {d : ℕ} {K : Set (Space d)}

def cross {d : ℕ} : Set (Space d) := {x | ∑ i, |x i| ≤ 1}

theorem cross_eq : cross (d := d) = prism d := by
  ext x
  have s : ∑ i : Fin d with i.val < d, |x i| = ∑ i, |x i| := by
    rw [Finset.filter_true_of_mem fun i _ => i.isLt]
  change _ ↔ (_ ∧ _)
  rw [s]
  exact ⟨fun h => ⟨h, fun i hi => absurd i.isLt (not_lt.2 hi)⟩, fun h => h.1⟩

theorem TwoLevel.cube_of_few (h : TwoLevel K) (dp : 1 ≤ d) (few : (directions K).ncard ≤ d) :
    AffineEquivalent K cube := by
  obtain ⟨o, ho⟩ := h.1.interior_nonempty
  let _ := h.1.fintype_direction (o := o)
  rw [h.1.directions_card dp ho] at few
  have sp : Submodule.span ℝ (range fun y : Direction K o => y.val) = ⊤ := by
    rw [Subtype.range_coe_subtype]; exact h.1.first_span dp ho
  have many : d ≤ Fintype.card (Direction K o) := by
    have c := finrank_range_le_card (R := ℝ) (fun y : Direction K o => y.val)
    rwa [Set.finrank, sp, finrank_top, finrank_fin_fun] at c
  let e : Fin d ≃ Direction K o := (Fintype.equivFinOfCardEq (few.antisymm many)).symm
  have lev := fun i => h.level dp ho (e i).property.1
  choose c lt two att using lev
  have ne : ∀ i, 0 < 1 - c i := fun i => sub_pos.2 (lt i)
  have inside : ∀ x, x ∈ K ↔ ∀ i, c i ≤ (e i).val ⬝ᵥ (x - o) ∧ (e i).val ⬝ᵥ (x - o) ≤ 1 := by
    intro x
    constructor
    · intro hx i
      refine ⟨?_, (e i).property.1.1 x hx⟩
      have := (h.1.le_iff (-(e i).val) (-(c i + (e i).val ⬝ᵥ o))).2 (fun x hx => by
        have := two i x hx
        rw [dotProduct_sub] at this
        rw [neg_dotProduct]
        rcases this with a | a <;> linarith [lt i]) x hx
      rw [neg_dotProduct] at this
      rw [dotProduct_sub]; linarith
    · intro hx
      refine (h.1.mem_iff ho).2 fun n hn => ?_
      by_cases f : First K o n
      · have := (hx (e.symm ⟨n, f⟩)).2
        rwa [e.apply_symm_apply] at this
      · have : Paired K o n := by
          by_contra no
          exact f ⟨hn, fun z hz m => (no ⟨z, hz, m⟩).elim⟩
        obtain ⟨z, hz, m⟩ := this
        have fz := (first_or hn hz m h.1 dp).resolve_left f
        obtain ⟨i, hi⟩ := e.surjective ⟨z, fz⟩
        have ez : (e i).val = z := congrArg Subtype.val hi
        obtain ⟨t, neg, rfl⟩ := m.symm
        obtain ⟨w, hw, one⟩ := tight_nonempty dp (h.1.tight_span hn)
        have lo := (hx i).1
        have tw := two i w hw
        rw [ez] at lo tw
        rw [smul_dotProduct, smul_eq_mul] at one ⊢
        rcases tw with a | a <;> rw [a] at one <;> nlinarith [lt i]
  let A : Space d →ₗ[ℝ] Space d := Matrix.mulVecLin (Matrix.of fun i => (2 / (1 - c i)) • (e i).val)
  let S : Space d →ᵃ[ℝ] Space d := A.toAffineMap + AffineMap.const ℝ (Space d)
    (fun i => -((2 / (1 - c i)) * ((e i).val ⬝ᵥ o)) - (1 + c i) / (1 - c i))
  have val : ∀ x i, S x i = 2 / (1 - c i) * ((e i).val ⬝ᵥ (x - o)) - (1 + c i) / (1 - c i) := by
    intro x i
    change ((2 / (1 - c i)) • (e i).val) ⬝ᵥ x +
      (-((2 / (1 - c i)) * ((e i).val ⬝ᵥ o)) - (1 + c i) / (1 - c i)) = _
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]; ring
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    refine zero_of_span sp ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective y
    have : ((2 / (1 - c i)) • (e i).val) ⬝ᵥ w = 0 := congrFun hw i
    rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left (div_pos two_pos (ne i)).ne'
  have bij : Function.Bijective S := by
    rw [← S.linear_bijective_iff]
    have : S.linear = A := by simp [S]
    rw [this]
    exact ⟨inj, LinearMap.injective_iff_surjective.1 inj⟩
  refine ⟨AffineEquiv.ofBijective bij, ?_⟩
  have mem : ∀ x, x ∈ K ↔ S x ∈ cube := by
    intro x
    rw [inside]
    refine forall_congr' fun i => ?_
    rw [val, abs_le]
    set t := (e i).val ⬝ᵥ (x - o)
    have pos := ne i
    have eq : 2 / (1 - c i) * t - (1 + c i) / (1 - c i) = (2 * t - (1 + c i)) / (1 - c i) := by
      field_simp
    rw [eq, le_div_iff₀ pos, div_le_one pos]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem x).1 hx
  · intro hz
    obtain ⟨x, rfl⟩ := bij.2 z
    exact ⟨x, (mem x).2 hz, rfl⟩

theorem TwoLevel.cross_of_centre (h : TwoLevel K) (dp : 1 ≤ d) (a : Fin d → Space d) (t : Space d)
    (verts : vertices K = range a ∪ range fun i => t - a i) : AffineEquivalent K cross := by
  have p := model_pairing (s := d) (k := 0) dp
  have hull : convexHull ℝ (range (test : Model.Test d 0 → _)) = cross := by
    rw [cross_eq]; exact test_hull (s := d) (k := 0) dp
  have body : Body (cross (d := d)) := by
    rw [cross_eq]; exact (models (d := d) dp le_rfl).1.1.1
  have vx : vertices (cross (d := d)) = range (test : Model.Test d 0 → _) := by
    rw [← hull]; exact p.symm.extreme
  let A : Space d →ₗ[ℝ] Space d := Fintype.linearCombination ℝ fun i => a i - (1 / 2 : ℝ) • t
  let S : Space d →ᵃ[ℝ] Space d := A.toAffineMap + AffineMap.const ℝ (Space d) ((1 / 2 : ℝ) • t)
  have val : ∀ (i : Fin d) (b : Bool) (σ : Fin 0 → Bool), S (test ((i, b), σ)) =
      if b then t - a i else a i := by
    intro i b σ
    have single : (test ((i, b), σ) : Space d) = Pi.single i (Model.bit b) := by
      funext l
      have := Fin.append_left (Pi.single i (Model.bit b) : Fin d → ℝ)
        (fun j : Fin 0 => Model.bit (σ j)) l
      exact this
    change A (test ((i, b), σ)) + (1 / 2 : ℝ) • t = _
    rw [single]
    have : A (Pi.single i (Model.bit b)) = Model.bit b • (a i - (1 / 2 : ℝ) • t) := by
      simp [A, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
    rw [this]
    have two : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • t = t := by rw [← add_smul]; norm_num
    cases b
    · simp [Model.bit]
    · simp only [Model.bit, ite_true, neg_one_smul]
      nth_rewrite 3 [← two]; abel
  have im : S '' (AffineMap.id ℝ (Space d) '' vertices cross) = vertices K := by
    rw [verts, vx, AffineMap.coe_id, image_id, ← range_comp]
    ext z; constructor
    · rintro ⟨⟨⟨i, b⟩, σ⟩, rfl⟩
      change S _ ∈ _
      rw [val]
      cases b
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨((i, false), Fin.elim0), val i false _⟩
      · exact ⟨((i, true), Fin.elim0), val i true _⟩
  exact (carry body (AffineMap.id ℝ (Space d)) S im h.1.hull h.1.2).symm

end SignProjection.Polytope
