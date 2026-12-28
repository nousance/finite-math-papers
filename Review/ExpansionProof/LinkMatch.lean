module

public import Review.ExpansionProof.LinkEventDefs
public import Review.ExpansionProof.LinkPairFull
public import Review.ExpansionProof.LinkTop

@[expose] public section

/-!
# Occurrence of a lazy maximizer is a disjoint signed matching

We take one pair of distinct labels for each equation. The signs are
fixed across all columns. Disjointness forces independence of the
equations, even if the matrix on which they hold has smaller rank.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Expansion
open Review.LazyWalk (SignedPairs)
open scoped Classical Matrix

variable {m n k : ℕ} {p : ℝ}

/-- There are k disjoint pairs of equal or opposite rows. -/
def matched (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ e : Fin k × Bool ↪ Fin m, ∀ i,
    (∀ j, A (e (i,false)) j = A (e (i,true)) j) ∨
    (∀ j, A (e (i,false)) j = -A (e (i,true)) j)

private def equations (e : Fin k × Bool ↪ Fin m) (s : Fin k → ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j => (if e (i,false) = j then 1 else 0) +
    (if e (i,true) = j then s i else 0)

private theorem mem_equations (e : Fin k × Bool ↪ Fin m) (s : Fin k → ℝ)
    (x : Fin m → ℝ) :
    x ∈ LinearMap.ker (equations e s).mulVecLin ↔
      ∀ i, x (e (i,false)) + s i * x (e (i,true)) = 0 := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
  simp [equations,Matrix.mulVec,dotProduct,add_mul,ite_mul,sum_add_distrib]

private theorem equations_independent (e : Fin k × Bool ↪ Fin m) (s : Fin k → ℝ) :
    LinearIndependent ℝ (fun i => (equations e s).col (e (i,false))) := by
  have he : (fun i => (equations e s).col (e (i,false))) = Pi.basisFun ℝ (Fin k) := by
    funext i j
    simp [equations,e.injective.eq_iff,Pi.basisFun_apply,Pi.single_apply]
  rw [he]
  exact (Pi.basisFun ℝ (Fin k)).linearIndependent

private theorem equations_rank (e : Fin k × Bool ↪ Fin m) (s : Fin k → ℝ) :
    (equations e s).rank = k := by
  have h := finrank_span_eq_card (equations_independent e s)
  rw [Fintype.card_fin] at h
  refine le_antisymm (by simpa using (equations e s).rank_le_card_height) ?_
  rw [← (equations e s).finrank_span_range_col]
  exact h.ge.trans (Submodule.finrank_mono (Submodule.span_mono
    (Set.range_comp_subset_range (fun i => e (i,false)) (equations e s).col)))

private theorem equations_paired (e : Fin k × Bool ↪ Fin m) (s : Fin k → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : SignedPairs ℝ (equations e s).col := by
  refine ⟨k,e,equations_independent e s,?_,?_⟩
  · intro i
    have he : (equations e s).col (e (i,true)) =
        s i • (equations e s).col (e (i,false)) := by
      funext j
      by_cases hj : j = i <;> simp [equations,e.injective.eq_iff,hj,Function.swap]
    rcases hs i with h|h <;> simp [he,h]
  · intro j hj
    funext i
    have h₀ : e (i,false) ≠ j := fun he => hj ⟨_,he⟩
    have h₁ : e (i,true) ≠ j := fun he => hj ⟨_,he⟩
    simp [equations,h₀,h₁]

/-- The kernel of independent signed pairs is cut out by the corresponding
scalar equations, one per pair. -/
private theorem paired_kernel (B : Matrix (Fin n) (Fin m) ℝ) (hb : SignedPairs ℝ B.col) :
    ∃ (e : Fin B.rank × Bool ↪ Fin m) (s : Fin B.rank → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      LinearMap.ker B.mulVecLin = LinearMap.ker (equations e s).mulVecLin := by
  obtain ⟨d,e,hi,hp,hz⟩ := hb
  have hsign (i : Fin d) : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
      B.col (e (i,true)) = a • B.col (e (i,false)) := by
    rcases hp i with h|h
    · exact ⟨1,.inl rfl,by rw [one_smul,h]⟩
    · exact ⟨-1,.inr rfl,by rw [neg_one_smul,h]⟩
  choose s hs hc using hsign
  have hker : LinearMap.ker B.mulVecLin = LinearMap.ker (equations e s).mulVecLin := by
    ext x
    let coeff (i : Fin d) := x (e (i,false)) + s i * x (e (i,true))
    have he : B *ᵥ x = ∑ i, coeff i • B.col (e (i,false)) := by
      calc
        _ = ∑ j, x j • B.col j := by
          rw [Matrix.mulVec_eq_sum]
          simp only [op_smul_eq_smul]
          rfl
        _ = ∑ j, x (e j) • B.col (e j) := by
          symm
          exact Fintype.sum_of_injective e e.injective _ _
            (fun j hj => by rw [hz j hj,smul_zero]) (fun _ => rfl)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_bool,hc,smul_smul,mul_comm,add_comm]
          exact (add_smul _ _ _).symm
    rw [mem_equations,LinearMap.mem_ker,Matrix.mulVecLin_apply,he]
    exact ⟨Fintype.linearIndependent_iff.mp hi coeff,
      fun h => sum_eq_zero fun i _ => by rw [show coeff i = 0 from h i,zero_smul]⟩
  have h₁ := rank_kernel B
  have h₂ := rank_kernel (equations e s)
  rw [← hker,equations_rank] at h₂
  have hd : B.rank = d := by omega
  rw [hd]
  exact ⟨e,s,hs,hker⟩

/-- Membership of a kernel depends only on the signed pairs among the
nonzero columns of its defining matrix. -/
theorem kernel_mem_lazyTop_iff (hp : 0 < p) (hp' : p ≤ 1/32) {N : Type*}
    (B : Matrix N (Fin m) ℝ) :
    LinearMap.ker B.mulVecLin ∈ lazyTop m B.rank p ↔ SignedPairs ℝ B.col := by
  rw [lazyTop_eq m B.rank hp hp',mem_filter,kernel_family_iff,active_kernel,
    signedPairs_iff_maximal_support]

/-- Each lazy equality space has an exact description by k disjoint
pair equations. Conversely every such choice gives an equality space. -/
theorem lazyTop_iff_pair_equations (hp : 0 < p) (hp' : p ≤ 1/32)
    (k : ℕ) (V : Core.Space m) :
    V ∈ lazyTop m k p ↔ ∃ (e : Fin k × Bool ↪ Fin m) (s : Fin k → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ x : Fin m → ℝ, x ∈ V ↔ ∀ i, x (e (i,false)) + s i * x (e (i,true)) = 0 := by
  constructor
  · intro hV
    have hf := lazyTop_subset m k p hV
    obtain ⟨B,hB,hr⟩ := matrix_of_space V (Partition.family_iff.mp hf).1
    have hb := (kernel_mem_lazyTop_iff hp hp' B).mp (by rw [hB,hr]; exact hV)
    have h := paired_kernel B hb
    rw [hB,hr] at h
    obtain ⟨e,s,hs,rfl⟩ := h
    exact ⟨e,s,hs,mem_equations e s⟩
  · rintro ⟨e,s,hs,he⟩
    have h := (kernel_mem_lazyTop_iff hp hp' _).mpr (equations_paired e s hs)
    have hv : V = LinearMap.ker (equations e s).mulVecLin := by
      ext x
      rw [he,mem_equations]
    rwa [equations_rank,← hv] at h

/-- All columns belong to a single lazy equality space exactly when
the matrix contains k disjoint signed row pairs. -/
theorem matched_iff (hp : 0 < p) (hp' : p ≤ 1/32) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matched k A ↔ ∃ V ∈ lazyTop m k p, ∀ j, (fun i => A i j) ∈ V := by
  constructor
  · rintro ⟨e,h⟩
    have ho (i : Fin k) : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        ∀ j, A (e (i,false)) j + a * A (e (i,true)) j = 0 := by
      rcases h i with he|he
      · exact ⟨-1,.inr rfl,fun j => by simp [he j]⟩
      · exact ⟨1,.inl rfl,fun j => by simp [he j]⟩
    choose s hs he using ho
    refine ⟨LinearMap.ker (equations e s).mulVecLin,
      (lazyTop_iff_pair_equations hp hp' k _).mpr ⟨e,s,hs,mem_equations e s⟩,?_⟩
    exact fun j => (mem_equations e s _).mpr (fun i => he i j)
  · rintro ⟨V,hV,h⟩
    obtain ⟨e,s,hs,he⟩ := (lazyTop_iff_pair_equations hp hp' k V).mp hV
    refine ⟨e,fun i => ?_⟩
    have hr (j) := eq_neg_of_add_eq_zero_left ((he _).mp (h j) i)
    rcases hs i with hi|hi
    · exact .inr fun j => by simpa [hi] using hr j
    · exact .inl fun j => by simpa [hi] using hr j

/-- Row occurrence on the ternary sample space. -/
theorem matched_realMat_iff (hp : 0 < p) (hp' : p ≤ 1/32) (k : ℕ)
    (x : Sample m n) :
    matched k (realMat x) ↔ ∃ V ∈ lazyTop m k p, occurs V x :=
  matched_iff hp hp' k (realMat x)

/-- The two-sided event permits either a row matching or a column matching. -/
theorem seen_lazyTop_iff (hp : 0 < p) (hp' : p ≤ 1/32) (k : ℕ)
    (x : Sample n n) :
    seen (lazyTop n k p) x ↔ matched k (realMat x) ∨ matched k (realMat x)ᵀ := by
  rw [← realMat_transpose,matched_realMat_iff hp hp',matched_realMat_iff hp hp']
  constructor
  · rintro ⟨V,hV,h|h⟩
    · exact .inl ⟨V,hV,h⟩
    · exact .inr ⟨V,hV,h⟩
  · rintro (⟨V,hV,h⟩|⟨V,hV,h⟩)
    · exact ⟨V,hV,.inl h⟩
    · exact ⟨V,hV,.inr h⟩

end FiniteMath.Boundary.Links
end
