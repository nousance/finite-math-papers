module

public import Review.ExpansionReduceProof.Defs
public import Review.ExpansionTermsProof.ReductionFrames
public import Review.Tikhomirov.Compressible.Bridge
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # Relations between the rows of a matrix -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ}

/-- At most `k` columns span the column space. Exactly `k` can be chosen. -/
theorem spanning_cols (A : Matrix (Fin m) (Fin n) ℝ) (hk : A.rank ≤ k) (hkn : k ≤ n) :
    ∃ C : Finset (Fin n), C.card = k ∧
      ∀ u : Fin m → ℝ, (∀ j ∈ C, ∑ i, u i * A i j = 0) → ∀ j, ∑ i, u i * A i j = 0 := by
  obtain ⟨t, ht1, ht2, ht3, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range A.col)
  rw [Matrix.finrank_span_range_col] at ht2
  rcases isEmpty_or_nonempty (Fin n) with h0 | h0
  · have hn : n = 0 := Fin.isEmpty_iff.mp h0
    exact ⟨∅, by simp; omega, fun u _ j => isEmptyElim j⟩
  choose! f hf using fun v (hv : v ∈ t) => ht1 hv
  obtain ⟨C, hC1, -, hC2⟩ := exists_subsuperset_card_eq (subset_univ (t.image f))
    (card_image_le.trans (ht2.trans_le hk)) (by simpa using hkn)
  refine ⟨C, hC2, fun u hu => ?_⟩
  let F : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ i, u i • LinearMap.proj i
  have hF (v : Fin m → ℝ) : F v = ∑ i, u i * v i := by simp [F]
  have h1 : Submodule.span ℝ (Set.range A.col) ≤ F.ker := by
    rw [← ht3, Submodule.span_le]
    intro v hv
    have h2 := hu (f v) (hC1 (mem_image_of_mem f hv))
    rw [SetLike.mem_coe, LinearMap.mem_ker, hF, ← hf v hv]
    exact h2
  intro j
  have h2 := LinearMap.mem_ker.mp (h1 (Submodule.subset_span ⟨j, rfl⟩))
  rwa [hF] at h2

/-- A subspace of prescribed dimension. -/
theorem exists_sub {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (h : d ≤ finrank ℝ V) : ∃ H ≤ V, finrank ℝ H = d := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨Submodule.span ℝ (Set.range fun i => (f i : E)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  · have h1 : LinearIndependent ℝ fun i => (f i : E) := hf.map' V.subtype V.ker_subtype
    rw [finrank_span_eq_card h1, Fintype.card_fin]

/-- The relations between the rows of `A`. -/
def leftKer {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) ℝ) : Submodule ℝ (ι → ℝ) := (Aᵀ.mulVecLin).ker

theorem mem_leftKer {ι : Type} [Fintype ι] {A : Matrix ι (Fin n) ℝ} {u : ι → ℝ} :
    u ∈ leftKer A ↔ ∀ j, ∑ i, u i * A i j = 0 := by
  rw [leftKer, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine forall_congr' fun j => iff_of_eq (congrArg (· = (0 : ℝ)) ?_)
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem mem_leftKer' {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} :
    u ∈ leftKer A ↔ u ᵥ* A = 0 := by
  rw [mem_leftKer, funext_iff]
  rfl

theorem finrank_leftKer {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) ℝ) :
    A.rank + finrank ℝ (leftKer A) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [finrank_pi, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose] at h
  exact h

theorem witness_iff {H : Relations m} {A : Matrix (Fin m) (Fin n) ℝ} : Witness H A ↔ H ≤ leftKer A := by
  constructor
  · exact fun h u hu => mem_leftKer.mpr fun j => h j u hu
  · exact fun h j u hu => mem_leftKer.mp (h hu) j

theorem Witness.rank {H : Relations m} {A : Matrix (Fin m) (Fin n) ℝ} (h : Witness H A) :
    A.rank + finrank ℝ H ≤ m := by
  have h1 := Submodule.finrank_mono (witness_iff.mp h)
  have h2 := finrank_leftKer A
  rw [Fintype.card_fin] at h2
  omega

/-- The space `H` lives on the coordinates in `S`. -/
def On (S : Finset (Fin m)) (H : Relations m) : Prop := ∀ u ∈ H, ∀ i ∉ S, u i = 0

theorem sum_on {S : Finset (Fin m)} {u : Fin m → ℝ} (hu : ∀ i ∉ S, u i = 0) (y : Fin m → ℝ) :
    ∑ i, u i * y i = ∑ i : S, u i * y i := by
  rw [sum_coe_sort S fun i => u i * y i]
  exact (sum_subset (subset_univ S) fun i _ hi => by rw [hu i hi, zero_mul]).symm

/-- A head with at least `d` relations gives a witness on its rows. -/
theorem exists_witness {S : Finset (Fin m)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : headRank S A + d ≤ S.card) : ∃ H : Relations m, finrank ℝ H = d ∧ On S H ∧ Witness H A := by
  let B := A.submatrix (fun i : S => (i : Fin m)) id
  have h1 := finrank_leftKer B
  rw [Fintype.card_coe] at h1
  obtain ⟨K, hK, hd⟩ := exists_sub (leftKer B) (d := d) (by
    change B.rank + d ≤ _ at h
    omega)
  let L : (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : S → Fin m)
  have hL (v : S → ℝ) (i : S) : L v i = v i := Subtype.val_injective.extend_apply v 0 i
  have hL' (v : S → ℝ) (i : Fin m) (hi : i ∉ S) : L v i = 0 :=
    Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hi a.2)
  have hinj : Function.Injective L := fun v w hvw => funext fun i => by
    rw [← hL v i, ← hL w i, hvw]
  refine ⟨K.map L, ?_, ?_, ?_⟩
  · rw [← hd]
    exact (Submodule.equivMapOfInjective L hinj K).finrank_eq.symm
  · rintro _ ⟨v, -, rfl⟩ i hi
    exact hL' v i hi
  · rintro j _ ⟨v, hv, rfl⟩
    rw [sum_on (hL' v)]
    simp only [hL]
    exact mem_leftKer.mp (hK hv) j

/-- Conversely `d` relations on the rows in `S` bound the rank of the head. -/
theorem head_le {S : Finset (Fin m)} {A : Matrix (Fin m) (Fin n) ℝ} {H : Relations m} (hS : On S H)
    (hH : Witness H A) : headRank S A + finrank ℝ H ≤ S.card := by
  let B := A.submatrix (fun i : S => (i : Fin m)) id
  have h1 := finrank_leftKer B
  rw [Fintype.card_coe] at h1
  let R : (Fin m → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hR : Function.Injective (R.domRestrict H) := by
    intro u v huv
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ S
    · exact congrFun huv ⟨i, hi⟩
    · rw [hS u u.2 i hi, hS v v.2 i hi]
  have h2 : (R.domRestrict H).range ≤ leftKer B := by
    rintro _ ⟨u, rfl⟩
    refine mem_leftKer.mpr fun j => ?_
    have h3 := hH j u u.2
    rw [sum_on (hS u u.2)] at h3
    exact h3
  have h3 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj hR] at h3
  change B.rank + _ ≤ _
  omega

/-- An orthonormal frame in a space of dimension at least `d`. -/
theorem exists_frame (V : Relations m) (h : d ≤ finrank ℝ V) :
    ∃ Q : Matrix (Fin m) (Fin d) ℝ, Qᵀ * Q = 1 ∧ ∀ w : Fin d → ℝ, Q *ᵥ w ∈ V := by
  let e := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := V.map e.symm.toLinearMap
  have hW : finrank ℝ W = finrank ℝ V := LinearEquiv.finrank_map_eq e.symm V
  have hWV (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ W) : e x ∈ V := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (e.apply_symm_apply y).symm ▸ hy
  let b := stdOrthonormalBasis ℝ W
  let g : Fin d → Fin (finrank ℝ W) := Fin.castLE (hW ▸ h)
  let Q : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i k => (b (g k) : EuclideanSpace ℝ (Fin m)) i
  have hin (k l : Fin d) : ∑ i, Q i k * Q i l = if k = l then 1 else 0 := by
    have h1 := orthonormal_iff_ite.mp b.orthonormal (g k) (g l)
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have h2 : (g k = g l) ↔ k = l := (Fin.castLE_injective _).eq_iff
    rw [← if_congr h2 rfl rfl, ← h1]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Q, ?_, fun w => ?_⟩
  · ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hin k l
  · have h1 : Q *ᵥ w = ∑ k, w k • fun i => Q i k := by
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h1]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hWV _ (b (g k)).2)

theorem col_mem {V : Relations m} {Q : Matrix (Fin m) (Fin d) ℝ} (h : ∀ w : Fin d → ℝ, Q *ᵥ w ∈ V)
    (k : Fin d) : (fun i => Q i k) ∈ V := by
  have := h (Pi.single k 1)
  rwa [Matrix.mulVec_single_one] at this

end FiniteMath.Verification.ExpansionReduceSteps
end
