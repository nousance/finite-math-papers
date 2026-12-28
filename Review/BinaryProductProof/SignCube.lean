module

public import Review.BinaryProductProof.ClosestPair
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A three-quarters threshold for signs

Flipping one bit twice gives the original vertex. A set occupying
more than half the cube therefore contains an edge in each direction.
On a denser set, more than half the vertices have their partner.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

variable {U : Type} [Fintype U]

def cube (U : Type) [Fintype U] : Finset (U → ℝ) :=
  (univ : Finset (U → Bool)).image (fun bits i => if bits i then 1 else -1)

@[simp] lemma mem_cube {v : U → ℝ} : v ∈ cube U ↔ ∀ i, IsSign (v i) := by
  constructor
  · intro h i
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    cases e : b i <;> simp [IsSign,e]
  · intro h
    refine mem_image.mpr ⟨fun i => decide (v i = 1), mem_univ _, ?_⟩
    funext i
    simp only [decide_eq_true_eq]
    split
    · exact ‹v i = 1›.symm
    · exact ((h i).resolve_left ‹v i ≠ 1›).symm

@[simp] lemma card_cube : #(cube U) = 2 ^ Fintype.card U := by
  unfold cube
  rw [card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_bool]
  intro f g h
  funext i
  have := congrFun h i
  cases a : f i <;> cases b : g i <;> first | rfl | norm_num [a,b] at this

def flip (i : U) (v : U → ℝ) := fun j => if j = i then -v j else v j

omit [Fintype U] in
@[simp] lemma flip_flip (i : U) (v : U → ℝ) : flip i (flip i v) = v := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

omit [Fintype U] in
lemma flip_inj (i : U) : Function.Injective (flip i) :=
  (show Function.Involutive (flip i) from flip_flip i).injective

lemma flip_mem {v : U → ℝ} (hv : v ∈ cube U) (i : U) : flip i v ∈ cube U := by
  apply mem_cube.mpr
  intro j
  unfold flip
  split
  · rcases mem_cube.mp hv j with e|e <;> simp [IsSign, e]
  · exact mem_cube.mp hv j

def twins (i : U) (E : Finset (U → ℝ)) := E ∩ E.image (flip i)

lemma mem_twins {i : U} {v : U → ℝ} {E : Finset (U → ℝ)} :
    v ∈ twins i E ↔ v ∈ E ∧ flip i v ∈ E := by
  rw [twins,mem_inter]
  constructor
  · rintro ⟨hv, hw⟩
    obtain ⟨w,hi,rfl⟩ := mem_image.mp hw
    exact ⟨hv,by simpa using hi⟩
  · exact fun e => ⟨e.1, mem_image.mpr ⟨_,e.2,flip_flip _ _⟩⟩

lemma twins_lower (i : U) {E : Finset (U → ℝ)} (he : E ⊆ cube U) :
    2 * #E ≤ #(cube U) + #(twins i E) := by
  have sub : E ∪ E.image (flip i) ⊆ cube U := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact he h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact flip_mem (he hv) i
  have h := card_union_add_card_inter E (E.image (flip i))
  rw [card_image_of_injective _ (flip_inj i)] at h
  have h' := card_le_card sub
  unfold twins
  omega

omit [Fintype U] in
lemma flip_eq (i : U) (v : U → ℝ) :
    flip i v = v - (2*v i) • Pi.single i (1:ℝ) := by
  funext j
  by_cases h : j = i
  · simp [flip, h]; ring
  · simp [flip, h]

omit [Fintype U] in
lemma map_flip (L : (U → ℝ) →ₗ[ℝ] ℝ) (i : U) (v : U → ℝ) :
    L (flip i v) = L v - 2*v i * L (Pi.single i 1) := by
  rw [flip_eq, map_sub, map_smul, smul_eq_mul]

lemma map_eq_zero (L : (U → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ i, L (Pi.single i 1) = 0) : L = 0 := by
  apply LinearMap.ext
  intro v
  have e : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  change L v = 0
  rw [e, map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul, h, smul_zero]

lemma affine_zero {E : Finset (U → ℝ)} (he : E ⊆ cube U)
    (large : #(cube U) < 2 * #E) (L : (U → ℝ) →ₗ[ℝ] ℝ) (z : ℝ)
    (ok : ∀ v ∈ E, L v + z = 0) : L = 0 ∧ z = 0 := by
  have eq : L = 0 := by
    apply map_eq_zero
    intro i
    have lower := twins_lower i he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(twins i E) by omega)
    obtain ⟨h₁,h₂⟩ := mem_twins.mp hv
    have a := ok v h₁
    have b := ok _ h₂
    rw [map_flip] at b
    have p : 2*v i * L (Pi.single i 1) = 0 := by linarith
    exact (mul_eq_zero.mp p).resolve_left
      (mul_ne_zero (by norm_num) (sign_ne_zero (mem_cube.mp (he h₁) i)))
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #E by omega)
  exact ⟨eq,by simpa [eq] using ok v hv⟩

theorem rigid {E : Finset (U → ℝ)} (he : E ⊆ cube U)
    (dense : 3 * #(cube U) < 4 * #E) (L : (U → ℝ) →ₗ[ℝ] ℝ) (z : ℝ)
    (ok : ∀ v ∈ E, IsSign (L v + z)) (nz : L ≠ 0) :
    z = 0 ∧ ∃ i : U, ∃ σ : ℝ, IsSign σ ∧ ∀ v, L v = σ * v i := by
  obtain ⟨i,hi⟩ : ∃ i, L (Pi.single i 1) ≠ 0 := by
    by_contra! h
    exact nz (map_eq_zero L h)
  let σ := L (Pi.single i 1)
  have lower := twins_lower i he
  have large : #(cube U) < 2 * #(twins i E) := by omega
  have sub : twins i E ⊆ cube U := fun v hv => he (mem_twins.mp hv).1
  have same : ∀ v ∈ twins i E, L v + z = σ * v i := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_twins.mp hv
    have ne : L v + z ≠ L (flip i v) + z := by
      rw [map_flip]
      intro e
      apply mul_ne_zero (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num)
        (sign_ne_zero (mem_cube.mp (he h₁) i))) hi
      linarith
    have h := sign_neg_of_ne (ok v h₁) (ok _ h₂) ne
    rw [map_flip] at h
    unfold σ
    linarith
  let T : (U → ℝ) →ₗ[ℝ] ℝ := L - σ • LinearMap.proj i
  obtain ⟨lt,zc⟩ := affine_zero sub large T z (fun v hv => by
    change L v - σ * v i + z = 0
    linarith [same v hv])
  refine ⟨zc, i, σ, ?_, ?_⟩
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(twins i E) by omega)
    have h := ok v (mem_twins.mp hv).1
    rw [same v hv] at h
    rcases mem_cube.mp (sub hv) i with e|e <;> rw [e] at h <;>
      rcases h with q|q <;> unfold IsSign <;> first | (left; linarith) | (right; linarith)
  · intro v
    apply sub_eq_zero.mp
    exact LinearMap.congr_fun lt v

end SignProjection
