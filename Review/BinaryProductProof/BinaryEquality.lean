module

public import Review.BinaryProductProof.BinaryProducts
public import Review.BinaryProductProof.Classification
public import Review.BinaryProductProof.ModelWitness

@[expose] public section

/-! # Equality for arbitrary spanning subsets of the real coordinate space -/

noncomputable section
namespace SignProjection.Model

open Hierarchy
open scoped Classical

variable {d k s : ℕ} {A B : Set (Fin d → ℝ)}

/-- The pairing table with the alphabet changed from 0,1 to +1,−1. -/
def binaryTable (A B : Set (Fin d → ℝ)) : Matrix A B ℝ :=
  Matrix.of fun u v => 1 - 2 * (u.val ⬝ᵥ v.val)

private lemma origin_left (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1)
    (hk : k ≤ d) (a : 2^k*(d-k+2) < 2*A.ncard) (b : 2^k*(d-k+2) < 2*B.ncard)
    (eq : A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1)) : 0 ∈ A := by
  by_contra no
  have span : Submodule.span ℝ (insert 0 A) = ⊤ :=
    top_unique (ha ▸ Submodule.span_mono (Set.subset_insert 0 A))
  have ea := Set.ncard_insert_of_notMem no (finite_binary hb pairing)
  have pair : ∀ u ∈ insert 0 A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1 := by
    intro u hu v hv
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · simp
    exact pairing _ hu _ hv
  have cap := kupavskii_tsarev _ _ span hb pair k hk (by omega) b
  rw [← eq,ea,add_mul,one_mul] at cap
  omega

private lemma rows_reduced (hb : Submodule.span ℝ B = ⊤) (fb : B.Finite)
    (z : 0 ∈ B) : Reduced (binaryTable A B).row := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply coordinates_unique fb.toFinset (by rwa [fb.coe_toFinset])
    intro w hw
    have h : 1-2*(x.val ⬝ᵥ w) = 1-2*(y.val ⬝ᵥ w) :=
      e ⟨w,fb.mem_toFinset.mp hw⟩
    linarith
  · intro x y e
    have h : 1-2*(x.val ⬝ᵥ 0) = -(1-2*(y.val ⬝ᵥ 0)) := e ⟨0,z⟩
    simp at h
    linarith

private lemma binary_rank (A B : Set (Fin d → ℝ)) [Fintype A] [Fintype B] :
    (binaryTable A B).rank ≤ d+1 := by
  let L : Matrix A (Option (Fin d)) ℝ := Matrix.of fun u j =>
    match j with
    | none => 1
    | some i => -2 * u.val i
  let R : Matrix (Option (Fin d)) B ℝ := Matrix.of fun j v =>
    match j with
    | none => 1
    | some i => v.val i
  have e : binaryTable A B = L * R := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_option]
    change 1 - 2 * (∑ i, u.val i * v.val i) =
      1*1 + ∑ i, -2 * u.val i * v.val i
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [e]
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

lemma product_of_match {I J : Type} [Fintype I] [Fintype J] {M : (Bool × I) → (Bool × J) → ℝ}
    (hs : 1 ≤ s) (m : Matches M s k) :
    Fintype.card I * Fintype.card J = target s k := by
  obtain ⟨u,v,_⟩ := m
  have a := Fintype.card_congr u
  have b := Fintype.card_congr v
  rw [card_points,Fintype.card_prod,Fintype.card_bool,pow_step hs] at a
  rw [card_tests,Fintype.card_prod,Fintype.card_bool] at b
  have ai : Fintype.card I = H s + k := by unfold H; omega
  have bj : Fintype.card J = s*2^k := by omega
  rw [ai,bj,target]
  ring

lemma product_of_either {I J : Type} [Fintype I] [Fintype J] {M : (Bool × I) → (Bool × J) → ℝ}
    (hs : 1 ≤ s) (m : Either M s k) :
    Fintype.card I * Fintype.card J = target s k := by
  rcases m with m|m
  · exact product_of_match hs m
  · rw [Nat.mul_comm]
    exact product_of_match hs m

theorem product_of_classified {I J : Type} [Fintype I] [Fintype J]
    {M : (Bool × I) → (Bool × J) → ℝ} (hs : 1 ≤ s) (m : Classified M s k) :
    Fintype.card I * Fintype.card J = target s k := by
  rcases m with m|⟨rfl,rfl,m⟩
  · exact product_of_either hs m
  · exact (product_of_either (by decide : 1 ≤ 3) m).trans
      (by decide : target 3 2 = target 4 1)

/-- Necessary and sufficient conditions at equality. The classification
compares the actual binary dot products after adjoining signs. -/
theorem binary_equality (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1)
    (k : ℕ) (hk : k ≤ d) (a : 2^k*(d-k+2) < 2*A.ncard)
    (b : 2^k*(d-k+2) < 2*B.ncard) :
    A.ncard * B.ncard = (2^(d-k)+k)*2^k*(d-k+1) ↔
    0 ∈ A ∧ 0 ∈ B ∧ Classified (signedTable (binaryTable A B)) (d-k+1) k := by
  have rev : ∀ v ∈ B, ∀ u ∈ A, v ⬝ᵥ u = 0 ∨ v ⬝ᵥ u = 1 := by
    intro v hv u hu
    rw [dotProduct_comm v u]
    exact pairing u hu v hv
  have fa := finite_binary hb pairing
  have fb := finite_binary ha rev
  let _ := fa.fintype
  let _ := fb.fintype
  have e : target (d-k+1) k = (2^(d-k)+k)*2^k*(d-k+1) := by
    unfold target H
    rw [Nat.add_sub_cancel]
    ring
  constructor
  · intro eq
    have za := origin_left ha hb pairing hk a b eq
    have zb := origin_left hb ha rev hk b a (by rwa [mul_comm])
    refine ⟨za,zb,?_⟩
    have tr : (binaryTable A B).transpose = binaryTable B A := by
      ext u v
      simp only [binaryTable,Matrix.transpose_apply,Matrix.of_apply,dotProduct_comm v.val u.val]
    have ht : threshold (d-k+1) k = 2^k*(d-k+2) := Nat.mul_comm _ _
    apply equality_sign _ _ (rows_reduced hb fb zb) _ (by omega)
    · exact (binary_rank A B).trans (by omega)
    · rwa [ht,Set.fintypeCard_eq_ncard]
    · rwa [ht,Set.fintypeCard_eq_ncard]
    · rwa [e,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard]
    · intro u v
      change IsSign (1 - 2*(u.val ⬝ᵥ v.val))
      rcases pairing u.val u.property v.val v.property with h|h <;> norm_num [h,IsSign]
    · change Reduced (binaryTable A B).transpose.row
      rw [tr]
      exact rows_reduced ha fa za
  · rintro ⟨_,_,m⟩
    have prod := product_of_classified (by omega : 1 ≤ d-k+1) m
    rwa [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,e] at prod

end SignProjection.Model
