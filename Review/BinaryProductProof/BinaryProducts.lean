module

public import Review.BinaryProductProof.Hierarchy

@[expose] public section

/-!
# Stability for binary scalar products

Kupavskii and Tsarev, Conjecture 1 (European Journal of Combinatorics
135, 104376 and arXiv:2404.17933v1, p. 3). Both size comparisons are
multiplied by two, including at level zero. Finiteness follows from
the hypotheses. Neither set has to contain the origin.
-/

noncomputable section
namespace SignProjection

open Finset
open scoped Classical

variable {d : ℕ}

theorem finite_binary {A B : Set (Fin d → ℝ)}
    (hb : Submodule.span ℝ B = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1) :
    A.Finite := by
  obtain ⟨T,sub,_,span,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ B
  let code (u : A) (v : T) : Bool := decide (u.val ⬝ᵥ v.val = 1)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro u w eq
  apply Subtype.ext
  apply coordinates_unique T (span.trans hb)
  intro v hv
  have eqv := congrFun eq ⟨v,hv⟩
  change decide (u.val ⬝ᵥ v = 1) = decide (w.val ⬝ᵥ v = 1) at eqv
  rcases pairing _ u.property v (sub hv) with hu|hu <;>
    rcases pairing _ w.property v (sub hv) with hw|hw <;> simp [hu,hw] at eqv ⊢

theorem binary_hierarchy (A B : Finset (Fin d → ℝ))
    (ha : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hb : Submodule.span ℝ (B : Set (Fin d → ℝ)) = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1)
    (k : ℕ) (hk : k ≤ d)
    (largeA : 2^k*(d-k+2) < 2*#A) (largeB : 2^k*(d-k+2) < 2*#B) :
    #A * #B ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  obtain ⟨U,V,M,ua,vb,signed,row,col,rank⟩ := binary_reduction A B ha hb pairing
  have e : d+1-k = d-k+1 := by omega
  have threshold : (d+1-k+1)*2^k = 2^k*(d-k+2) := by rw [e,Nat.mul_comm]
  have bound := sign_hierarchy M signed row col (d+1) k (by omega) rank
    (by rw [threshold,Fintype.card_coe]; omega) (by rw [threshold,Fintype.card_coe]; omega)
  rw [Fintype.card_coe,Fintype.card_coe,e,Nat.add_sub_cancel] at bound
  apply (Nat.mul_le_mul ua vb).trans
  convert bound using 1
  ring

/-- Conjecture 1 in *Stability for binary scalar products*. -/
theorem kupavskii_tsarev (A B : Set (Fin d → ℝ))
    (ha : Submodule.span ℝ A = ⊤)
    (hb : Submodule.span ℝ B = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1)
    (k : ℕ) (hk : k ≤ d)
    (largeA : 2^k*(d-k+2) < 2*A.ncard)
    (largeB : 2^k*(d-k+2) < 2*B.ncard) :
    A.ncard * B.ncard ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  have fa := finite_binary hb pairing
  have fb := finite_binary (A:=B) ha (by
    intro v hv u hu
    rw [dotProduct_comm v u]
    exact pairing u hu v hv)
  rw [Set.ncard_eq_toFinset_card A fa] at largeA ⊢
  rw [Set.ncard_eq_toFinset_card B fb] at largeB ⊢
  exact binary_hierarchy fa.toFinset fb.toFinset
    (by rwa [fa.coe_toFinset]) (by rwa [fb.coe_toFinset])
    (by simpa only [fa.mem_toFinset,fb.mem_toFinset]) k hk largeA largeB

end SignProjection
