module

public import Review.BinaryProductProof.SpectrumCode

@[expose] public section

/-!
# Normalizing ordinary words and counting the choices

Separate the sign at position zero from each ordinary row. What remains
is one normalized word. The labelled code count then uses two independent
injections and a sign at every row and column. Labels use one permutation,
one sign for each projected class and one sign at the distinguished row.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {h : ℕ}

/-- Restore a common sign to a word whose zeroth bit has been fixed. -/
private def restore (w : Bool × Word h) (i : Fin h) : Bool := w.1 ^^ w.2.val i

private lemma restore_bijective (hs : 1 ≤ h) :
    Function.Bijective (restore (h := h)) := by
  let z : Fin h := ⟨0,hs⟩
  constructor
  · intro u v he
    have hz : u.1 = v.1 := by
      simpa only [restore,u.2.property z rfl,v.2.property z rfl,Bool.xor_false] using
        congrFun he z
    refine Prod.ext hz (Subtype.ext (funext fun i => ?_))
    simpa only [restore,hz,Bool.xor_right_inj] using congrFun he i
  · intro x
    refine ⟨(x z,⟨fun i => x z ^^ x i,?_⟩),?_⟩
    · intro i hi
      rw [show i = z from Fin.ext hi]
      exact Bool.xor_self _
    · funext i
      change (x z ^^ (x z ^^ x i)) = x i
      rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

lemma word_card (h : ℕ) (hs : 1 ≤ h) : Fintype.card (Word h) = H h := by
  have he := Fintype.card_congr (Equiv.ofBijective restore (restore_bijective hs))
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at he
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [he,H,← pow_succ',Nat.sub_add_cancel hs]

lemma word_normalize (hs : 1 ≤ h) (x : Fin h → ℝ) (hx : ∀ i, IsSign (x i)) :
    ∃! w : Bool × Word h, ∀ i, turn w.1 (turn (w.2.val i) 1) = x i := by
  choose b hb using fun i => Model.bit_surj (hx i)
  obtain ⟨w,hw⟩ := (restore_bijective hs).surjective b
  have he (i : Fin h) : turn w.1 (turn (w.2.val i) 1) = x i := by
    rw [turn_product]
    change Model.bit (restore w i) = x i
    rw [hw,hb]
  refine ⟨w,he,fun v hv => (restore_bijective hs).injective ?_⟩
  funext i
  have hi := (hv i).trans (he i).symm
  rw [turn_product,turn_product] at hi
  exact Witness.turn_inj hi

variable {I J : Type} [Fintype I] [Fintype J]

lemma code_card (E : Finset I) (J : Type) [Fintype J] (h : ℕ) (hs : 1 ≤ h) :
    Fintype.card (Code E J h) = (2*h).descFactorial (Fintype.card J) *
      (H h).descFactorial (Fintype.card I - E.card) * 2^(Fintype.card I + Fintype.card J) := by
  simp only [Code,Slots,Outside,Fintype.card_prod,Fintype.card_embedding_eq,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    card_compl,word_card h hs,Nat.mul_comm h 2,pow_add,Nat.mul_assoc]

lemma label_card (A : Matrix I J ℝ) (E : Finset I) (h : ℕ)
    (c : Labels.count (remaining A E).transpose = h) :
    Fintype.card (Label A E h) = h.factorial * 2^(h+1) := by
  change Fintype.card (Classes A E) = h at c
  let e : Classes A E ≃ Fin h := Fintype.equivFinOfCardEq c
  unfold Label
  rw [Fintype.card_prod,Fintype.card_equiv e,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,c,pow_succ]

end SignProjection.Spectrum
end
