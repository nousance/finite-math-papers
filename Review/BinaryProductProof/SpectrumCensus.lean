module

public import Review.BinaryProductProof.SpectrumWord

@[expose] public section

/-!
# Counting matrices with a fixed exceptional row set

Codes correspond to matrices equipped with a label. The projection
theorem makes the number of labels constant and positive, so forgetting
the label both proves finiteness and gives the multiplicity of each matrix.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

/-- Matrices above the cutoff with a specified minimal deletion set. -/
def sector (I J : Type) [Fintype I] [Fintype J] (E : Finset I) (h : ℕ) :=
  {A : Matrix I J ℝ | High A h ∧ Minimal A E}

private def matching {X Y : Type} (R : X → Y → Prop)
    (f : ∀ x, ∃! y, R x y) (g : ∀ y, ∃! x, R x y) : X ≃ Y where
  toFun x := (f x).exists.choose
  invFun y := (g y).exists.choose
  left_inv x := (g _).unique (g _).exists.choose_spec (f x).exists.choose_spec
  right_inv y := (f _).unique (f _).exists.choose_spec (g y).exists.choose_spec

variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ} {E : Finset I} {z : I}

private def Presents (a : ↥E) (d : Code E J h)
    (x : Σ A : sector I J E h, Label A.val E h) : Prop :=
  d.decode a = x.1.val ∧ Aligned x.1.val a d x.2

/-- For a fixed anchor, each matrix accounts for exactly one code per label. -/
theorem count_fibre (hz : z ∈ E) (r : RangeOK E J h)
    (sound : ∀ d : Code E J h, High (d.decode z) h ∧ Minimal (d.decode z) E)
    (labels : ∀ d : Code E J h, ∃! L : Label (d.decode z) E h, Aligned (d.decode z) z d L)
    (complete : ∀ A : Matrix I J ℝ, High A h → Minimal A E → ∀ L : Label A E h,
      ∃! d : Code E J h, d.decode z = A ∧ Aligned A z d L) :
    (sector I J E h).Finite ∧
    h.factorial * 2^(h+1) * (sector I J E h).ncard =
      (2*h).descFactorial (Fintype.card J) * (H h).descFactorial (Fintype.card I - E.card) *
        2^(Fintype.card I + Fintype.card J) := by
  let a : ↥E := ⟨z,hz⟩
  have forward (d : Code E J h) : ∃! x, Presents a d x := by
    obtain ⟨L,al,uniq⟩ := labels d
    refine ⟨⟨⟨d.decode z,sound d⟩,L⟩,⟨rfl,al⟩,?_⟩
    rintro ⟨⟨A,p⟩,M⟩ ⟨eq,am⟩
    change d.decode z = A at eq
    subst A
    rw [uniq M am]
  let e := matching (Presents a) forward
    (fun x => complete x.1.val x.1.property.1 x.1.property.2 x.2)
  have size (A : sector I J E h) :
      Fintype.card (Label A.val E h) = h.factorial * 2^(h+1) :=
    label_card A.val E h (A.property.1.projection r.small A.property.2.1).2
  have onto : Function.Surjective (fun d => (e d).1) := by
    intro A
    have pos : 0 < Fintype.card (Label A.val E h) := by rw [size]; positivity
    obtain ⟨L⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨d,hd⟩ := e.surjective ⟨A,L⟩
    exact ⟨d,congrArg Sigma.fst hd⟩
  let _ := Fintype.ofSurjective _ onto
  refine ⟨Set.toFinite _,?_⟩
  rw [← code_card E J h (by have := r.size; omega),Fintype.card_congr e,Fintype.card_sigma]
  simp only [size,sum_const,card_univ,Nat.nsmul_eq_mul,Set.fintypeCard_eq_ncard,mul_comm]

end SignProjection.Spectrum
end
