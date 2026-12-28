module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.SpectrumRunner
public import Review.BinaryProductProof.SpectrumCount

@[expose] public section

/-! # Largest products and the intrinsic deletion witness

We allow all reduced sign matrices with both dimensions above the rank,
including those admitting additional rows or columns. -/

noncomputable section
namespace FiniteMath.Verification.ProductSpectrum

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def remaining (M : Matrix I J ℝ) (E : Finset I) :=
  M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

def Admissible (M : Matrix I J ℝ) (h : ℕ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Distinct M.row ∧ Distinct M.col ∧
  M.rank = h+1 ∧ h+1 < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I

def cutoff (h : ℕ) := max ((h+2)*3*2^(h-2)) ((2*h-2)*(2^(h-1)+4))

def Drops (M : Matrix I J ℝ) (E : Finset I) := (remaining M E).rank < M.rank

def Minimal (M : Matrix I J ℝ) (E : Finset I) : Prop :=
  Drops M E ∧ ∀ F : Finset I, F ⊂ E → ¬ Drops M F

def products (h : ℕ) : Set ℕ :=
  {p | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (M : Matrix X Y ℝ),
    Admissible M h ∧ p = Fintype.card X * Fintype.card Y}

/-- The two largest distinct products. -/
theorem extremes (h : ℕ) (hs : 5 ≤ h) :
    IsGreatest (products h) (2*h*(2^(h-1)+1)) ∧
    IsGreatest {p : ℕ | p ∈ products h ∧ p < 2*h*(2^(h-1)+1)}
      (if h = 5 then 168 else if h = 6 then 384 else 2*h*2^(h-1)) := by
  have eq : products h = SignProjection.products (h+1) 1 := by
    ext p
    constructor
    · rintro ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,size⟩
      refine ⟨X,Y,fi,fj,M,sg,hr,hc,r,s,t,?_,size⟩
      intro E he
      rw [card_eq_zero.mp (show E.card = 0 by omega),compl_empty]
      exact M.rank_submatrix
        (Equiv.subtypeUnivEquiv (p := fun i : X => i ∈ (univ : Finset X)) mem_univ)
        (Equiv.refl Y)
    · rintro ⟨X,Y,fi,fj,M,sg,hr,hc,r,s,t,_,size⟩
      exact ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,size⟩
  rw [eq]
  exact ⟨SignProjection.Spectrum.largest_product h hs,
    SignProjection.Spectrum.second_largest_crossover h hs⟩

#print axioms extremes

/-- Every pair of dimensions in the stated range occurs. -/
theorem dimensions (h a b : ℕ) (hs : 5 ≤ h) (large : h+1 < b) (order : b ≤ a)
    (high : cutoff h < a*b) :
    (∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (M : Matrix X Y ℝ),
      Admissible M h ∧ Fintype.card X = a ∧ Fintype.card Y = b) ↔
    (b = 2*h-1 ∨ b = 2*h) ∧ a ≤ 2^(h-1) + 2^(2*h-b) := by
  constructor
  · rintro ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,s,t⟩,rfl,rfl⟩
    have p : SignProjection.Spectrum.High M h := ⟨hs,sg,hr,hc,r,s,t,high⟩
    exact p.sizes
  · rintro ⟨bt,cap⟩
    have dense := (SignProjection.Spectrum.abundant (a := a) (b := b) hs (by omega) high).1
    obtain ⟨X,Y,fi,fj,M,sg,hr,hc,r,ha,hb⟩ :=
      SignProjection.Spectrum.attain_sizes (a := a) hs bt (by omega) cap
    exact ⟨X,Y,fi,fj,M,⟨sg,hr,hc,r,by omega,by omega⟩,ha,hb⟩

#print axioms dimensions

/-- Small rank losses are determined by one canonical subset of the rows. -/
theorem witness (M : Matrix I J ℝ) (h : ℕ) (hs : 5 ≤ h) (ok : Admissible M h)
    (high : cutoff h < Fintype.card I * Fintype.card J) :
    (∃! E : Finset I, E.card ≤ 2 ∧ Minimal M E) ∧
    ∀ E : Finset I, E.card ≤ 2 → Minimal M E →
      (remaining M E).rank = h ∧ (Fintype.card J = 2*h → E.card = 1) ∧
      ∀ F : Finset I, 2^(h-1)+2*(E.card+F.card) < 2*Fintype.card I →
        (Drops M F ↔ E ⊆ F) := by
  obtain ⟨sg,hr,hc,r,s,t⟩ := ok
  have p : SignProjection.Spectrum.High M h := ⟨hs,sg,hr,hc,r,s,t,high⟩
  exact ⟨p.unique,fun _ small m => ⟨(p.projection small m.1).1,(p.range_ok small m).one,
    SignProjection.Spectrum.decisive p m⟩⟩

#print axioms witness

end FiniteMath.Verification.ProductSpectrum
