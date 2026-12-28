module

public import Review.BinaryProductProof.Spectrum

@[expose] public section

/-! # Deletion at every scale, using both orientations on each side -/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

/-- The maximum of the two possible endpoint products. -/
abbrev limit (h t : ℕ) := cutoff h t

def scale (t : ℕ) := (t+1)/2

def width (h t : ℕ) := 2^(scale t) * (h - scale t + 1)

def last (h : ℕ) := max 2 (h/2-2)

/-- Columns left without a partner after deleting E. -/
def lonely (S : System) (E : Finset S.I) :=
  S.B.filter fun f => ∀ g ∈ S.B, restrict Eᶜ g = restrict Eᶜ f → g = f

/-- One set witnesses all the coincidences. Each projective type
contributes two indices, one for each orientation. -/
def Covered (S : System) (t : ℕ) : Prop :=
  ∃ E : Finset S.I, #E ≤ 2^t ∧ #(lonely S E) ≤ 2*(t-1)

structure Active (h t : ℕ) : Prop where
  min : 3 ≤ t
  room : 2*t+4 ≤ h

structure Candidate (S : System) (h t : ℕ) : Prop where
  size : 5 ≤ h
  pos : 1 ≤ t
  range : t ≤ last h
  rank : S.rank ≤ h+1
  order : S.b ≤ S.a
  wide : 2*h-t < S.b
  big : limit h t ≤ S.a*S.b

structure Step (D : Cut) (h t : ℕ) : Prop extends Candidate D.S h t where
  projected : D.agree.rank = h
  singles : t ≤ D.y

/-- Dimension and distance estimates before any use of saturation. -/
structure Geometry (D : Cut) (h : ℕ) : Prop where
  enough : h ≤ D.p + D.y
  changed : D.a₁ ≤ 2^(h-D.p)
  ratio : 2 ≤ D.x → 2*D.a₁ ≤ D.a₀
  paired : D.a₀*D.x ≤ D.p*H h

end SignProjection.Length
