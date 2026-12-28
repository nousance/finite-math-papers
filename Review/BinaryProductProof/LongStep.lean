module

public import Review.BinaryProductProof.LongBase
public import Review.BinaryProductProof.LongGeometry
public import Review.BinaryProductProof.LongWidth
public import Review.BinaryProductProof.LongParameters

@[expose] public section

/-! # The projection above the dense interval -/

noncomputable section
namespace SignProjection.Length

open Finset Spectrum Hierarchy
open scoped Classical

variable {S : System} {D : Cut} {h t : ℕ}

lemma Candidate.tall (p : Candidate S h t) : (h+2)*3*2^(h-2) ≤ S.a*S.b :=
  (le_max_left _ _).trans p.big

lemma Candidate.large (p : Candidate S h t) : h+2 ≤ S.b := by
  have := (last_range p.size).2
  have := p.range
  have := p.wide
  omega

lemma Candidate.projection (p : Candidate D.S h t) : D.agree.rank = h := by
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  have size := p.size
  have rank := p.rank
  by_contra ne
  have low : 2*(D.a₀*D.c) ≤ (h-1)*H h := D.agree.zero_bound (by omega)
  have bound : D.S.a*D.S.b ≤ 2*(D.a₀*D.c)+2*(D.a₁*D.x) := by
    rw [D.a_eq,D.b_eq,D.c_eq]
    nlinarith only [Nat.mul_le_mul_right D.y D.a_le]
  have big := p.tall
  have step : H h = 2^(h-2)*2 := pow_step (by omega : 1 ≤ h-1)
  have cap := changed_pairs (D := D) size rank
  have eq := congrArg (· * H h) (show h = h-1+1 by omega)
  rw [step] at cap eq low
  nlinarith only [low,bound,cap,big,eq,Nat.zero_le (h*2^(h-2)),show 0 < 2^(h-2) by positivity]

lemma Candidate.far (v : Active h t) (p : Candidate S h t) :
    2*width h t < S.a := by
  have hs := p.size
  have step : H h = 2^(h-2)*2 := pow_step (by omega : 1 ≤ h-1)
  have small := v.small
  rw [step] at small
  by_contra! no
  nlinarith only [p.tall,small,Nat.mul_le_mul no (v.cap p),Nat.zero_le (2^(h-2))]

lemma Candidate.active (p : Candidate S h t) (big : 3 ≤ t) : Active h t := by
  have e := p.range
  unfold last at e
  exact ⟨big,by omega⟩

lemma strong_width (p : 5 ≤ h) (rank : S.rank ≤ h+1) (large : h+2 ≤ S.b)
    (cap : t+2 ≤ h) (high : limit h t < S.a*S.b) : 2*h-t < S.b := by
  by_contra! le
  have val := (Boundary.below S p rank (by omega)).trans (Boundary.endpoints p large le)
  rw [Boundary.lower_end p,Boundary.value,show 2*h-(2*h-t) = t by omega] at val
  exact high.not_ge val

end SignProjection.Length
