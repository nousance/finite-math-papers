module

public import Review.BinaryProductProof.SpectrumTotal

@[expose] public section

/-! # The labelled count in closed form -/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {h e : ℕ}

theorem slot_factor {a b : ℕ} (hs : 5 ≤ h) (cols : b = 2*h-1 ∨ b = 2*h) :
    (2*h).descFactorial b * 2^(a+b) =
      h.factorial * 2^(h+1) * (b.factorial / (b-h).factorial * 2^(a+h-1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h by omega)
  have full : (2*(n+1)).factorial = (2*(n+1)) * (2*n+1).factorial := by
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ]
  rcases cols with rfl | rfl
  · rw [show 2*(n+1)-1 = 2*n+1 by omega, show 2*n+1-(n+1) = n by omega,
      show a+(n+1)-1 = a+n by omega]
    have d : (2*(n+1)).descFactorial (2*n+1) = (2*(n+1)).factorial := by
      have := Nat.factorial_mul_descFactorial (show 2*n+1 ≤ 2*(n+1) by omega)
      rwa [show 2*(n+1)-(2*n+1) = 1 by omega, Nat.factorial_one, one_mul] at this
    have q : n.factorial * ((2*n+1).factorial / n.factorial) = (2*n+1).factorial :=
      Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))
    have e : 2^(a+(2*n+1)) * 2 = 2^(n+1+1) * 2^(a+n) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [d, full, Nat.factorial_succ n]
    generalize (2*n+1).factorial / n.factorial = z at *
    rw [← q]
    calc 2*(n+1)*(n.factorial*z)*2^(a+(2*n+1))
        = (n+1)*(n.factorial*z)*(2^(a+(2*n+1))*2) := by ring
      _ = (n+1)*n.factorial*2^(n+1+1)*(z*2^(a+n)) := by rw [e]; ring
  · rw [Nat.descFactorial_self, show 2*(n+1)-(n+1) = n+1 by omega,
      show a+(n+1)-1 = a+n by omega]
    have q : (n+1).factorial * ((2*(n+1)).factorial / (n+1).factorial) = (2*(n+1)).factorial :=
      Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))
    have e : 2^(a+2*(n+1)) = 2^(n+1+1) * 2^(a+n) := by
      rw [← pow_add]; congr 1; omega
    generalize (2*(n+1)).factorial / (n+1).factorial = z at *
    rw [e, ← q]; ring

theorem closed_count (hs : 5 ≤ h) (cols : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    (hi : cutoff h 2 < Fintype.card I * Fintype.card J) (low : 1 ≤ e) (small : e ≤ 2)
    (one : Fintype.card J = 2*h → e = 1) :
    (family I J h e).ncard =
      (Fintype.card I).choose e * ((Fintype.card J).factorial / (Fintype.card J - h).factorial) *
        2^(Fintype.card I + h - 1) * (H h).descFactorial (Fintype.card I - e) := by
  have t := (total_count (I := I) (J := J) hs cols hi low small one).2
  have f := slot_factor (a := Fintype.card I) hs cols
  refine Nat.eq_of_mul_eq_mul_left (show 0 < h.factorial * 2^(h+1) by positivity) ?_
  rw [t]
  calc (Fintype.card I).choose e * ((2*h).descFactorial (Fintype.card J) *
        (H h).descFactorial (Fintype.card I - e) * 2^(Fintype.card I + Fintype.card J))
      = (Fintype.card I).choose e * (H h).descFactorial (Fintype.card I - e) *
        ((2*h).descFactorial (Fintype.card J) * 2^(Fintype.card I + Fintype.card J)) := by ring
    _ = _ := by rw [f]; ring

end SignProjection.Spectrum
