module

public import Review.BinaryProductProof.SpectrumArithmetic
public import Review.BinaryProductProof.SpectrumSizes
public import Review.BinaryProductProof.SpectrumWitness

@[expose] public section

/-!
# The second distinct product

The deletion cutoff is attained by a protected system. Above this
cutoff the smaller dimension must be 2h. Missing the largest product
then costs at least one whole row, and the paired construction realizes
exactly that loss.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy
open scoped Classical

private lemma survives_one {I J : Type} [Fintype I] (M : Matrix I J ℝ) :
    Survives M 1 := by
  intro E he
  rw [card_eq_zero.mp (show E.card = 0 by omega),compl_empty]
  exact M.rank_submatrix
    (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (univ : Finset I)) mem_univ) (Equiv.refl J)

private lemma cutoff_mem {h : ℕ} (hs : 5 ≤ h) : cutoff h 1 ∈ products (h+1) 1 := by
  have mem := (sharp_product (h+1) 2 1 (by omega) (.inl rfl) (by decide) (by decide)).1
  rw [Nat.add_sub_cancel,show h+1-3 = h-2 by omega,show h+1-2 = h-1 by omega] at mem
  obtain ⟨I,J,fi,fj,M,sign,row,col,rank,large,order,_,eq⟩ := mem
  exact ⟨I,J,fi,fj,M,sign,row,col,rank,large,order,survives_one M,eq⟩

private lemma one_short_mem {h : ℕ} (hs : 5 ≤ h) : 2*h*H h ∈ products (h+1) 1 := by
  have growth := Boundary.growth hs
  obtain ⟨I,J,fi,fj,M,sign,row,col,rank,ha,hb⟩ :=
    attain_sizes (a := H h) hs (.inr rfl) (by omega) (Nat.le_add_right _ _)
  exact ⟨I,J,fi,fj,M,sign,row,col,rank,by omega,by omega,survives_one M,
    by rw [ha,hb,Nat.mul_comm]⟩

private lemma cutoff_lt_top {h : ℕ} (hs : 5 ≤ h) : cutoff h 1 < 2*h*(H h+1) := by
  have bound := gap hs
  have : 0 < 2^h := by positivity
  omega

/-- Products above the first cutoff lie on the widest progression. -/
private lemma above_first {h p : ℕ} (hs : 5 ≤ h) (hp : p ∈ products (h+1) 1)
    (above : cutoff h 1 < p) : ∃ a, a ≤ H h + 1 ∧ p = 2*h*a := by
  obtain ⟨I,J,fi,fj,M,sign,row,col,rank,large,order,_,rfl⟩ := hp
  have high : High M h :=
    ⟨hs,sign,row,col,rank,large,order,(cut_mono hs).trans_lt above⟩
  obtain ⟨hb,cap⟩ := high.sizes
  rcases hb with hb|hb
  · rw [hb,show 2*h-(2*h-1) = 1 by omega] at cap
    rw [hb,Nat.mul_comm] at above
    exact (above.not_ge ((Nat.mul_le_mul_left _ cap).trans (le_max_right _ _))).elim
  · rw [hb,Nat.sub_self,pow_zero] at cap
    exact ⟨Fintype.card I,cap,by rw [hb,Nat.mul_comm]⟩

/-- The strict upper threshold in the runner-up problem is attained. -/
theorem largest_product (h : ℕ) (hs : 5 ≤ h) :
    IsGreatest (products (h+1) 1) (2*h*(H h+1)) := by
  constructor
  · have mem := Witness.attain hs (m := 0) (l := 1) (by omega) le_rfl (by decide)
    simpa [Boundary.value] using mem
  · intro p hp
    rcases le_or_gt p (cutoff h 1) with small|above
    · exact small.trans (cutoff_lt_top hs).le
    obtain ⟨a,cap,rfl⟩ := above_first hs hp above
    exact Nat.mul_le_mul_left _ cap

/-- The exact maximum after excluding the largest product, allowing
every reduced matrix of the prescribed rank and sizes above the rank. -/
theorem second_largest (h : ℕ) (hs : 5 ≤ h) :
    IsGreatest {p : ℕ | p ∈ products (h+1) 1 ∧ p < 2*h*(H h+1)}
      (max (cutoff h 1) (2*h*H h)) := by
  refine ⟨⟨?_,max_lt_iff.mpr ⟨cutoff_lt_top hs,?_⟩⟩,?_⟩
  · exact (max_choice _ _).elim (fun e => e.symm ▸ cutoff_mem hs)
      (fun e => e.symm ▸ one_short_mem hs)
  · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)
  · rintro p ⟨hp,below⟩
    rcases le_or_gt p (cutoff h 1) with small|above
    · exact small.trans (le_max_left _ _)
    obtain ⟨a,_,rfl⟩ := above_first hs hp above
    have ha := Nat.le_of_lt_add_one (Nat.lt_of_mul_lt_mul_left below)
    exact (Nat.mul_le_mul_left _ ha).trans (le_max_right _ _)

/-- The loss of one row wins strictly starting at rank eight. -/
theorem cutoff_lt_one_short {h : ℕ} (hs : 7 ≤ h) : cutoff h 1 < 2*h*H h := by
  have step : H h = 2^(h-2)*2 := pow_step (by omega : 1 ≤ h-1)
  apply max_lt_iff.mpr
  constructor
  · rw [step]
    have pos : 0 < 2^(h-2) := by positivity
    nlinarith only [pos,Nat.mul_le_mul_right (2^(h-2)) hs]
  · have grow := Boundary.growth (show 5 ≤ h-1 by omega)
    have prev : H h = H (h-1)*2 := step
    have gap : 4*h < H h := by omega
    rw [pow_one]
    nlinarith only [gap,congrArg (· * (H h+2)) (show 2*h = 2*h-1+1 by omega)]

/-- At rank six the deletion cutoff wins, at rank seven the two
candidates tie, and at higher ranks the one-row loss gives the answer. -/
theorem second_largest_crossover (h : ℕ) (hs : 5 ≤ h) :
    IsGreatest {p : ℕ | p ∈ products (h+1) 1 ∧ p < 2*h*(H h+1)}
      (if h = 5 then 168 else if h = 6 then 384 else 2*h*H h) := by
  have best := second_largest h hs
  by_cases big : 7 ≤ h
  · rw [max_eq_right (cutoff_lt_one_short big).le] at best
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact best
  · interval_cases h <;> exact best

end SignProjection.Spectrum
end
