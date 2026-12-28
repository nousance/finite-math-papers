module

public import Review.BinaryProductProof.LongStep
public import Review.BinaryProductProof.LongGain
public import Review.BinaryProductProof.LongLift
public import Review.BinaryProductProof.LongCancel
public import Review.BinaryProductProof.LongRetained

@[expose] public section

/-! # A common deletion set at every scale

The rank descends by one and the exponent by two. To lift a common
deletion set one must pay for all rows lost at the current cut.
Three-value cancellation shows that these rows take at most three
quarters of the current budget. -/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {D : Cut} {h t : ℕ} {S : System}

def Induction (h : ℕ) : Prop :=
  ∀ (S : System) (t : ℕ), 5 ≤ h → 1 ≤ t → t+2 ≤ h → S.rank ≤ h+1 →
    S.b ≤ S.a → h+2 ≤ S.b → limit h t < S.a*S.b → Covered S t

lemma Covered.mono {u : ℕ} (base : Covered S u) (h : u ≤ t) : Covered S t := by
  obtain ⟨E,small,few⟩ := base
  exact ⟨E,small.trans (Nat.pow_le_pow_right (by decide) h),by omega⟩

/-- A projected coincidence gives a short support on the original rows. -/
private theorem recover (v : Active h t) (p : Step D h t) (prev : Covered D.agree (t-2)) :
    Covered D.S t := by
  obtain ⟨E,small,few⟩ := prev
  have many : t-2-1 < D.agree.b := by
    change t-2-1 < D.c
    rw [D.c_eq]
    have := p.singles
    have := v.min
    omega
  obtain ⟨f,hf,g,hg,ne,off⟩ := exists_mate few many
  have hs : #E ≤ 2*2^(t-3) := by
    rw [← pow_succ', show t-3+1 = t-2 by have := v.min; omega]
    exact small
  obtain ⟨w,mem,nz,short⟩ := cancel D E hs f hf g hg ne off
  have slack := (Nat.mul_le_mul_left _ (v.cap p.toCandidate)).trans_lt v.slack
  have loss := small_loss p.size p.rank ((le_max_left _ _).trans p.big) slack w mem nz short
  exact lift_cover v loss E small few

private lemma descend_cover (ih : Induction (h-1)) (v : Active h t)
    (p : Step D h t) (g : Geometry D h) : Covered D.S t := by
  have ht := v.min
  have room := v.room
  have c := p.agree_large
  have bound := v.cap p.toCandidate
  have high : limit (h-1) (t-2) < D.a₀*D.c :=
    Nat.lt_of_mul_lt_mul_left ((descend v).trans_le (p.big.trans (no_gain v p g)))
  have order : D.c ≤ D.a₀ := by
    have := p.toCandidate.far v
    have := D.a_le
    have := D.a_eq
    have := D.b_eq
    have := D.c_eq
    omega
  exact recover v p (ih D.agree (t-2) (by omega) (by omega) (by omega)
    (by have := p.projected; omega) order (show h-1+2 ≤ D.c by omega) high)

lemma Candidate.cover (p : Candidate S h t) (strict : t ≤ 2 → limit h t < S.a*S.b)
    (ih : Induction (h-1)) : Covered S t := by
  obtain ⟨D,rfl⟩ := S.has_cut (by have := p.large; omega)
  have g := geometry p.size p.rank p.projection
  by_cases short : D.y < t
  · exact local_cover g short
  have step : Step D h t := ⟨p,p.projection,by omega⟩
  by_cases small : t ≤ 2
  · exact ((strict small).not_ge (base_loss step g small)).elim
  exact descend_cover ih (p.active (by omega)) step g

theorem all_scales (h : ℕ) : Induction h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro S t size pos room rank order large high
    let u := min t (last h)
    have eq : limit h u = limit h t := capped size pos room
    have le : u ≤ t := min_le_left _ _
    have q : limit h u < S.a*S.b := eq.trans_lt high
    have up := (last_range size).1
    have candidate : Candidate S h u :=
      ⟨size, by unfold u; omega, min_le_right _ _, rank, order,
        strong_width size rank large (by omega) q, q.le⟩
    exact (candidate.cover (fun _ => q) (ih (h-1) (by omega))).mono le

end SignProjection.Length
