module

public import Review.ExpansionProof.WindowMarkedDefs
public import Review.ExpansionProof.GainMultiplicity
public import Review.ExpansionProof.LiftGainWindow
public import Review.ExpansionProof.WindowUpperSum

@[expose] public section

/-! # Exact decomposition of the discarded contributions -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window.UpperBounds

open Finset Filter Real Core Correction
open scoped Classical

variable {m n d j : ℕ} {sharp : Bool} {V : Space m}

def retained (sharp : Bool) (m d : ℕ) : Finset (Space m) :=
  (Leaders.large m d ∪ Leaders.middle m d) ∪ (if sharp then Leaders.sharp m else ∅)

def omitted (sharp : Bool) (m d : ℕ) : Finset (Space m) :=
  spanned m d \ retained sharp m d

def unmarked (m d : ℕ) : Finset (Space m) :=
  ((principal m d).filter (fun V => signSpan V ≠ V)).filter (fun V => gain V ≠ 2)

def copyCoeff (e : ℝ) (W : Space m) : ℝ := e - r W - (extra W).card

theorem omitted_eligible (hd : 0 < d) (hs : sharp = true → d = 2)
    (hV : V ∈ omitted sharp m d) : eligible sharp d V := by
  obtain ⟨hv, hnot⟩ := mem_sdiff.mp hV
  have h := mem_spanned.mp hv
  refine ⟨closed_of_sign h.1, h.2.2, discarded_spanned hd hv ?_ ?_ hs ?_⟩
  · exact fun h => hnot (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h))))
  · exact fun h => hnot (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h))))
  · intro ht h
    exact hnot (mem_union.mpr (Or.inr (by simpa only [ite_eq_left ht] using h)))

theorem unmarked_eligible (hd : 0 < d) (hv : V ∈ unmarked m d) :
    eligible sharp d V := by
  obtain ⟨hv', hn⟩ := mem_filter.mp hv
  obtain ⟨hp, he⟩ := mem_filter.mp hv'
  have hw := copies_of_nonspanning hp he
  have hx := (extra_iff hw).mpr ⟨hp, he, rfl⟩
  obtain ⟨hd', hg⟩ := extra_unmarked hd hw hx hn
  obtain ⟨hs, hs'⟩ := extra_support hw hx
  exact ⟨(mem_principal.mp hp).1, extra_fair hw hx, hs, by omega,
    Or.inl ⟨hs', hg.trans (by norm_num), fun _ _ => hg⟩⟩

theorem copies_eligible (h : V ∈ copies m d) : eligible sharp d V := by
  obtain ⟨hs, hs'⟩ := copies_support h
  refine ⟨closed_copies h, fair_copies h, hs, fun _ => copies_gain h, Or.inl ⟨hs', ?_, ?_⟩⟩
  · rw [copies_gain h]
    norm_num
  · exact fun _ _ => (copies_gain h).le.trans zero_le_one

private theorem sum_omitted (hs : sharp = true → d = 2) (f : Space m → ℝ) :
    (∑ V ∈ omitted sharp m d, f V) = (∑ V ∈ spanned m d, f V) -
      ((∑ V ∈ Leaders.large m d, f V) + (∑ V ∈ Leaders.middle m d, f V) +
        (if sharp then ∑ V ∈ Leaders.sharp m, f V else 0)) := by
  have hsub : retained sharp m d ⊆ spanned m d := by
    intro V hV
    rcases mem_union.mp hV with h | h
    · rcases mem_union.mp h with h | h
      · exact (Leaders.mem_large.mp h).1
      · exact (Leaders.mem_middle.mp h).1
    · split at h
      · rename_i ht
        rw [hs ht]
        exact (Leaders.mem_sharp.mp h).1
      · simp at h
  rw [omitted, sum_sdiff_eq_sub hsub]
  congr 1
  unfold retained
  have hdis := Leaders.disjoint_large_middle m d
  by_cases ht : sharp = true
  · have hsharp : Disjoint (Leaders.large m d ∪ Leaders.middle m d) (Leaders.sharp m) := by
      refine disjoint_left.mpr fun V hV hv => ?_
      have h₁ := (Leaders.mem_sharp.mp hv).2.1
      have h₂ := hs ht
      rcases mem_union.mp hV with h | h
      · have := (Leaders.mem_large.mp h).2
        omega
      · have := (Leaders.mem_middle.mp h).2.1
        omega
    rw [ite_eq_left ht, ite_eq_left ht, sum_union hsharp, sum_union hdis]
  · simp only [ite_eq_right ht, union_empty, sum_union hdis, add_zero]

private theorem sum_unmarked (d : ℕ) (f : Space m → ℝ) :
    (∑ V ∈ unmarked m d, f V) = (∑ W ∈ copies m d, ∑ V ∈ extra W, f V) -
      ∑ W ∈ copies m d, ∑ V ∈ marked W, f V := by
  rw [unmarked, sum_filter, ← sum_extra, ← sum_sub_distrib]
  refine sum_congr rfl fun W _ => ?_
  rw [marked, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun V _ => ?_
  by_cases h : gain V = 2 <;> simp [h]

/-- All copies receive the negative contribution of each of their extra
directions, including the marked ones whose positive term is retained. -/
theorem correction_sub_approx (hs : sharp = true → d = 2) (j n : ℕ) (ρ δ e : ℝ) :
    correction d j (n-j) n ρ δ e - approx sharp d j n ρ δ =
      c j * ((∑ V ∈ omitted sharp (n-j) d, power n ρ δ V) +
        (∑ W ∈ copies (n-j) d, copyCoeff e W * power n ρ δ W) +
        (∑ V ∈ unmarked (n-j) d, power n ρ δ V)) +
      (if j = 1 then ∑ W ∈ copies n d, power (n-j) ρ δ W else 0) := by
  rw [sum_omitted hs, sum_unmarked]
  unfold correction approx main markedSum sharpTerm copyCoeff
  simp only [sub_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  by_cases ht : sharp = true
  · simp only [ite_eq_left ht]
    ring
  · simp only [ite_eq_right ht]
    ring

end FiniteMath.Boundary.Expansion.Window.UpperBounds
end
