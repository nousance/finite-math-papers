module

public import Review.ExpansionProof.CorrectionDefs
public import Review.ExpansionProof.ExpansionWitness

@[expose] public section

/-! # The two layers of the ternary list

Strict spaces are sign-spanned. At equality a failure to span identifies
a unique signed copy system, namely the span of all accepted signs. This
uniqueness holds for the extra spaces and is unnecessary for strict ones.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Module Finset Core
open scoped Classical

variable {m d k : ℕ} {V W : Space m}

theorem closed_of_sign (h : signSpan V = V) : closed true V :=
  le_antisymm (gridSpan_le _ _) (h.ge.trans (signSpan_le_grid true V))

theorem span_of_strict (hd : finrank ℝ V + d = m) (hf : cutoff d < fair V) :
    signSpan V = V := by
  apply span_eq_of_strict
  have he : (2 : ℕ)^m = 2^finrank ℝ V * 2^d := by rw [← pow_add, hd]
  rw [cutoff, fair, div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul] at hf
  norm_cast at hf
  rw [he, pow_succ', ← mul_assoc, mul_comm (accepted V).card 2] at hf
  exact (mul_lt_mul_iff_left₀ (by positivity)).mp hf

theorem strict_iff :
    V ∈ strict m d ↔ finrank ℝ V + d = m ∧ cutoff d < fair V := by
  rw [mem_strict]
  exact ⟨And.right, fun h => ⟨span_of_strict h.1 h.2, h⟩⟩

/-- At defect d + 1, the pivot bound must be attained. -/
theorem copies_iff :
    W ∈ copies m d ↔ finrank ℝ W + (d+1) = m ∧ cutoff d ≤ fair W := by
  constructor
  · intro hW
    refine ⟨?_, (fair_copies hW).ge⟩
    obtain ⟨k, C, hd, rfl⟩ := mem_copies.mp hW
    rw [C.dim, hd]
  · rintro ⟨hd, hf⟩
    have he : (2 : ℕ)^m = 2^finrank ℝ W * 2^(d+1) := by rw [← pow_add, hd]
    rw [cutoff_iff, he] at hf
    have hc := le_antisymm (Core.card_le W) ((mul_le_mul_iff_left₀ (by positivity)).mp hf)
    obtain ⟨C, hC⟩ := (maximal_iff W).mp hc
    exact mem_copies.mpr ⟨_, C, hd, hC⟩

theorem closed_copies (hW : W ∈ copies m d) : closed true W := by
  obtain ⟨k, C, -, rfl⟩ := mem_copies.mp hW
  exact closed_of_sign C.span_eq

/-- Every ternary-closed one-dimensional extension of W is principal. -/
theorem principal_over (hW : W ∈ copies m d) :
    V ∈ principal m d ∧ W ≤ V ↔
      W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧ closed true V := by
  have hd := (copies_iff.mp hW).1
  rw [mem_principal]
  constructor
  · rintro ⟨⟨hc, hv, -⟩, hl⟩
    exact ⟨hl, by omega, hc⟩
  · rintro ⟨hl, hv, hc⟩
    refine ⟨⟨hc, by omega, (fair_copies hW).ge.trans ?_⟩, hl⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (accepted_mono hl))) (by positivity)

/-- The strict predecessor count is taken separately at each copy system. -/
theorem pred_count (hW : W ∈ copies m d) :
    ((principal m d).filter (fun V => W ≤ V)).card = r W + (extra W).card := by
  rw [← card_filter_add_card_filter_not (fun V => signSpan V = V), r]
  congr 2
  · ext V
    rw [mem_filter, mem_filter, principal_over hW, mem_filter, mem_sign_pool]
    exact ⟨fun ⟨⟨hl, hv, _⟩, hs⟩ => ⟨hs, hl, hv⟩,
      fun ⟨hs, hl, hv⟩ => ⟨⟨hl, hv, closed_of_sign hs⟩, hs⟩⟩
  · ext V
    rw [mem_filter, mem_filter, principal_over hW, mem_extra]
    tauto

theorem extra_span (hW : W ∈ copies m d) (hV : V ∈ extra W) : signSpan V = W := by
  obtain ⟨k, C, -, rfl⟩ := mem_copies.mp hW
  obtain ⟨hl, hd, -, hn⟩ := mem_extra.mp hV
  rw [C.dim] at hd
  have he : accepted V = accepted C.space := by
    apply Subset.antisymm _ (accepted_mono hl)
    intro x hx
    by_contra hx'
    exact hn (C.incident_iff_closed.mp
      (C.incident_iff_extra.mpr ⟨hl, hd, x, hx, hx'⟩)).2.2
  exact (show signSpan V = signSpan C.space by rw [signSpan, signSpan, he]).trans C.span_eq

theorem extra_fair (hW : W ∈ copies m d) (hV : V ∈ extra W) :
    fair V = cutoff d := by
  rw [← fair_copies hW, fair, fair, ← extra_span hW hV, accepted_signSpan]

theorem copies_of_nonspanning (hV : V ∈ principal m d) (hn : signSpan V ≠ V) :
    signSpan V ∈ copies m d := by
  obtain ⟨-, hd, hf⟩ := mem_principal.mp hV
  have he : fair V = cutoff d :=
    le_antisymm (le_of_not_gt fun h => hn (span_of_strict hd h)) hf
  obtain ⟨k, C, hk, hc, -⟩ := half_copy ((fair_eq_half hd).mp he) hn
  exact mem_copies.mpr ⟨k, C, by omega, hc⟩

theorem extra_iff (hW : W ∈ copies m d) :
    V ∈ extra W ↔ V ∈ principal m d ∧ signSpan V ≠ V ∧ signSpan V = W := by
  constructor
  · intro hV
    obtain ⟨hl, hd, hc, hn⟩ := mem_extra.mp hV
    exact ⟨((principal_over hW).mpr ⟨hl, hd, hc⟩).1, hn, extra_span hW hV⟩
  · rintro ⟨hV, hn, he⟩
    have hl : W ≤ V := he ▸ signSpan_le V
    obtain ⟨-, hd, hc⟩ := (principal_over hW).mp ⟨hV, hl⟩
    exact mem_extra.mpr ⟨hl, hd, hc, hn⟩

/-- Split by spanning first. Each remaining space occurs exactly once in
the sum indexed by its sign span. -/
theorem principal_sum (m d : ℕ) (f : Space m → ℝ) :
    (∑ V ∈ principal m d, f V) =
      (∑ V ∈ strict m d, f V) + (∑ V ∈ spanned m d, f V) +
        ∑ W ∈ copies m d, ∑ V ∈ extra W, f V := by
  let S := (principal m d).filter (fun V => signSpan V = V)
  let N := (principal m d).filter (fun V => signSpan V ≠ V)
  have he : S = strict m d ∪ spanned m d := by
    ext V
    rw [show S = _ from rfl, mem_filter, mem_principal, mem_union, mem_strict, mem_spanned]
    constructor
    · rintro ⟨⟨-, hd, hf⟩, hs⟩
      rcases hf.eq_or_lt with he|hl
      · exact Or.inr ⟨hs, hd, he.symm⟩
      · exact Or.inl ⟨hs, hd, hl⟩
    · rintro (⟨hs, hd, hf⟩|⟨hs, hd, hf⟩)
      · exact ⟨⟨closed_of_sign hs, hd, hf.le⟩, hs⟩
      · exact ⟨⟨closed_of_sign hs, hd, hf.ge⟩, hs⟩
  have hdis : Disjoint (strict m d) (spanned m d) := by
    refine disjoint_left.mpr fun V hs hb => ?_
    exact (mem_strict.mp hs).2.2.ne' (mem_spanned.mp hb).2.2
  have hN : ∀ V ∈ N, signSpan V ∈ copies m d :=
    fun _ h => copies_of_nonspanning (mem_filter.mp h).1 (mem_filter.mp h).2
  calc
    _ = (∑ V ∈ S, f V) + ∑ V ∈ N, f V :=
      (sum_filter_add_sum_filter_not _ (fun V => signSpan V = V) f).symm
    _ = _ := by
      rw [he, sum_union hdis, ← sum_fiberwise_of_maps_to hN]
      congr 1
      apply sum_congr rfl
      intro W hW
      congr 1
      ext V
      rw [mem_filter, show N = _ from rfl, mem_filter, extra_iff hW]
      tauto

end FiniteMath.Boundary.Expansion.Correction
end
