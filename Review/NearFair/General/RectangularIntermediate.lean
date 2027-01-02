module
public import Review.NearFair.General.RectangularProbability
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

def IntermediateRetainedDefect (d : ℕ) {m r : ℕ} (f : Fin m → Fin r)
    (W : Fin m → Fin r → Bool) : Prop := UnrestrictedRankDefect d (firstColumns f W)

theorem rectangular_intermediate_cover {m n r d : ℕ}
    (hr : 0 < r) (e : Fin r ↪ Fin n) (f : Fin m → Fin r)
    (W : Fin (m + 1) → Fin n → Bool) (hW : PairlessRankDefect d W) :
    PairlessRankDefect d (firstColumns e W) ∨
      PairReduction (IntermediateRetainedDefect d f) (firstColumns e W) := by
  let B := firstColumns e W
  by_cases hrows : NoProportionalRows (signMatrixRect B)
  · exact Or.inl ⟨by have h := rank_firstColumns_le e W; have h' := hW.1; omega,
      hrows, noProportionalCols_firstColumns e W hW.2.2⟩
  · rw [noProportionalRows_iff_no_copy hr B] at hrows
    push Not at hrows
    obtain ⟨i, j, hij, s, hs⟩ := hrows
    have hstrict := rank_firstColumns_lt_of_copy e W hW.2.1 i j hij s hs
    change (signMatrixRect B).rank < (signMatrixRect W).rank at hstrict
    have hdrop := drop_copy_rank_eq B i j hij s hs
    have hsmall := rank_firstColumns_le f (dropRow j B)
    obtain ⟨i', hi'⟩ := (finSuccAboveEquiv j).surjective ⟨i, hij⟩
    have he : j.succAbove i' = i := congrArg Subtype.val hi'
    refine Or.inr ⟨j, i', s, ?_, ?_⟩
    · simpa only [he] using hs
    · change (signMatrixRect (firstColumns f (dropRow j B))).rank + d ≤ m
      have hfull := hW.1
      omega

theorem rectangular_successor_to_intermediate_le {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (d m r n : ℕ) (hmr : m + 1 ≤ r) (hrn : r ≤ n) :
    D p d (m + 1) n ≤ D p d (m + 1) r +
      2 * ((m : ℝ) + 1) * m * h ^ r * R p d m := by
  let e : Fin r ↪ Fin n := ⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩
  let f : Fin m ↪ Fin r := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  have hcover := prob_mono (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)).nonneg
    (fun W (hW : PairlessRankDefect d W) => rectangular_intermediate_cover (by omega) e f W hW)
  have he := prob_bernMat_col_embedding p e
    (fun B => PairlessRankDefect d B ∨ PairReduction (IntermediateRetainedDefect d f) B)
  have hor := prob_or_le (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin r)).nonneg
    (PairlessRankDefect d) (PairReduction (IntermediateRetainedDefect d f))
  have hpair := prob_pairReduction_le (IntermediateRetainedDefect d f) hp0 hp1 hh hp hpc
  have hf := prob_bernMat_col_embedding (ι := Fin m) p f (UnrestrictedRankDefect d)
  have hpair' : prob (bernMat p (Fin (m + 1)) (Fin r))
      (PairReduction (IntermediateRetainedDefect d f)) ≤
        2 * ((m : ℝ) + 1) * m * h ^ r * R p d m :=
    hpair.trans_eq (congrArg (fun z => 2 * ((m : ℝ) + 1) * m * h ^ r * z) hf)
  exact (hcover.trans_eq he).trans (hor.trans (add_le_add (le_refl _) hpair'))

end
end NearFair.General
