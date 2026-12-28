module

public import Review.Tikhomirov.Rogozin.Main
public import Review.Tikhomirov.Rounding.ThresholdBound
public import Review.Tikhomirov.Compressible.Prop36
public import Review.Tikhomirov.Averaging.RoughDecay

@[expose] public section

/-!
# Results that were conditional on Rogozin's inequality, without the hypothesis

`Rogozin.lkrBernoulli_holds` proves `Statements.lkrBernoulli`. This file
discharges that hypothesis in the results of `Rounding/`, `Compressible/` and
`Averaging/` that carried it.
-/

namespace Tikhomirov

/-- Lemma 5.1 (TeX 1536-1558). -/
theorem thresholdBound_holds : Statements.thresholdBound :=
  Rounding.thresholdBound_of_lkrBernoulli Rogozin.lkrBernoulli_holds

/-- The claim of TeX 403-407. -/
theorem bernoulliLevyBound_holds : Statements.bernoulliLevyBound :=
  Compressible.bernoulliLevyBound_of_lkrBernoulli Rogozin.lkrBernoulli_holds

/-- Lemma 3.5 (TeX 392-422). -/
theorem auxSingleVector_holds : Statements.auxSingleVector :=
  Compressible.auxSingleVector_holds_of_lkrBernoulli Rogozin.lkrBernoulli_holds

/-- Proposition 3.6 (TeX 425-512). -/
theorem compressible_holds : Statements.compressible :=
  Compressible.compressible_of_lkrBernoulli Rogozin.lkrBernoulli_holds

/-- Lemma 4.4 (TeX 683-728). -/
theorem auxSimpleAC_holds : Statements.auxSimpleAC :=
  Averaging.auxSimpleAC_of_lkrBernoulli Rogozin.lkrBernoulli_holds

/-- Proposition 4.5 (TeX 731-945). -/
theorem roughDecay_holds : Statements.roughDecay :=
  Averaging.roughDecay_of_lkrBernoulli Rogozin.lkrBernoulli_holds

end Tikhomirov
