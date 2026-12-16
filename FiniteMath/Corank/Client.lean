module

public import FiniteMath.Corank.Consequences
public import FiniteMath.Corank.Uniform

@[expose] public section

/-!
A client with two direct uses of the proof. The expected propositions and all conversions
were compiled using only Mathlib as a dependency.
-/
namespace FairSigns

theorem count_checked : CountClaim := Corank.uniform_real_signs

theorem sequence_checked : SequenceClaim := Corank.limit_real_signs

theorem iid_rate : Rate := rate_of_count count_checked

theorem iid_exponent : Exponent := exponent_of_count count_checked

theorem iid_log_limit : LogLimit := logLimit_of_sequence sequence_checked

theorem iid_uniform_log_limit : UniformLogLimit := uniformLogLimit_of_count count_checked

end FairSigns
