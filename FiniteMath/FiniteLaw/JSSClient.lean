module

public import FiniteMath.FiniteLaw.JSSProductChecks
public import FiniteMath.FiniteLaw.JSSProductLimit
public import FiniteMath.FiniteLaw.JSSLimit

@[expose] public section

/-!
# Client check for the Jain–Sah–Sawhney bound and its exponential base

The two weighted propositions and all probability conversions are defined
independently of the proof tree. Each checked proposition below receives
the corresponding real specialization directly, without a conversion.
-/

namespace JSSClient

theorem weighted_checked : WeightedClaim := @JSS.jain_sah_sawhney

theorem weightedLimit_checked : WeightedLimit := @JSS.fixed_corank_limit ℝ _ _

theorem iid_bound : ProductClaim := product_of_weighted weighted_checked

theorem iid_limit : ProductLimit := productLimit_of_weighted weightedLimit_checked

theorem variable_bound : RandomVariableClaim := randomVariable_of_product iid_bound

theorem variable_limit : RandomVariableLimit := randomVariableLimit_of_product iid_limit

end JSSClient
