module

public import Review.CliqueTopologyProof.SearchDefs

@[expose] public section

/-! # The search for 3821 with seven points outside the core -/

namespace CliqueTopology.Search

theorem run15_7_0 : search 40 48 7 (3821*2^(7+0+40-15)) = true := by decide +kernel

end CliqueTopology.Search
