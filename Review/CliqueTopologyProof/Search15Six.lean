module

public import Review.CliqueTopologyProof.SearchDefs

@[expose] public section

/-! # The search for 3821 with six points outside the core -/

namespace CliqueTopology.Search

theorem run15_6_0 : search 40 48 6 (3821*2^(6+0+40-15)) = true := by decide +kernel

end CliqueTopology.Search
