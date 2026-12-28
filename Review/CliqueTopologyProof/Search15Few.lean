module

public import Review.CliqueTopologyProof.SearchDefs

@[expose] public section

/-! # The searches for 3821 with at most five points outside the core -/

namespace CliqueTopology.Search

theorem run15_2_2 : search 40 48 2 (3821*2^(2+2+40-15)) = true := by decide +kernel
theorem run15_3_1 : search 40 48 3 (3821*2^(3+1+40-15)) = true := by decide +kernel
theorem run15_4_1 : search 40 48 4 (3821*2^(4+1+40-15)) = true := by decide +kernel
theorem run15_5_1 : search 40 48 5 (3821*2^(5+1+40-15)) = true := by decide +kernel
theorem run15_4_0 : search 40 48 4 (3821*2^(4+0+40-15)) = true := by decide +kernel
theorem run15_5_0 : search 40 48 5 (3821*2^(5+0+40-15)) = true := by decide +kernel

end CliqueTopology.Search
