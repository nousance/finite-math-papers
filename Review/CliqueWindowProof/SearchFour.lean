module

public import Review.CliqueWindowProof.SearchDefs

@[expose] public section

/-! # The search for four points of one level -/

namespace CliqueTopology.Windows

theorem search_4 : search ![0, 0, 0, 0] := by unfold search; decide +kernel

end CliqueTopology.Windows
