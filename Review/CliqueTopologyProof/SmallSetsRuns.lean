module

public import Review.CliqueTopologyProof.SmallSetsData

@[expose] public section

/-! # The walks for at most 11 points -/

namespace CliqueTopology

theorem exact1 : Exact 1 3 1 :=
  exact_tiny (by decide) (by decide) (by decide +kernel) (by decide +kernel) has1 (by decide)

theorem exact2 : Exact 2 5 2 :=
  exact_tiny (by decide) (by decide) (by decide +kernel) (by decide +kernel) has2 (by decide)

theorem exact3 : Exact 3 7 4 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has3 (by decide) (by decide)
    (by decide +kernel)

theorem exact4 : Exact 4 11 8 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has4 (by decide) (by decide)
    (by decide +kernel)

theorem exact5 : Exact 5 19 16 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has5 (by decide) (by decide)
    (by decide +kernel)

theorem exact6 : Exact 6 29 30 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has6 (by decide) (by decide)
    (by decide +kernel)

theorem exact7 : Exact 7 47 55 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has7 (by decide) (by decide)
    (by decide +kernel)

theorem exact8 : Exact 8 79 99 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has8 (by decide) (by decide)
    (by decide +kernel)

theorem exact9 : Exact 9 127 178 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has9 (by decide) (by decide)
    (by decide +kernel)

theorem exact10 : Exact 10 191 318 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has10 (by decide) (by decide)
    (by decide +kernel)

theorem exact11 : Exact 11 379 573 :=
  exact_of (b := 24) (fuel := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has11 (by decide) (by decide)
    (by decide +kernel)

end CliqueTopology
