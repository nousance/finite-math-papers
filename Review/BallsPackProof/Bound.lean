module

public import Review.BallsBothProof.Upper
public import Review.BallsLowProof.OneSide

@[expose] public section

/-! The one-sided bound of Section 8.2 holds. -/

namespace BallsPack

theorem one_bound : BallsRows.OneBound := BallsLow.one_bound

end BallsPack
