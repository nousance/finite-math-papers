module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# The modulus of a fair-bit characteristic factor
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

/-- The first argument is the phase of a column and the second its character value. -/
def factor (z w : ℂ) : ℝ := ‖(1 + z * w) / 2‖

end LazyWalk.Exact
