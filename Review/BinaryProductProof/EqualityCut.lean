module

public import Review.BinaryProductProof.Hierarchy
public import Review.BinaryProductProof.GramBound

@[expose] public section

/-! # Data at an optimum with a small contribution from paired restrictions -/

noncomputable section
namespace SignProjection.Hierarchy

/-- The first projection at equality, with at least one single column. -/
structure Tight (D : Cut) (s k : ℕ) : Prop extends Valid s k where
  ordered : D.S.b ≤ D.S.a
  large : half s k < D.S.b
  previous : D.S.a*D.S.b ≤ prior s k
  exact_product : D.S.a*D.S.b = target s k
  gain : 2*D.a₀*D.c + s*2^k ≤ D.S.a*D.S.b
  small_pairs : 4*(2*D.x*D.a₁) ≤ 3*(H s*2^k)
  down : s*2^k < 2*D.a₀ → s*2^k < 2*D.c → 2*D.a₀*D.c ≤ stricter s k
  single : 0 < D.y
  tilted : D.a₁ < D.a₀

end SignProjection.Hierarchy
