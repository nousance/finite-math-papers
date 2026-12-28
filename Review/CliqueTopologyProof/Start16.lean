module

public import Review.CliqueTopologyProof.Small
public import Review.CliqueTopologyProof.Doubling

@[expose] public section

/-! # A graph on 16 vertices with 8983 cliques -/

namespace CliqueTopology

/-- The rows of a clique on `c` vertices and four more vertices, which miss the core vertices in the
four given sets. The first of the four is not adjacent to the second and the third. -/
def fourRows (c : ℕ) (N₁ N₂ N₃ N₄ : ℕ) : List ℕ :=
  (List.range c).map (fun x => 2^x-1) ++
    [2^c-1-N₁, 2^c-1-N₂, 2^c-1-N₃+2^(c+1), 2^c-1-N₄+2^c+2^(c+1)+2^(c+2)]

-- Without this line the elaborator unfolds the finite sets when `n` is a numeral.
attribute [local irreducible] CliqueCounts.spectrum

theorem mem_16 : 8983 ∈ CliqueCounts.spectrum 16 :=
  graph_mem_of (L := fourRows 12 (2^0) (2^0+2^1+2^2) (2^3+2^4+2^5+2^6+2^7+2^8+2^9+2^10) (2^0+2^11))
    (by decide +kernel)

theorem mem_from_16 {n : ℕ} (hn : 16 ≤ n) : 8983*2^(n-16) ∈ CliqueCounts.spectrum n := doubles mem_16 hn

/-- The number lies between `2^(n-3)` and `2^(n-2)`. -/
theorem size_16 {n : ℕ} (hn : 16 ≤ n) : 2^(n-3) < 8983*2^(n-16) ∧ 8983*2^(n-16) < 2^(n-2) := by
  rw [show n-3 = 13+(n-16) by omega, show n-2 = 14+(n-16) by omega, pow_add, pow_add]
  have := Nat.two_pow_pos (n-16)
  omega

end CliqueTopology
