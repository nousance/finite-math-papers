module

public import Review.BinaryProductProof.RoundStrideSeven00
public import Review.BinaryProductProof.RoundStrideSeven01
public import Review.BinaryProductProof.RoundStrideSeven02
public import Review.BinaryProductProof.RoundSix

@[expose] public section

/-! # Rank seven: sides 208 to 2007 from the leading terms -/

namespace SignProjection.Round

open Spanning.Tables

theorem directSeven {m : ℕ} (h1 : 208 ≤ m) (h2 : m < 2008) :
    Decided matrix6 (before 33 32 5 1 16 11) m := by
  rcases (show 208 ≤ m ∧ m < 408 ∨
      408 ≤ m ∧ m < 608 ∨
      608 ≤ m ∧ m < 808 ∨
      808 ≤ m ∧ m < 1008 ∨
      1008 ≤ m ∧ m < 1208 ∨
      1208 ≤ m ∧ m < 1408 ∨
      1408 ≤ m ∧ m < 1608 ∨
      1608 ≤ m ∧ m < 1808 ∨
      1808 ≤ m ∧ m < 2008 by omega) with
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven0 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven1 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven2 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven3 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven4 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven5 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven6 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven7 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSeven8 h h'
    exact ⟨G, t, t', up6_sound u, d.imp id down6_sound⟩

end SignProjection.Round
