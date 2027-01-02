module

public import Review.BinaryProductProof.RoundStrideSix00
public import Review.BinaryProductProof.RoundStrideSix01
public import Review.BinaryProductProof.RoundStrideSix02
public import Review.BinaryProductProof.RoundStrideSix03
public import Review.BinaryProductProof.RoundStrideSix04
public import Review.BinaryProductProof.RoundSix

@[expose] public section

/-! # Rank six: sides 407 to 4006 from the leading terms -/

namespace SignProjection.Round

open Spanning.Tables

theorem directSix {m : ℕ} (h1 : 407 ≤ m) (h2 : m < 4007) :
    Decided matrix5 (before 85 84 10 3 24 17) m := by
  rcases (show 407 ≤ m ∧ m < 607 ∨
      607 ≤ m ∧ m < 807 ∨
      807 ≤ m ∧ m < 1007 ∨
      1007 ≤ m ∧ m < 1207 ∨
      1207 ≤ m ∧ m < 1407 ∨
      1407 ≤ m ∧ m < 1607 ∨
      1607 ≤ m ∧ m < 1807 ∨
      1807 ≤ m ∧ m < 2007 ∨
      2007 ≤ m ∧ m < 2207 ∨
      2207 ≤ m ∧ m < 2407 ∨
      2407 ≤ m ∧ m < 2607 ∨
      2607 ≤ m ∧ m < 2807 ∨
      2807 ≤ m ∧ m < 3007 ∨
      3007 ≤ m ∧ m < 3207 ∨
      3207 ≤ m ∧ m < 3407 ∨
      3407 ≤ m ∧ m < 3607 ∨
      3607 ≤ m ∧ m < 3807 ∨
      3807 ≤ m ∧ m < 4007 by omega) with
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix0 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix1 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix2 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix3 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix4 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix5 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix6 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix7 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix8 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix9 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix10 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix11 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix12 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix13 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix14 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix15 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix16 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩
  · obtain ⟨G, t, t', u, d⟩ := stride_sound strideSix17 h h'
    exact ⟨G, t, t', up5_sound u, d.imp id down5_sound⟩

end SignProjection.Round
