module

public import Review.BinaryProductProof.SplitTrace

@[expose] public section

/-! # Sign tables of split graphs

A direction joined to every exceptional class plays the role of the
empty choice from the stable side of the graph. On a joined block the
row reads the test sign, and on all other blocks the test reads a row
sign. No class or direction has to be filled to capacity. -/

noncomputable section
namespace SignProjection.Split

open Finset
open scoped Classical

variable {I J : Type} {q k : ℕ} {A : I → J → ℝ}

structure Pattern (A : I → J → ℝ) (q k : ℕ) where
  link : Fin q → Fin k → Bool
  base : Fin q
  all : ∀ t, link base t = true
  group : J → Fin q
  tag : I → Option (Fin k)
  col : J → ℝ
  row : I → ℝ
  x : I → Fin q → ℝ
  y : J → Fin k → ℝ
  sc : ∀ j, IsSign (col j)
  sr : ∀ i, IsSign (row i)
  sx : ∀ i u, IsSign (x i u)
  sy : ∀ j v, IsSign (y j v)
  ordinary : ∀ i, tag i = none → ∀ j, col j * A i j = x i (group j)
  exceptional : ∀ i t, tag i = some t → ∀ j,
    col j * A i j = if link (group j) t then row i * y j t else x i (group j)

def Pattern.pull {U V : Type} {M : U → V → ℝ} (P : Pattern A q k)
    (u : U → I) (v : V → J) (h : ∀ i j, M i j = A (u i) (v j)) :
    Pattern M q k where
  link := P.link
  base := P.base
  all := P.all
  group := P.group ∘ v
  tag := P.tag ∘ u
  col := P.col ∘ v
  row := P.row ∘ u
  x := P.x ∘ u
  y := P.y ∘ v
  sc j := P.sc (v j)
  sr i := P.sr (u i)
  sx i := P.sx (u i)
  sy j := P.sy (v j)
  ordinary i e j := by rw [h]; exact P.ordinary (u i) e (v j)
  exceptional i t e j := by rw [h]; exact P.exceptional (u i) t e (v j)

end SignProjection.Split
