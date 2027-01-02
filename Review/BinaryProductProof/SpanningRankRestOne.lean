module

public import Review.BinaryProductProof.SpanningCellsRest
public import Review.BinaryProductProof.SpanningRankFiveWeight

@[expose] public section

/-! # Rank five without index five: squares and gap one

The checks need several GB. `SpanningRankFiveWeight` is imported so that such modules build one after another. -/

namespace SignProjection.Spanning.Tables

set_option maxRecDepth 20000

def leadRestOne : List (ℕ × List (ℕ × ℤ)) :=
  [ (99, [(0,1)]),
    (113, [(1,1)]),
    (127, [(2,1)]),
    (129, [(3,1)]),
    (141, [(4,1)]),
    (145, [(5,1)]),
    (155, [(6,1)]),
    (161, [(7,1)]),
    (163, [(8,1)]),
    (169, [(9,1)]),
    (177, [(10,1)]),
    (181, [(11,1)]),
    (183, [(12,1)]),
    (193, [(13,1)]),
    (197, [(14,1)]),
    (199, [(15,1)]),
    (201, [(16,1)]),
    (209, [(17,1)]),
    (211, [(18,1)]),
    (216, [(19,-116), (20,252), (21,84), (22,-126), (23,-112), (24,36), (25,-16), (26,42),
      (27,72), (28,6), (29,-42), (30,9), (32,12), (34,-12), (35,6), (39,1), (40,-2), (41,2)]),
    (217, [(19,1)]),
    (221, [(20,1)]),
    (224, [(21,-22), (22,23)]),
    (225, [(21,1)]),
    (235, [(23,1)]),
    (239, [(24,1)]),
    (240, [(25,-22), (26,23)]),
    (241, [(25,1)]),
    (243, [(27,1)]),
    (252, [(28,-23), (29,25)]),
    (253, [(28,1)]),
    (257, [(30,1)]),
    (261, [(31,1)]),
    (265, [(32,1)]),
    (267, [(33,1)]),
    (271, [(34,1)]),
    (273, [(35,1)]),
    (280, [(36,-8), (37,9)]),
    (281, [(36,1)]),
    (287, [(38,1)]),
    (288, [(39,-25), (40,26)]),
    (289, [(39,1)]),
    (295, [(42,1)]),
    (301, [(43,1)]),
    (305, [(44,1)]),
    (307, [(45,1)]),
    (308, [(46,-25), (47,29)]),
    (309, [(46,1)]),
    (313, [(48,1)]),
    (320, [(49,-13), (50,14)]),
    (321, [(49,1)]),
    (323, [(51,1)]),
    (325, [(52,1)]),
    (337, [(53,1)]),
    (341, [(54,1)]) ]

theorem readyRestOne_0 : ready 6 171 110592 [.gap 0, .gap 1] ((cellsRest.drop (0*12)).take 12) = true := by decide +kernel

theorem readyRestOne_1 : ready 6 171 110592 [.gap 0, .gap 1] ((cellsRest.drop (1*12)).take 12) = true := by decide +kernel

theorem readyRestOne_2 : ready 6 171 110592 [.gap 0, .gap 1] ((cellsRest.drop (2*12)).take 12) = true := by decide +kernel

theorem readyRestOne_3 : ready 6 171 110592 [.gap 0, .gap 1] ((cellsRest.drop (3*12)).take 12) = true := by decide +kernel

theorem readyRestOne_4 : ready 6 171 110592 [.gap 0, .gap 1] ((cellsRest.drop (4*12)).take 12) = true := by decide +kernel

theorem readyRestOne : ready 6 171 110592 [.gap 0, .gap 1] cellsRest = true :=
  ready_parts (n := 5) (k := 12) (by decide +kernel) fun c hc => match c, hc with
    | 0, _ => readyRestOne_0
    | 1, _ => readyRestOne_1
    | 2, _ => readyRestOne_2
    | 3, _ => readyRestOne_3
    | 4, _ => readyRestOne_4
    | c+5, h => absurd h (by omega)

theorem ledRestOne_0 : ledFast (2^28) 110592 114 0 (packsIn (2^28) 6 [.gap 0, .gap 1] 57 0 cellsRest)
    leadRestOne = true := by decide +kernel

theorem ledRestOne_1 : ledFast (2^28) 110592 114 1 (packsIn (2^28) 6 [.gap 0, .gap 1] 57 1 cellsRest)
    leadRestOne = true := by decide +kernel

theorem ledRestOne_2 : ledFast (2^28) 110592 114 2 (packsIn (2^28) 6 [.gap 0, .gap 1] 57 2 cellsRest)
    leadRestOne = true := by decide +kernel

theorem ledRestOne : Led (lists 6 [.gap 0, .gap 1] cellsRest) leadRestOne :=
  led_window (N := 3) (h := 57) readyRestOne (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    fun c hc => match c, hc with
    | 0, _ => ledRestOne_0
    | 1, _ => ledRestOne_1
    | 2, _ => ledRestOne_2
    | c+3, h => absurd h (by omega)

theorem freeRest : LinearIndependent ℚ fun j : Fin cellsRest.length => shape 6 cellsRest[j] :=
  shapes_free (lead_independent beta6 readyRestOne ledRestOne) (by decide +kernel)

theorem rankRestOne : Module.finrank ℚ (tables tableRest) = 55 ∧
    Module.finrank ℚ ((tables tableRest).map (observe 6 [.gap 0, .gap 1])) = 55 :=
  rank_full (shape_mem coversRest) (tables_dim _)
    (E := leadRestOne) (lead_independent beta6 readyRestOne ledRestOne) (by decide +kernel)

end SignProjection.Spanning.Tables
