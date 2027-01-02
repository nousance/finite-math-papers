module

public import Review.BinaryProductProof.SpanningRankRestOne
public import Review.BinaryProductProof.SpanningWalkSix

@[expose] public section

/-! # Rank five without index five: squares and Whitney numbers

The checks need several GB. `SpanningWalkSix` is imported so that such modules build one after another. -/

namespace SignProjection.Spanning.Tables

set_option maxRecDepth 20000

def leadRestWeight : List (ℕ × List (ℕ × ℤ)) :=
  [ (33, [(3,2), (4,-1), (5,6), (6,-6), (7,15), (9,-15), (10,20), (12,-20), (13,15), (14,-15),
      (17,6), (18,-6), (21,-1), (22,1)]),
    (37, [(5,1), (8,12), (9,-1), (11,15), (12,-6), (14,-15), (15,20), (18,-20), (19,15), (21,-15),
      (23,6), (24,-6), (28,-1), (29,1)]),
    (41, [(7,1), (11,6), (14,-1), (16,30), (18,-6), (20,20), (21,-15), (24,-20), (26,15),
      (28,-15), (31,6), (33,-6), (36,-1), (37,1)]),
    (45, [(10,1), (15,6), (20,15), (21,-1), (24,-6), (27,40), (28,-15), (32,15), (33,-20),
      (36,-15), (38,6), (42,-6), (46,-1), (47,1)]),
    (98, [(0,1)]),
    (112, [(1,1)]),
    (120, [(2,-3178), (3,7602), (4,-5055), (5,6797), (6,-5130), (7,3669), (8,4760), (9,-4599),
      (10,2484), (11,1981), (12,-4032), (13,1554), (14,-2646), (15,546), (16,882), (17,504),
      (18,-1092), (19,91), (20,252), (21,-252), (24,-36), (25,-56), (26,42), (27,72), (28,-6),
      (30,-21), (32,12), (35,-6), (39,-1), (41,2)]),
    (126, [(2,1)]),
    (128, [(3,1)]),
    (140, [(4,1)]),
    (144, [(5,1)]),
    (150, [(6,-456), (7,279), (8,420), (9,-370), (10,120), (11,161), (12,-246), (13,55),
      (14,-126), (15,36), (16,42), (17,15), (18,-42), (19,6), (20,6), (21,-6), (25,-1), (26,1)]),
    (154, [(6,1)]),
    (160, [(7,1)]),
    (162, [(8,1)]),
    (168, [(9,1)]),
    (176, [(10,1)]),
    (180, [(11,1)]),
    (182, [(12,1)]),
    (192, [(13,1)]),
    (196, [(14,1)]),
    (198, [(15,1)]),
    (200, [(16,1)]),
    (208, [(17,1)]),
    (210, [(18,1)]),
    (216, [(19,1)]),
    (220, [(20,1)]),
    (224, [(21,1)]),
    (234, [(23,1)]),
    (238, [(24,1)]),
    (240, [(25,1)]),
    (242, [(27,1)]),
    (252, [(28,1)]),
    (256, [(30,1)]),
    (260, [(31,1)]),
    (264, [(32,1)]),
    (266, [(33,1)]),
    (270, [(34,1)]),
    (272, [(35,1)]),
    (280, [(36,1)]),
    (286, [(38,1)]),
    (288, [(39,1)]),
    (294, [(42,1)]),
    (300, [(43,1)]),
    (304, [(44,1)]),
    (306, [(45,1)]),
    (308, [(46,1)]),
    (312, [(48,1)]),
    (320, [(49,1)]),
    (322, [(51,1)]),
    (324, [(52,1)]),
    (336, [(53,1)]),
    (340, [(54,1)]) ]

def nullRestWeight : List (ℕ × List (ℕ × ℤ)) :=
  [ (40, [(11,1), (13,-1), (15,6), (17,-6), (19,15), (22,-15), (23,20), (25,-20), (29,15),
      (30,-15), (34,6), (35,-6), (39,-1), (40,1)]),
    (50, [(16,2), (20,6), (22,-1), (25,-6), (26,15), (30,-15), (31,20), (35,-20), (37,15),
      (39,-15), (43,6), (44,-6), (49,-1), (50,1)]) ]

theorem readyRestWeight_0 : ready 6 171 8256 [.gap 0, .weight] ((cellsRest.drop (0*12)).take 12) = true := by decide +kernel

theorem readyRestWeight_1 : ready 6 171 8256 [.gap 0, .weight] ((cellsRest.drop (1*12)).take 12) = true := by decide +kernel

theorem readyRestWeight_2 : ready 6 171 8256 [.gap 0, .weight] ((cellsRest.drop (2*12)).take 12) = true := by decide +kernel

theorem readyRestWeight_3 : ready 6 171 8256 [.gap 0, .weight] ((cellsRest.drop (3*12)).take 12) = true := by decide +kernel

theorem readyRestWeight_4 : ready 6 171 8256 [.gap 0, .weight] ((cellsRest.drop (4*12)).take 12) = true := by decide +kernel

theorem readyRestWeight : ready 6 171 8256 [.gap 0, .weight] cellsRest = true :=
  ready_parts (n := 5) (k := 12) (by decide +kernel) fun c hc => match c, hc with
    | 0, _ => readyRestWeight_0
    | 1, _ => readyRestWeight_1
    | 2, _ => readyRestWeight_2
    | 3, _ => readyRestWeight_3
    | 4, _ => readyRestWeight_4
    | c+5, h => absurd h (by omega)

theorem ledRestWeight_0 : ledFast (2^30) 8256 114 0 (packsIn (2^30) 6 [.gap 0, .weight] 57 0 cellsRest)
    leadRestWeight = true := by decide +kernel

theorem ledRestWeight_1 : ledFast (2^30) 8256 114 1 (packsIn (2^30) 6 [.gap 0, .weight] 57 1 cellsRest)
    leadRestWeight = true := by decide +kernel

theorem ledRestWeight_2 : ledFast (2^30) 8256 114 2 (packsIn (2^30) 6 [.gap 0, .weight] 57 2 cellsRest)
    leadRestWeight = true := by decide +kernel

theorem ledRestWeight : Led (lists 6 [.gap 0, .weight] cellsRest) leadRestWeight :=
  led_window (N := 3) (h := 57) readyRestWeight (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    fun c hc => match c, hc with
    | 0, _ => ledRestWeight_0
    | 1, _ => ledRestWeight_1
    | 2, _ => ledRestWeight_2
    | c+3, h => absurd h (by omega)

theorem voidRestWeight_0 : voidFast (2^30) 8256 (packsIn (2^30) 6 [.gap 0, .weight] 57 0 cellsRest)
    nullRestWeight = true := by decide +kernel

theorem voidRestWeight_1 : voidFast (2^30) 8256 (packsIn (2^30) 6 [.gap 0, .weight] 57 1 cellsRest)
    nullRestWeight = true := by decide +kernel

theorem voidRestWeight_2 : voidFast (2^30) 8256 (packsIn (2^30) 6 [.gap 0, .weight] 57 2 cellsRest)
    nullRestWeight = true := by decide +kernel

theorem voidRestWeight : Void (lists 6 [.gap 0, .weight] cellsRest) nullRestWeight :=
  void_window (N := 3) (h := 57) readyRestWeight (by decide) (by decide)
    fun c hc => match c, hc with
    | 0, _ => voidRestWeight_0
    | 1, _ => voidRestWeight_1
    | 2, _ => voidRestWeight_2
    | c+3, h => absurd h (by omega)

theorem lastRestWeight : leads (2^9) 1 ((units cellsRest.length).map (pack (2^9))) 0 nullRestWeight = true := by
  decide +kernel

theorem rankRestWeight : Module.finrank ℚ (tables tableRest) = 55 ∧
    Module.finrank ℚ ((tables tableRest).map (observe 6 [.gap 0, .weight])) = 53 :=
  rank_eq (shape_mem coversRest) (tables_dim _)
    (E := leadRestWeight) (F := nullRestWeight) (lead_independent beta6 readyRestWeight ledRestWeight)
    (null_independent freeRest unitsRest lastRestWeight) (fun _ => null_zero beta6 readyRestWeight voidRestWeight) (by decide +kernel)

end SignProjection.Spanning.Tables
