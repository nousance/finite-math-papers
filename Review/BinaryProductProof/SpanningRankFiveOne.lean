module

public import Review.BinaryProductProof.SpanningCellsFive
public import Review.BinaryProductProof.SpanningWalkFive

@[expose] public section

/-! # Rank five: squares and gap one

The checks need several GB. `SpanningWalkFive` is imported so that such modules build one after another. -/

namespace SignProjection.Spanning.Tables

def leadFiveOne : List (ℕ × List (ℕ × ℤ)) :=
  [ (73, [(0,1)]),
    (85, [(1,1)]),
    (97, [(2,1)]),
    (99, [(3,1)]),
    (109, [(4,1)]),
    (113, [(5,1)]),
    (121, [(6,1)]),
    (127, [(7,1)]),
    (129, [(8,1)]),
    (133, [(9,1)]),
    (141, [(10,1)]),
    (144, [(11,-17), (12,18)]),
    (145, [(11,1)]),
    (151, [(13,45940), (14,-11760), (15,-8450), (16,-39650), (17,-11718), (18,26033), (19,7620),
      (20,-7665), (21,-13615), (22,9345), (23,-3090), (24,6685), (25,-225), (26,-1330),
      (27,-4500), (28,-15), (29,3269), (30,-2700), (31,1005), (32,630), (33,-450), (34,-2025),
      (35,555), (36,882), (37,700), (38,-775), (39,490), (40,-340), (41,-90), (42,200), (43,245),
      (44,-155), (45,300), (46,-365), (48,105), (49,40), (51,100), (52,-155), (53,35), (57,7),
      (58,-31), (59,20), (60,8)]),
    (155, [(13,1)]),
    (157, [(14,1)]),
    (160, [(15,-3890), (16,-18330), (17,-5622), (18,12525), (19,3660), (20,-3705), (21,-6855),
      (22,4725), (23,-1590), (24,3465), (25,75), (26,-738), (27,-2700), (28,-135), (29,1785),
      (30,-1200), (31,405), (32,390), (33,-450), (34,-945), (35,375), (36,378), (37,420),
      (38,-375), (39,210), (40,-120), (41,-90), (43,105), (44,-75), (45,180), (46,-165), (48,45),
      (51,60), (52,-75), (53,15), (57,3), (58,-15), (59,12)]),
    (161, [(15,1)]),
    (163, [(16,1)]),
    (168, [(17,-19), (18,20)]),
    (169, [(17,1)]),
    (177, [(19,1)]),
    (180, [(20,-19), (21,21)]),
    (181, [(20,1)]),
    (183, [(22,1)]),
    (192, [(23,-10), (24,11)]),
    (193, [(23,1)]),
    (197, [(25,1)]),
    (199, [(26,1)]),
    (200, [(27,205), (28,70), (29,-120), (30,-40), (31,30), (32,30), (33,30), (35,-40), (36,10),
      (39,2), (40,-8), (41,6)]),
    (201, [(27,1)]),
    (205, [(28,1)]),
    (209, [(29,1)]),
    (210, [(30,-705), (31,275), (32,165), (34,-330), (35,55), (36,165), (37,55), (38,-110),
      (39,55), (43,11), (44,-22), (45,11)]),
    (211, [(30,1)]),
    (216, [(31,-7), (32,8)]),
    (217, [(31,1)]),
    (221, [(33,1)]),
    (224, [(34,-22), (35,23)]),
    (225, [(34,1)]),
    (229, [(36,1)]),
    (235, [(37,1)]),
    (239, [(38,1)]),
    (240, [(39,-23), (40,26)]),
    (241, [(39,1)]),
    (243, [(42,1)]),
    (252, [(43,-25), (44,27)]),
    (253, [(43,1)]),
    (257, [(46,1)]),
    (261, [(47,1)]),
    (264, [(48,-23), (49,28)]),
    (265, [(48,1)]),
    (267, [(50,1)]),
    (271, [(51,1)]),
    (273, [(52,1)]),
    (277, [(53,1)]),
    (280, [(54,-8), (55,9)]),
    (281, [(54,1)]),
    (287, [(56,1)]),
    (288, [(57,-13), (58,15)]),
    (289, [(57,1)]),
    (295, [(61,1)]),
    (300, [(62,-25), (63,31)]),
    (301, [(62,1)]),
    (305, [(64,1)]),
    (307, [(65,1)]),
    (308, [(66,-25), (67,29)]),
    (309, [(66,1)]),
    (312, [(68,-25), (69,32)]),
    (313, [(68,1)]),
    (320, [(70,-13), (71,14)]),
    (321, [(70,1)]),
    (323, [(72,1)]),
    (324, [(73,-9), (74,11)]),
    (325, [(73,1)]),
    (336, [(75,-31), (76,34)]),
    (337, [(75,1)]),
    (341, [(77,1)]),
    (349, [(78,1)]),
    (361, [(79,1)]),
    (373, [(80,1)]),
    (385, [(81,1)]) ]

theorem readyFiveOne_0 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (0*12)).take 12) = true := by decide +kernel

theorem readyFiveOne_1 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (1*12)).take 12) = true := by decide +kernel

theorem readyFiveOne_2 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (2*12)).take 12) = true := by decide +kernel

theorem readyFiveOne_3 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (3*12)).take 12) = true := by decide +kernel

theorem readyFiveOne_4 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (4*12)).take 12) = true := by decide +kernel

theorem readyFiveOne_5 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (5*12)).take 12) = true := by decide +kernel

theorem readyFiveOne_6 : ready 5 193 35840 [.gap 0, .gap 1] ((cells5.drop (6*12)).take 12) = true := by decide +kernel

theorem readyFiveOne : ready 5 193 35840 [.gap 0, .gap 1] cells5 = true :=
  ready_parts (n := 7) (k := 12) (by decide +kernel) fun c hc => match c, hc with
    | 0, _ => readyFiveOne_0
    | 1, _ => readyFiveOne_1
    | 2, _ => readyFiveOne_2
    | 3, _ => readyFiveOne_3
    | 4, _ => readyFiveOne_4
    | 5, _ => readyFiveOne_5
    | 6, _ => readyFiveOne_6
    | c+7, h => absurd h (by omega)

theorem ledFiveOne_0 : ledFast (2^34) 35840 130 0 (packsIn (2^34) 5 [.gap 0, .gap 1] 65 0 cells5)
    leadFiveOne = true := by decide +kernel

theorem ledFiveOne_1 : ledFast (2^34) 35840 130 1 (packsIn (2^34) 5 [.gap 0, .gap 1] 65 1 cells5)
    leadFiveOne = true := by decide +kernel

theorem ledFiveOne_2 : ledFast (2^34) 35840 130 2 (packsIn (2^34) 5 [.gap 0, .gap 1] 65 2 cells5)
    leadFiveOne = true := by decide +kernel

theorem ledFiveOne : Led (lists 5 [.gap 0, .gap 1] cells5) leadFiveOne :=
  led_window (N := 3) (h := 65) readyFiveOne (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    fun c hc => match c, hc with
    | 0, _ => ledFiveOne_0
    | 1, _ => ledFiveOne_1
    | 2, _ => ledFiveOne_2
    | c+3, h => absurd h (by omega)

theorem free5 : LinearIndependent ℚ fun j : Fin cells5.length => shape 5 cells5[j] :=
  shapes_free (lead_independent beta5 readyFiveOne ledFiveOne) (by decide +kernel)

theorem rankFiveOne : Module.finrank ℚ (tables table5) = 82 ∧
    Module.finrank ℚ ((tables table5).map (observe 5 [.gap 0, .gap 1])) = 82 :=
  rank_full (shape_mem covers5) (tables_dim _)
    (E := leadFiveOne) (lead_independent beta5 readyFiveOne ledFiveOne) (by decide +kernel)

end SignProjection.Spanning.Tables
