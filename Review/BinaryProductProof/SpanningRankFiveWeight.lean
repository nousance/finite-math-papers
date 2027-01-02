module

public import Review.BinaryProductProof.SpanningRankFiveOne
public import Review.BinaryProductProof.SpanningRankFiveSquares

@[expose] public section

/-! # Rank five: squares and Whitney numbers

The checks need several GB. `SpanningRankFiveSquares` is imported so that such modules build one after another. -/

namespace SignProjection.Spanning.Tables

def leadFiveWeight : List (ℕ × List (ℕ × ℤ)) :=
  [ (29, [(3,2), (4,-1), (5,5), (6,-5), (7,10), (9,-10), (10,10), (11,-10), (13,5), (14,-5),
      (17,-1), (18,1)]),
    (31, [(3,898), (4,-449), (5,2235), (6,-2245), (7,4485), (8,-52), (9,-4480), (10,4430),
      (11,-4440), (12,90), (13,2055), (14,-2140), (15,235), (16,400), (17,-348), (19,420),
      (20,40), (21,350), (22,-705), (24,405), (25,-675), (26,150), (27,300), (29,174), (30,-375),
      (32,30), (33,125), (34,-120), (38,-25), (40,-30), (41,25), (42,50), (44,-5), (46,-15),
      (49,10), (52,-5), (58,-1), (60,2)]),
    (33, [(5,1), (8,10), (9,-1), (11,-5), (12,10), (14,-10), (15,10), (17,-10), (19,5), (20,-5),
      (23,-1), (24,1)]),
    (37, [(7,1), (12,5), (14,-1), (16,20), (17,-5), (20,-10), (21,10), (23,-10), (26,5), (28,-5),
      (31,-1), (32,1)]),
    (41, [(10,1), (15,5), (20,-1), (21,10), (23,-5), (27,20), (28,-10), (31,-10), (33,5), (36,-5),
      (39,-1), (41,1)]),
    (43, [(3,-90), (4,45), (5,-224), (6,225), (7,-445), (9,449), (10,-435), (11,445), (13,-195),
      (14,210), (17,15), (20,-45), (22,51), (23,-51), (25,45), (28,-45), (30,30), (31,-30),
      (34,15), (36,-15), (38,5), (39,-5), (43,-1), (44,1)]),
    (45, [(13,1), (19,5), (26,10), (28,-1), (31,-5), (33,10), (36,-10), (39,-10), (42,10),
      (43,-5), (48,-1), (49,1)]),
    (49, [(3,-450), (4,225), (5,-720), (6,1125), (7,-2250), (8,4052), (9,1845), (10,-2250),
      (11,225), (12,4010), (13,-1080), (14,-2925), (15,3840), (17,-3826), (19,1605), (20,-2030),
      (22,450), (23,-420), (25,450), (28,-30), (29,-174), (30,225), (31,-45), (34,45), (36,-51),
      (39,-45), (40,30), (43,-30), (46,15), (48,-15), (52,5), (53,-5), (57,-1), (58,1)]),
    (53, [(22,1), (29,5), (37,10), (43,-1), (47,10), (48,-5), (53,-10), (56,5), (57,-10), (62,-5),
      (68,-1), (69,1)]),
    (55, [(3,-3450), (4,1725), (5,-13845), (6,8625), (7,-17745), (8,-53280), (9,22470),
      (10,-15675), (11,43350), (12,-57824), (13,-6075), (14,61320), (15,-50475), (16,-20180),
      (17,56940), (19,-21075), (20,32175), (21,-9660), (22,-750), (23,10395), (25,-1800),
      (26,-4035), (28,824), (29,2250), (30,-900), (31,-1460), (34,-75), (36,-825), (37,426),
      (39,120), (40,-300), (43,300), (46,-75), (48,174), (51,-45), (53,30), (57,-15), (62,-15),
      (65,5), (68,-5), (73,-1), (74,1)]),
    (57, [(3,12080), (4,-6040), (5,30065), (6,-30200), (7,59726), (9,-60265), (10,58380),
      (11,-59725), (13,26165), (14,-28176), (17,-1995), (20,6060), (22,-6820), (23,6850),
      (25,-5974), (28,6010), (30,-3915), (31,3949), (34,-1870), (36,1890), (38,-520), (39,520),
      (43,-20), (48,-135), (50,101), (53,-101), (54,65), (57,-65), (61,35), (62,-35), (66,15),
      (68,-15), (72,5), (73,-5), (75,-1), (76,1)]),
    (72, [(0,1)]),
    (84, [(1,1)]),
    (90, [(2,400), (3,-3600), (4,2080), (5,-6110), (6,5865), (7,-9045), (8,-1740), (9,9795),
      (10,-7825), (11,8679), (12,-454), (13,-3225), (14,3200), (15,730), (16,-900), (17,-600),
      (19,475), (20,-965), (21,-215), (22,625), (23,-425), (25,375), (27,-50), (28,-175),
      (29,-50), (30,150), (31,-75), (34,25), (36,-25), (39,-5), (40,5)]),
    (96, [(2,1)]),
    (98, [(3,1)]),
    (100, [(4,-45), (5,40), (6,-20), (7,5), (8,10), (9,-5), (11,-1), (12,1)]),
    (108, [(4,1)]),
    (112, [(5,1)]),
    (120, [(6,1)]),
    (126, [(7,1)]),
    (128, [(8,1)]),
    (132, [(9,1)]),
    (140, [(10,1)]),
    (144, [(11,1)]),
    (150, [(14,-15), (15,5), (16,10), (17,-5), (20,-1), (21,1)]),
    (154, [(13,1)]),
    (156, [(14,1)]),
    (160, [(15,1)]),
    (162, [(16,1)]),
    (168, [(17,1)]),
    (176, [(19,1)]),
    (180, [(20,1)]),
    (182, [(22,1)]),
    (192, [(23,1)]),
    (196, [(25,1)]),
    (198, [(26,1)]),
    (200, [(27,1)]),
    (204, [(28,1)]),
    (208, [(29,1)]),
    (210, [(30,1)]),
    (216, [(31,1)]),
    (220, [(33,1)]),
    (224, [(34,1)]),
    (228, [(36,1)]),
    (234, [(37,1)]),
    (238, [(38,1)]),
    (240, [(39,1)]),
    (242, [(42,1)]),
    (250, [(43,5), (47,-10), (48,-35), (50,25), (51,5), (53,-15), (54,5), (57,-5), (62,-1),
      (63,1)]),
    (252, [(43,1)]),
    (256, [(46,1)]),
    (260, [(47,1)]),
    (264, [(48,1)]),
    (266, [(50,1)]),
    (270, [(51,1)]),
    (272, [(52,1)]),
    (276, [(53,1)]),
    (280, [(54,1)]),
    (286, [(56,1)]),
    (288, [(57,1)]),
    (294, [(61,1)]),
    (300, [(62,1)]),
    (304, [(64,1)]),
    (306, [(65,1)]),
    (308, [(66,1)]),
    (312, [(68,1)]),
    (320, [(70,1)]),
    (322, [(72,1)]),
    (324, [(73,1)]),
    (336, [(75,1)]),
    (340, [(77,1)]),
    (348, [(78,1)]),
    (360, [(79,1)]),
    (372, [(80,1)]),
    (384, [(81,1)]) ]

def nullFiveWeight : List (ℕ × List (ℕ × ℤ)) :=
  [ (35, [(12,1), (13,-1), (15,5), (18,-5), (19,10), (22,-10), (24,10), (25,-10), (29,5), (30,-5),
      (34,-1), (35,1)]),
    (45, [(16,2), (21,5), (22,-1), (25,-5), (26,10), (30,-10), (32,10), (34,-10), (37,5), (38,-5),
      (44,-1), (45,1)]),
    (55, [(21,1), (27,10), (30,-1), (33,10), (34,-5), (38,-10), (41,10), (44,-10), (47,5),
      (50,-5), (54,-1), (55,1)]),
    (59, [(12,5), (13,-5), (15,25), (16,-20), (18,-25), (19,50), (21,-50), (22,-40), (24,50),
      (26,-99), (29,24), (30,75), (32,-95), (34,95), (37,-40), (38,50), (40,-10), (44,10),
      (46,-10), (51,5), (52,-5), (58,-1), (59,1)]),
    (67, [(26,1), (33,5), (38,-1), (42,20), (44,-5), (49,10), (50,-10), (54,-10), (56,5), (61,-5),
      (66,-1), (67,1)]),
    (71, [(21,-10), (27,-100), (30,10), (33,-99), (34,50), (38,100), (40,-1), (41,-95), (44,100),
      (46,-5), (47,-40), (50,50), (52,-10), (54,10), (58,-10), (63,5), (64,-5), (70,-1), (71,1)]) ]

theorem readyFiveWeight_0 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (0*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight_1 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (1*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight_2 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (2*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight_3 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (3*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight_4 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (4*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight_5 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (5*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight_6 : ready 5 193 2080 [.gap 0, .weight] ((cells5.drop (6*12)).take 12) = true := by decide +kernel

theorem readyFiveWeight : ready 5 193 2080 [.gap 0, .weight] cells5 = true :=
  ready_parts (n := 7) (k := 12) (by decide +kernel) fun c hc => match c, hc with
    | 0, _ => readyFiveWeight_0
    | 1, _ => readyFiveWeight_1
    | 2, _ => readyFiveWeight_2
    | 3, _ => readyFiveWeight_3
    | 4, _ => readyFiveWeight_4
    | 5, _ => readyFiveWeight_5
    | 6, _ => readyFiveWeight_6
    | c+7, h => absurd h (by omega)

theorem ledFiveWeight_0 : ledFast (2^32) 2080 130 0 (packsIn (2^32) 5 [.gap 0, .weight] 65 0 cells5)
    leadFiveWeight = true := by decide +kernel

theorem ledFiveWeight_1 : ledFast (2^32) 2080 130 1 (packsIn (2^32) 5 [.gap 0, .weight] 65 1 cells5)
    leadFiveWeight = true := by decide +kernel

theorem ledFiveWeight_2 : ledFast (2^32) 2080 130 2 (packsIn (2^32) 5 [.gap 0, .weight] 65 2 cells5)
    leadFiveWeight = true := by decide +kernel

theorem ledFiveWeight : Led (lists 5 [.gap 0, .weight] cells5) leadFiveWeight :=
  led_window (N := 3) (h := 65) readyFiveWeight (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    fun c hc => match c, hc with
    | 0, _ => ledFiveWeight_0
    | 1, _ => ledFiveWeight_1
    | 2, _ => ledFiveWeight_2
    | c+3, h => absurd h (by omega)

theorem voidFiveWeight_0 : voidFast (2^32) 2080 (packsIn (2^32) 5 [.gap 0, .weight] 65 0 cells5)
    nullFiveWeight = true := by decide +kernel

theorem voidFiveWeight_1 : voidFast (2^32) 2080 (packsIn (2^32) 5 [.gap 0, .weight] 65 1 cells5)
    nullFiveWeight = true := by decide +kernel

theorem voidFiveWeight_2 : voidFast (2^32) 2080 (packsIn (2^32) 5 [.gap 0, .weight] 65 2 cells5)
    nullFiveWeight = true := by decide +kernel

theorem voidFiveWeight : Void (lists 5 [.gap 0, .weight] cells5) nullFiveWeight :=
  void_window (N := 3) (h := 65) readyFiveWeight (by decide) (by decide)
    fun c hc => match c, hc with
    | 0, _ => voidFiveWeight_0
    | 1, _ => voidFiveWeight_1
    | 2, _ => voidFiveWeight_2
    | c+3, h => absurd h (by omega)

theorem lastFiveWeight : leads (2^11) 1 ((units cells5.length).map (pack (2^11))) 0 nullFiveWeight = true := by
  decide +kernel

theorem rankFiveWeight : Module.finrank ℚ (tables table5) = 82 ∧
    Module.finrank ℚ ((tables table5).map (observe 5 [.gap 0, .weight])) = 76 :=
  rank_eq (shape_mem covers5) (tables_dim _)
    (E := leadFiveWeight) (F := nullFiveWeight) (lead_independent beta5 readyFiveWeight ledFiveWeight)
    (null_independent free5 units5 lastFiveWeight) (fun _ => null_zero beta5 readyFiveWeight voidFiveWeight) (by decide +kernel)

end SignProjection.Spanning.Tables
