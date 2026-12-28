module

public import Review.CliqueTopologyProof.ShortThirteen
public import Review.CliqueTopologyProof.SmallSetsFourteenData

@[expose] public section

/-! # The shorter walk for 14 points -/

namespace CliqueTopology

/-- The least sums for 14 points, by the number of unused points: 2047, 2274, 2526, 2806, 3117, 3463, 3847, 4031, 4062, 4078, 4086, 4090, 4092, 4093, 4093. -/
def table14 : ℕ := 0xffd0ffd0ffc0ffa0ff60fee0fde0fbf0f070d870c2d0af609de08e207ff

theorem table14_ok : Walk.Table 2047 14 (Walk.look table14) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fine14 {fuel : ℕ} {W : List (ℕ × ℕ)} (h : Walk.walkShort 16777213 24 14 table14 fuel high14 W = true)
    (h8 : W.length + fuel ≤ 7 := by decide) : Walk.Fine 16777213 24 14 2047 high14 W :=
  .part (by decide) (by decide) table14_ok h8 h

set_option maxHeartbeats 0 in
theorem short14_1 : Walk.walkShort 16777213 24 14 table14 6 high14
    [(0, 19456)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_2 : Walk.walkShort 16777213 24 14 table14 6 high14
    [(19456, 22528)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_3 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(22528, 28672), (0, 34048)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_4 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(22528, 28672), (34048, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_5 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(28672, 40960), (0, 37888)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_6 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(28672, 40960), (37888, 65536)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_7 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(28672, 40960), (65536, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_8 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(40960, 16777213), (0, 52480)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_9 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(40960, 16777213), (52480, 87040)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_10 : Walk.walkShort 16777213 24 14 table14 5 high14
    [(40960, 16777213), (87040, 114688)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_11 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (114688, 133120), (0, 778240)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_12 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (114688, 133120), (778240, 1939456)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_13 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (114688, 133120), (1939456, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_14 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (133120, 188416), (0, 2289664)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_15 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (133120, 188416), (2289664, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_16 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (188416, 225280), (0, 1515520)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_17 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (188416, 225280), (1515520, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_18 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (0, 367840)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_19 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (367840, 557056)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_20 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (557056, 888832)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_21 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (888832, 1262080)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_22 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (1262080, 1884160)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_23 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (1884160, 2050048)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_24 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (2050048, 3543040)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_25 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (3543040, 4372480)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_26 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (4372480, 7524352)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_27 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (7524352, 9349120)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_28 : Walk.walkShort 16777213 24 14 table14 3 high14
    [(40960, 16777213), (225280, 16777213), (9349120, 13496320), (0, 7246714)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_29 : Walk.walkShort 16777213 24 14 table14 3 high14
    [(40960, 16777213), (225280, 16777213), (9349120, 13496320), (7246714, 10391916)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_30 : Walk.walkShort 16777213 24 14 table14 3 high14
    [(40960, 16777213), (225280, 16777213), (9349120, 13496320), (10391916, 15937063)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_31 : Walk.walkShort 16777213 24 14 table14 3 high14
    [(40960, 16777213), (225280, 16777213), (9349120, 13496320), (15937063, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short14_32 : Walk.walkShort 16777213 24 14 table14 4 high14
    [(40960, 16777213), (225280, 16777213), (13496320, 16777213)] = true := by decide +kernel

theorem upper14 : Upper 14 2047 high14 :=
  upper_short upper13 (by decide +kernel) <| .all (by decide) <|
    .cut 19456 (fine14 short14_1) <|
    .cut 22528 (fine14 short14_2) <|
    .cut 28672 (.all (by decide) <|
      .cut 34048 (fine14 short14_3) <|
      (fine14 short14_4)) <|
    .cut 40960 (.all (by decide) <|
      .cut 37888 (fine14 short14_5) <|
      .cut 65536 (fine14 short14_6) <|
      (fine14 short14_7)) <|
    (.all (by decide) <|
      .cut 52480 (fine14 short14_8) <|
      .cut 87040 (fine14 short14_9) <|
      .cut 114688 (fine14 short14_10) <|
      .cut 133120 (.all (by decide) <|
        .cut 778240 (fine14 short14_11) <|
        .cut 1939456 (fine14 short14_12) <|
        (fine14 short14_13)) <|
      .cut 188416 (.all (by decide) <|
        .cut 2289664 (fine14 short14_14) <|
        (fine14 short14_15)) <|
      .cut 225280 (.all (by decide) <|
        .cut 1515520 (fine14 short14_16) <|
        (fine14 short14_17)) <|
      (.all (by decide) <|
        .cut 367840 (fine14 short14_18) <|
        .cut 557056 (fine14 short14_19) <|
        .cut 888832 (fine14 short14_20) <|
        .cut 1262080 (fine14 short14_21) <|
        .cut 1884160 (fine14 short14_22) <|
        .cut 2050048 (fine14 short14_23) <|
        .cut 3543040 (fine14 short14_24) <|
        .cut 4372480 (fine14 short14_25) <|
        .cut 7524352 (fine14 short14_26) <|
        .cut 9349120 (fine14 short14_27) <|
        .cut 13496320 (.all (by decide) <|
          .cut 7246714 (fine14 short14_28) <|
          .cut 10391916 (fine14 short14_29) <|
          .cut 15937063 (fine14 short14_30) <|
          (fine14 short14_31)) <|
        (fine14 short14_32)))

theorem exact14 : Exact 14 2047 3346 :=
  exact_upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) has14 upper14

end CliqueTopology
