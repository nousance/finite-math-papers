module

public import Review.CliqueTopologyProof.ShortFourteen
public import Review.CliqueTopologyProof.SmallSetsFifteenData

@[expose] public section

/-! # The shorter walk for 15 points, 1 of 5 -/

namespace CliqueTopology

/-- The least sums for 15 points, by the number of unused points: 3583, 3981, 4423, 4914, 5460, 6066, 6740, 7055, 7110, 7138, 7152, 7159, 7162, 7164, 7165, 7165. -/
def table15 : ℕ := 0x1bfd1bfd1bfc1bfa1bf71bf01be21bc61b8f1a5417b21554133211470f8d0dff

theorem table15_ok : Walk.Table 3583 15 (Walk.look table15) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fine15 {fuel : ℕ} {W : List (ℕ × ℕ)} (h : Walk.walkShort 16777213 24 15 table15 fuel (3821 :: high15) W = true)
    (h8 : W.length + fuel ≤ 7 := by decide) : Walk.Fine 16777213 24 15 3583 (3821 :: high15) W :=
  .part (by decide) (by decide) table15_ok h8 h

set_option maxHeartbeats 0 in
theorem short15_1 : Walk.walkShort 16777213 24 15 table15 6 (3821 :: high15)
    [(0, 33536)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_2 : Walk.walkShort 16777213 24 15 table15 6 (3821 :: high15)
    [(33536, 34304)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_3 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(34304, 35840), (0, 38912)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_4 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(34304, 35840), (38912, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_5 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(35840, 38912), (0, 40448)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_6 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(35840, 38912), (40448, 45056)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_7 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(35840, 38912), (45056, 58880)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_8 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(35840, 38912), (58880, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_9 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(38912, 45056), (0, 43520)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_10 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(38912, 45056), (43520, 48128)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_11 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(38912, 45056), (48128, 57344)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_12 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(38912, 45056), (57344, 84992)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_13 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(38912, 45056), (84992, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_14 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(45056, 57344), (0, 49664)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_15 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(45056, 57344), (49664, 54272)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_16 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(45056, 57344), (54272, 63488)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_17 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(45056, 57344), (63488, 81920)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_18 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(45056, 57344), (81920, 118784)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_19 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(45056, 57344), (118784, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_20 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (0, 61376)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_21 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (61376, 66560)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_22 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (66560, 75776)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_23 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (75776, 94208)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_24 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (94208, 131072)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_25 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (131072, 149504)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_26 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (149504, 186368)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_27 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (186368, 204800), (0, 3835904)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_28 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (186368, 204800), (3835904, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_29 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(57344, 81920), (204800, 241664)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_30 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (241664, 352256), (0, 1900544)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_31 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (241664, 352256), (1900544, 6877184)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_32 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (241664, 352256), (6877184, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_33 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (352256, 16777213), (0, 7485440)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_34 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(57344, 81920), (352256, 16777213), (7485440, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_35 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(81920, 16777213), (0, 86528)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_36 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(81920, 16777213), (86528, 91136)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_37 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(81920, 16777213), (91136, 100352)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_38 : Walk.walkShort 16777213 24 15 table15 5 (3821 :: high15)
    [(81920, 16777213), (100352, 118784)] = true := by decide +kernel

end CliqueTopology
