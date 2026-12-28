module

public import Review.CliqueTopologyProof.SmallSetsShort
public import Review.CliqueTopologyProof.SmallSetsRuns
public import Review.CliqueTopologyProof.SmallSetsThirteenData

@[expose] public section

/-! # The shorter walks for 12 and 13 points -/

namespace CliqueTopology

/-- The least sums for 12 points, by the number of unused points: 635, 705, 783, 870, 966, 1073, 1192, 1250, 1260, 1265, 1267, 1268, 1269. -/
def table12 : ℕ := 0x4f504f404f304f104ec04e204a8043103c60366030f02c1027b

theorem table12_ok : Walk.Table 635 12 (Walk.look table12) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fine12 {fuel : ℕ} {W : List (ℕ × ℕ)} (h : Walk.walkShort 16777213 24 12 table12 fuel high12 W = true)
    (h8 : W.length + fuel ≤ 7 := by decide) : Walk.Fine 16777213 24 12 635 high12 W :=
  .part (by decide) (by decide) table12_ok h8 h

set_option maxHeartbeats 0 in
theorem short12_1 : Walk.walkShort 16777213 24 12 table12 6 high12
    [(0, 10240)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short12_2 : Walk.walkShort 16777213 24 12 table12 5 high12
    [(10240, 16777213), (0, 56320)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short12_3 : Walk.walkShort 16777213 24 12 table12 5 high12
    [(10240, 16777213), (56320, 16777213)] = true := by decide +kernel

theorem upper12 : Upper 12 635 high12 :=
  upper_short (exact11.upper (by decide +kernel) (by decide +kernel) has11) (by decide +kernel) <| .all (by decide) <|
    .cut 10240 (fine12 short12_1) <|
    (.all (by decide) <|
      .cut 56320 (fine12 short12_2) <|
      (fine12 short12_3))

theorem exact12_short : Exact 12 635 1027 :=
  exact_upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) has12 upper12

/-- The least sums for 13 points, by the number of unused points: 1267, 1407, 1563, 1736, 1928, 2142, 2380, 2495, 2514, 2524, 2529, 2531, 2532, 2533. -/
def table13 : ℕ := 0x9e509e409e309e109dc09d209bf094c085e078806c8061b057f04f3

theorem table13_ok : Walk.Table 1267 13 (Walk.look table13) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fine13 {fuel : ℕ} {W : List (ℕ × ℕ)} (h : Walk.walkShort 16777213 24 13 table13 fuel high13 W = true)
    (h8 : W.length + fuel ≤ 7 := by decide) : Walk.Fine 16777213 24 13 1267 high13 W :=
  .part (by decide) (by decide) table13_ok h8 h

set_option maxHeartbeats 0 in
theorem short13_1 : Walk.walkShort 16777213 24 13 table13 6 high13
    [(0, 20480)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short13_2 : Walk.walkShort 16777213 24 13 table13 5 high13
    [(20480, 16777213), (0, 112640)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short13_3 : Walk.walkShort 16777213 24 13 table13 5 high13
    [(20480, 16777213), (112640, 16777213)] = true := by decide +kernel

theorem upper13 : Upper 13 1267 high13 :=
  upper_short upper12 (by decide +kernel) <| .all (by decide) <|
    .cut 20480 (fine13 short13_1) <|
    (.all (by decide) <|
      .cut 112640 (fine13 short13_2) <|
      (fine13 short13_3))

theorem exact13_short : Exact 13 1267 1848 :=
  exact_upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) has13 upper13

end CliqueTopology
