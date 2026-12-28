module

public import Review.CliqueTopologyProof.ShortFifteenThree

@[expose] public section

/-! # The shorter walk for 15 points, 4 of 5 -/

namespace CliqueTopology

set_option maxHeartbeats 0 in
theorem short15_108 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (657920, 678656)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_109 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (678656, 782336)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_110 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (782336, 865280), (0, 9638214)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_111 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (782336, 865280), (9638214, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_112 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (865280, 906752)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_113 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (906752, 1114112)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_114 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1114112, 1280000), (0, 11611712)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_115 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1114112, 1280000), (11611712, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_116 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1280000, 1362944), (0, 12922095)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_117 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1280000, 1362944), (12922095, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_118 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1362944, 1591040)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_119 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1591040, 1777664)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_120 : Walk.walkShort 16777213 24 15 table15 4 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1777664, 1921027)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_121 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (0, 1233322)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_122 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (1233322, 1912620)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_123 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (1912620, 2224179)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_124 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (2224179, 2527331)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_125 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (2527331, 2760835)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_126 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (2760835, 3172951)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_127 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (3172951, 3588363)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_128 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (3588363, 4006619)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_129 : Walk.walkShort 16777213 24 15 table15 2 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (4006619, 4020547), (0, 7320979)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_130 : Walk.walkShort 16777213 24 15 table15 2 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (4006619, 4020547), (7320979, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_131 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (4020547, 5693588)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_132 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (5693588, 7279548)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_133 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (7279548, 8508970)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_134 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (8508970, 9466149)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_135 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (9466149, 9965781)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_136 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (9965781, 10002278)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_137 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (10002278, 11983992)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_138 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (11983992, 12988894)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_139 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (12988894, 14350259)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_140 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (14350259, 14501835)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_141 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (14501835, 15341116)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_142 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (15341116, 15843567)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_143 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (1921027, 2109440), (15843567, 16777213)] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem short15_144 : Walk.walkShort 16777213 24 15 table15 3 (3821 :: high15)
    [(81920, 16777213), (450560, 16777213), (2109440, 2275328), (0, 10905407)] = true := by decide +kernel

end CliqueTopology
