module

public import Review.CliqueTopologyProof.ShortFifteenFive
public import Review.CliqueTopologyProof.Search15

@[expose] public section

/-! # The sizes for 15 points -/

namespace CliqueTopology

theorem upper15 : Upper 15 3583 (3821 :: high15) :=
  upper_short upper14 (by decide +kernel) <| .all (by decide) <|
    .cut 33536 (fine15 short15_1) <|
    .cut 34304 (fine15 short15_2) <|
    .cut 35840 (.all (by decide) <|
      .cut 38912 (fine15 short15_3) <|
      (fine15 short15_4)) <|
    .cut 38912 (.all (by decide) <|
      .cut 40448 (fine15 short15_5) <|
      .cut 45056 (fine15 short15_6) <|
      .cut 58880 (fine15 short15_7) <|
      (fine15 short15_8)) <|
    .cut 45056 (.all (by decide) <|
      .cut 43520 (fine15 short15_9) <|
      .cut 48128 (fine15 short15_10) <|
      .cut 57344 (fine15 short15_11) <|
      .cut 84992 (fine15 short15_12) <|
      (fine15 short15_13)) <|
    .cut 57344 (.all (by decide) <|
      .cut 49664 (fine15 short15_14) <|
      .cut 54272 (fine15 short15_15) <|
      .cut 63488 (fine15 short15_16) <|
      .cut 81920 (fine15 short15_17) <|
      .cut 118784 (fine15 short15_18) <|
      (fine15 short15_19)) <|
    .cut 81920 (.all (by decide) <|
      .cut 61376 (fine15 short15_20) <|
      .cut 66560 (fine15 short15_21) <|
      .cut 75776 (fine15 short15_22) <|
      .cut 94208 (fine15 short15_23) <|
      .cut 131072 (fine15 short15_24) <|
      .cut 149504 (fine15 short15_25) <|
      .cut 186368 (fine15 short15_26) <|
      .cut 204800 (.all (by decide) <|
        .cut 3835904 (fine15 short15_27) <|
        (fine15 short15_28)) <|
      .cut 241664 (fine15 short15_29) <|
      .cut 352256 (.all (by decide) <|
        .cut 1900544 (fine15 short15_30) <|
        .cut 6877184 (fine15 short15_31) <|
        (fine15 short15_32)) <|
      (.all (by decide) <|
        .cut 7485440 (fine15 short15_33) <|
        (fine15 short15_34))) <|
    (.all (by decide) <|
      .cut 86528 (fine15 short15_35) <|
      .cut 91136 (fine15 short15_36) <|
      .cut 100352 (fine15 short15_37) <|
      .cut 118784 (fine15 short15_38) <|
      .cut 128000 (.all (by decide) <|
        .cut 1943552 (fine15 short15_39) <|
        (fine15 short15_40)) <|
      .cut 155648 (fine15 short15_41) <|
      .cut 174080 (.all (by decide) <|
        .cut 259328 (fine15 short15_42) <|
        .cut 694784 (fine15 short15_43) <|
        .cut 985088 (fine15 short15_44) <|
        .cut 1980416 (fine15 short15_45) <|
        .cut 3473408 (fine15 short15_46) <|
        (fine15 short15_47)) <|
      .cut 229376 (.all (by decide) <|
        .cut 879104 (fine15 short15_48) <|
        .cut 2869760 (fine15 short15_49) <|
        (fine15 short15_50)) <|
      .cut 266240 (.all (by decide) <|
        .cut 257888 (fine15 short15_51) <|
        .cut 281216 (fine15 short15_52) <|
        .cut 312320 (fine15 short15_53) <|
        .cut 333056 (fine15 short15_54) <|
        .cut 395264 (fine15 short15_55) <|
        .cut 436736 (fine15 short15_56) <|
        .cut 498944 (fine15 short15_57) <|
        .cut 561152 (fine15 short15_58) <|
        .cut 644096 (fine15 short15_59) <|
        .cut 706304 (fine15 short15_60) <|
        .cut 892928 (fine15 short15_61) <|
        .cut 934400 (fine15 short15_62) <|
        .cut 1141760 (fine15 short15_63) <|
        .cut 1556480 (fine15 short15_64) <|
        .cut 1639424 (fine15 short15_65) <|
        .cut 2054144 (fine15 short15_66) <|
        .cut 2551808 (fine15 short15_67) <|
        .cut 3547136 (fine15 short15_68) <|
        .cut 4044800 (fine15 short15_69) <|
        .cut 5869568 (fine15 short15_70) <|
        .cut 8855552 (fine15 short15_71) <|
        (fine15 short15_72)) <|
      .cut 376832 (.all (by decide) <|
        .cut 432128 (fine15 short15_73) <|
        .cut 598016 (fine15 short15_74) <|
        .cut 680960 (fine15 short15_75) <|
        .cut 929792 (fine15 short15_76) <|
        .cut 1095680 (fine15 short15_77) <|
        .cut 1344512 (fine15 short15_78) <|
        .cut 1593344 (fine15 short15_79) <|
        .cut 1925120 (fine15 short15_80) <|
        .cut 2091008 (fine15 short15_81) <|
        .cut 2547200 (fine15 short15_82) <|
        .cut 3915776 (fine15 short15_83) <|
        .cut 4579328 (fine15 short15_84) <|
        .cut 5657600 (fine15 short15_85) <|
        .cut 8892416 (fine15 short15_86) <|
        (fine15 short15_87)) <|
      .cut 450560 (.all (by decide) <|
        .cut 433856 (fine15 short15_88) <|
        .cut 496064 (fine15 short15_89) <|
        .cut 604928 (fine15 short15_90) <|
        .cut 791552 (fine15 short15_91) <|
        .cut 1040384 (fine15 short15_92) <|
        .cut 1289216 (fine15 short15_93) <|
        .cut 2035712 (fine15 short15_94) <|
        .cut 2533376 (fine15 short15_95) <|
        .cut 4026368 (fine15 short15_96) <|
        .cut 7178240 (fine15 short15_97) <|
        .cut 13979648 (fine15 short15_98) <|
        (fine15 short15_99)) <|
      (.all (by decide) <|
        .cut 451208 (.all (by decide) <|
          .cut 6162385 (fine15 short15_100) <|
          .cut 12062623 (fine15 short15_101) <|
          (fine15 short15_102)) <|
        .cut 492032 (fine15 short15_103) <|
        .cut 533504 (fine15 short15_104) <|
        .cut 554240 (fine15 short15_105) <|
        .cut 616448 (fine15 short15_106) <|
        .cut 657920 (fine15 short15_107) <|
        .cut 678656 (fine15 short15_108) <|
        .cut 782336 (fine15 short15_109) <|
        .cut 865280 (.all (by decide) <|
          .cut 9638214 (fine15 short15_110) <|
          (fine15 short15_111)) <|
        .cut 906752 (fine15 short15_112) <|
        .cut 1114112 (fine15 short15_113) <|
        .cut 1280000 (.all (by decide) <|
          .cut 11611712 (fine15 short15_114) <|
          (fine15 short15_115)) <|
        .cut 1362944 (.all (by decide) <|
          .cut 12922095 (fine15 short15_116) <|
          (fine15 short15_117)) <|
        .cut 1591040 (fine15 short15_118) <|
        .cut 1777664 (fine15 short15_119) <|
        .cut 1921027 (fine15 short15_120) <|
        .cut 2109440 (.all (by decide) <|
          .cut 1233322 (fine15 short15_121) <|
          .cut 1912620 (fine15 short15_122) <|
          .cut 2224179 (fine15 short15_123) <|
          .cut 2527331 (fine15 short15_124) <|
          .cut 2760835 (fine15 short15_125) <|
          .cut 3172951 (fine15 short15_126) <|
          .cut 3588363 (fine15 short15_127) <|
          .cut 4006619 (fine15 short15_128) <|
          .cut 4020547 (.all (by decide) <|
            .cut 7320979 (fine15 short15_129) <|
            (fine15 short15_130)) <|
          .cut 5693588 (fine15 short15_131) <|
          .cut 7279548 (fine15 short15_132) <|
          .cut 8508970 (fine15 short15_133) <|
          .cut 9466149 (fine15 short15_134) <|
          .cut 9965781 (fine15 short15_135) <|
          .cut 10002278 (fine15 short15_136) <|
          .cut 11983992 (fine15 short15_137) <|
          .cut 12988894 (fine15 short15_138) <|
          .cut 14350259 (fine15 short15_139) <|
          .cut 14501835 (fine15 short15_140) <|
          .cut 15341116 (fine15 short15_141) <|
          .cut 15843567 (fine15 short15_142) <|
          (fine15 short15_143)) <|
        .cut 2275328 (.all (by decide) <|
          .cut 10905407 (fine15 short15_144) <|
          (fine15 short15_145)) <|
        .cut 2524160 (fine15 short15_146) <|
        .cut 3104768 (fine15 short15_147) <|
        .cut 3768320 (.all (by decide) <|
          .cut 5681560 (fine15 short15_148) <|
          .cut 11540742 (fine15 short15_149) <|
          (fine15 short15_150)) <|
        .cut 4100096 (.all (by decide) <|
          .cut 4639882 (fine15 short15_151) <|
          .cut 7790697 (fine15 short15_152) <|
          .cut 11568871 (fine15 short15_153) <|
          .cut 16057202 (fine15 short15_154) <|
          (fine15 short15_155)) <|
        .cut 4597760 (fine15 short15_156) <|
        .cut 5758976 (fine15 short15_157) <|
        .cut 7086080 (.all (by decide) <|
          .cut 6598784 (fine15 short15_158) <|
          .cut 14783361 (fine15 short15_159) <|
          (fine15 short15_160)) <|
        .cut 7749632 (fine15 short15_161) <|
        .cut 8744960 (.all (by decide) <|
          .cut 4636711 (fine15 short15_162) <|
          .cut 8962240 (fine15 short15_163) <|
          .cut 12576993 (fine15 short15_164) <|
          .cut 16740339 (fine15 short15_165) <|
          (fine15 short15_166)) <|
        .cut 9574400 (fine15 short15_167) <|
        .cut 10215427 (.all (by decide) <|
          .cut 9593347 (fine15 short15_168) <|
          (fine15 short15_169)) <|
        .cut 13721600 (.all (by decide) <|
          .cut 9828080 (fine15 short15_170) <|
          .cut 15369011 (fine15 short15_171) <|
          (fine15 short15_172)) <|
        .cut 15048704 (.all (by decide) <|
          .cut 7041030 (fine15 short15_173) <|
          .cut 14555268 (fine15 short15_174) <|
          (fine15 short15_175)) <|
        (.all (by decide) <|
          .cut 8431642 (fine15 short15_176) <|
          .cut 15107653 (fine15 short15_177) <|
          (fine15 short15_178))))

-- Without this line the elaborator unfolds the finite sets for the numeral 15.
attribute [local irreducible] CliqueCounts.spectrum T T₀

/-- All that is said about 15 points. -/
theorem but15 : (CliqueCounts.spectrum 15 : Set ℕ) \ T₀ 15 = {3821} ∧ T 15 = T₀ 15 ∪ Set.Icc 2 15 ∧
    ((T₀ 15).ncard = 6091 ∧ (CliqueCounts.spectrum 15).card = 6091+1) ∧ sInf {k | 2 ≤ k ∧ k ∉ T 15} = 3583 :=
  exact_but (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) has15 upper15 mem_15
    (by simpa using Search.not_15 (n := 15) le_rfl)

end CliqueTopology
