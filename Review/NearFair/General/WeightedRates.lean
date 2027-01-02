module
public import Review.NearFair.General.UniformRatesExtra
@[expose] public section
namespace NearFair.General
open Finset Tikhomirov Filter Topology
noncomputable section

theorem uniformExp_of_strictRate {F : ℕ → ℝ → ℝ} {s : ℝ}
    (hF : StrictRate F s) : UniformExp F s := by
  obtain ⟨a, ha, has, hF⟩ := hF
  exact uniformExp_mono ha.le has.le hF

theorem upperRate_of_strictRate {F : ℕ → ℝ → ℝ} {s : ℝ}
    (hF : StrictRate F s) : UpperRate F s := by
  obtain ⟨a, ha, has, hF⟩ := hF
  intro b hb
  exact uniformExp_mono ha.le (has.trans hb).le hF

theorem upperRate_of_le {F G : ℕ → ℝ → ℝ} {s w : ℝ} {N : ℕ}
    (hw : 0 < w) (hFG : ∀ n, N ≤ n → ∀ p, |p - 1 / 2| ≤ w → F n p ≤ G n p)
    (hG : UpperRate G s) : UpperRate F s := by
  intro b hb
  exact uniformExp_of_le hw hFG (hG b hb)

theorem upperRate_add {F G : ℕ → ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hF : UpperRate F s) (hG : UpperRate G s) : UpperRate (fun n p => F n p + G n p) s := by
  intro b hb
  simpa only [max_self] using uniformExp_add (hs.trans hb.le) (hs.trans hb.le) (hF b hb) (hG b hb)

theorem upperRate_poly {F : ℕ → ℝ → ℝ} {s B : ℝ} (hs : 0 ≤ s)
    (hB : 0 ≤ B) (d : ℕ) (hF : UpperRate F s) :
    UpperRate (fun n p => B * (n : ℝ) ^ d * F n p) s := by
  intro b hb
  obtain ⟨a, hsa, hab⟩ := exists_between hb
  exact uniformExp_poly (hs.trans_lt hsa) hab hB d (hF a hsa)

theorem upperRate_shift {F : ℕ → ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (j : ℕ) (hF : UpperRate F s) : UpperRate (fun n p => F (n - j) p) s := by
  intro b hb
  obtain ⟨a, hsa, ha⟩ := exists_between (lt_min hb hs1)
  have hab := ha.trans_le (min_le_left _ _)
  have ha1 := ha.le.trans (min_le_right _ _)
  exact uniformExp_mono (hs.trans_lt hsa).le hab.le
    (uniformExp_shift (hs.trans_lt hsa) ha1 j (hF a hsa))

/-- A strict gap at the fair endpoint persists on some fixed positive bias window. -/
theorem strictRate_bias_mul_uniform {F : ℕ → ℝ → ℝ} {a b : ℝ} (s : ℕ)
    (ha : 0 < a) (hgap : (1 / 2 : ℝ) ^ s * a < b) (hF : UniformExp F a)
    (hF0 : ∀ n p, 0 ≤ p → p ≤ 1 → 0 ≤ F n p) :
    StrictRate (fun n p => (max p (1 - p)) ^ (s * n) * F n p) b := by
  have hgap' : (1 / 2 : ℝ) ^ s < b / a := (lt_div_iff₀ ha).mpr hgap
  obtain ⟨c, hc, hca⟩ := exists_between hgap'
  have hc0 : 0 < c := (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s).trans hc
  refine ⟨c * a, mul_pos hc0 ha, (lt_div_iff₀ ha).mp hca, ?_⟩
  exact uniformExp_mul hc0.le ha.le (uniformExp_bias_power s hc) hF hF0

theorem strictRate_bias_mul {F : ℕ → ℝ → ℝ} {t : ℝ} (s : ℕ)
    (hF : StrictRate F t) (hF0 : ∀ n p, 0 ≤ p → p ≤ 1 → 0 ≤ F n p) :
    StrictRate (fun n p => (max p (1 - p)) ^ (s * n) * F n p)
      ((1 / 2 : ℝ) ^ s * t) := by
  obtain ⟨a, ha, hat, hF⟩ := hF
  exact strictRate_bias_mul_uniform s ha
    (mul_lt_mul_of_pos_left hat (pow_pos (by norm_num) s)) hF hF0

theorem strictRate_bias_mul_upper {F : ℕ → ℝ → ℝ} {t b : ℝ} (s : ℕ)
    (ht : 0 ≤ t) (hgap : (1 / 2 : ℝ) ^ s * t < b) (hF : UpperRate F t)
    (hF0 : ∀ n p, 0 ≤ p → p ≤ 1 → 0 ≤ F n p) :
    StrictRate (fun n p => (max p (1 - p)) ^ (s * n) * F n p) b := by
  have hs : 0 < (1 / 2 : ℝ) ^ s := pow_pos (by norm_num) s
  have hg : t < b / ((1 / 2 : ℝ) ^ s) := (lt_div_iff₀ hs).mpr (by simpa only [mul_comm] using hgap)
  obtain ⟨a, hta, hag⟩ := exists_between hg
  have hg' : (1 / 2 : ℝ) ^ s * a < b := by
    simpa only [mul_comm] using (lt_div_iff₀ hs).mp hag
  exact strictRate_bias_mul_uniform s (ht.trans_lt hta) hg' (hF a hta) hF0

theorem upperRate_bias_mul {F : ℕ → ℝ → ℝ} {t : ℝ} (s : ℕ) (ht : 0 ≤ t)
    (hF : UpperRate F t) (hF0 : ∀ n p, 0 ≤ p → p ≤ 1 → 0 ≤ F n p) :
    UpperRate (fun n p => (max p (1 - p)) ^ (s * n) * F n p)
      ((1 / 2 : ℝ) ^ s * t) := by
  intro b hb
  exact uniformExp_of_strictRate (strictRate_bias_mul_upper s ht hb hF hF0)

end
end NearFair.General
