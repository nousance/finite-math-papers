module
public import Review.NearFair.CopyRelative
public import Review.NearFair.Coarse
@[expose] public section
namespace NearFair.General
open Finset Tikhomirov Filter Topology
noncomputable section

/-- An eventual geometric bound, uniform on a fixed positive symmetric window. -/
def UniformExp (F : ℕ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w → F n p ≤ C * r ^ n

def StrictRate (F : ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < s ∧ UniformExp F r

def UpperRate (F : ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ r : ℝ, s < r → UniformExp F r

theorem uniformExp_mono {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hF : UniformExp F a) : UniformExp F b := by
  obtain ⟨w, C, hw, hwcap, hC, N, hN⟩ := hF
  refine ⟨w, C, hw, hwcap, hC, N, ?_⟩
  intro n hn p hp
  exact (hN n hn p hp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab n) hC.le)

theorem uniformExp_of_le {F G : ℕ → ℝ → ℝ} {a w₀ : ℝ} {N₀ : ℕ}
    (hw₀ : 0 < w₀) (hFG : ∀ n, N₀ ≤ n → ∀ p, |p - 1 / 2| ≤ w₀ → F n p ≤ G n p)
    (hG : UniformExp G a) : UniformExp F a := by
  obtain ⟨w, C, hw, hwcap, hC, N, hN⟩ := hG
  refine ⟨min w₀ w, C, lt_min hw₀ hw, (min_le_right _ _).trans hwcap, hC, N₀ + N, ?_⟩
  intro n hn p hp
  exact (hFG n (by omega) p (hp.trans (min_le_left _ _))).trans
    (hN n (by omega) p (hp.trans (min_le_right _ _)))

theorem uniformExp_add {F G : ℕ → ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : UniformExp F a) (hG : UniformExp G b) :
    UniformExp (fun n p => F n p + G n p) (max a b) := by
  obtain ⟨wF, C, hwF, hwFc, hC, NF, hF⟩ := uniformExp_mono ha (le_max_left a b) hF
  obtain ⟨wG, D, hwG, _, hD, NG, hG⟩ := uniformExp_mono hb (le_max_right a b) hG
  refine ⟨min wF wG, C + D, lt_min hwF hwG, (min_le_left _ _).trans hwFc,
    add_pos hC hD, NF + NG, ?_⟩
  intro n hn p hp
  have hf := hF n (by omega) p (hp.trans (min_le_left _ _))
  have hg := hG n (by omega) p (hp.trans (min_le_right _ _))
  nlinarith only [hf, hg]

theorem uniformExp_poly {F : ℕ → ℝ → ℝ} {a b B : ℝ}
    (ha : 0 < a) (hab : a < b) (hB : 0 ≤ B) (d : ℕ) (hF : UniformExp F a) :
    UniformExp (fun n p => B * (n : ℝ) ^ d * F n p) b := by
  obtain ⟨w, C, hw, hwcap, hC, N, hN⟩ := hF
  obtain ⟨NP, hP⟩ := exists_polynomial_geometric_bound ha hab (mul_nonneg hB hC.le) d
  refine ⟨w, 1, hw, hwcap, by norm_num, N + NP, ?_⟩
  intro n hn p hp
  have hf := mul_le_mul_of_nonneg_left (hN n (by omega) p hp)
    (show 0 ≤ B * (n : ℝ) ^ d by positivity)
  have hh := hP n (by omega)
  norm_num only [one_mul]
  nlinarith only [hf, hh]

theorem uniformExp_shift {F : ℕ → ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (j : ℕ) (hF : UniformExp F a) :
    UniformExp (fun n p => F (n - j) p) a := by
  obtain ⟨w, C, hw, hwcap, hC, N, hN⟩ := hF
  refine ⟨w, C * (a ^ j)⁻¹, hw, hwcap, by positivity, N + j, ?_⟩
  intro n hn p hp
  have hf := hN (n - j) (by omega) p hp
  have hs := pow_missing_rows_le ha ha1 (Nat.sub_le n j) (by omega : n - (n - j) ≤ j)
  exact hf.trans ((mul_le_mul_of_nonneg_left hs hC.le).trans_eq (by ring))

theorem uniformExp_mul {F G : ℕ → ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hF : UniformExp F a) (hG : UniformExp G b)
    (hG0 : ∀ n p, 0 ≤ p → p ≤ 1 → 0 ≤ G n p) :
    UniformExp (fun n p => F n p * G n p) (a * b) := by
  obtain ⟨wF, C, hwF, hwFc, hC, NF, hF⟩ := hF
  obtain ⟨wG, D, hwG, _, hD, NG, hG⟩ := hG
  refine ⟨min wF wG, C * D, lt_min hwF hwG, (min_le_left _ _).trans hwFc,
    mul_pos hC hD, NF + NG, ?_⟩
  intro n hn p hp
  have hpF := hp.trans (min_le_left wF wG)
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hpF).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hpF).2]
  have hf := hF n (by omega) p hpF
  have hg := hG n (by omega) p (hp.trans (min_le_right _ _))
  calc _ ≤ (C * a ^ n) * (D * b ^ n) := mul_le_mul hf hg (hG0 n p hp0 hp1) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem uniformExp_geometric {a : ℝ} (_ha : 0 ≤ a) :
    UniformExp (fun n (_ : ℝ) => a ^ n) a :=
  ⟨1 / 200, 1, by norm_num, le_rfl, by norm_num, 0, fun n _ _ _ => by simp⟩

theorem strictRate_add {F G : ℕ → ℝ → ℝ} {s : ℝ}
    (hF : StrictRate F s) (hG : StrictRate G s) : StrictRate (fun n p => F n p + G n p) s := by
  obtain ⟨a, ha, has, hF⟩ := hF
  obtain ⟨b, hb, hbs, hG⟩ := hG
  exact ⟨max a b, ha.trans_le (le_max_left _ _), max_lt has hbs, uniformExp_add ha.le hb.le hF hG⟩

theorem strictRate_poly {F : ℕ → ℝ → ℝ} {s B : ℝ}
    (hB : 0 ≤ B) (d : ℕ) (hF : StrictRate F s) :
    StrictRate (fun n p => B * (n : ℝ) ^ d * F n p) s := by
  obtain ⟨a, ha, has, hF⟩ := hF
  obtain ⟨b, hab, hbs⟩ := exists_between has
  exact ⟨b, ha.trans hab, hbs, uniformExp_poly ha hab hB d hF⟩

theorem strictRate_shift {F : ℕ → ℝ → ℝ} {s : ℝ} (hs : s ≤ 1)
    (j : ℕ) (hF : StrictRate F s) : StrictRate (fun n p => F (n - j) p) s := by
  obtain ⟨a, ha, has, hF⟩ := hF
  exact ⟨a, ha, has, uniformExp_shift ha (has.le.trans hs) j hF⟩

end
end NearFair.General
