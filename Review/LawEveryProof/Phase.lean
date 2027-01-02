module

public import Review.LawEveryProof.Graphs
public import Review.LawEveryProof.Constants
public import FiniteMath.FiniteLaw.JSSChords
public import Mathlib.Data.ZMod.Units

@[expose] public section

/-!
# Small coranks: phases

Lemma "Phases", with chord lengths on the unit circle in place of the distance to the nearest integer. Two letters
`x₁`, `x₂` with distinct residues are fixed, `chord z` is the distance from `1` of the phase of `(x₁ - x₂) z`, and
`cap z = 1 - η (chord z / q)^2` takes the place of the paper's `U_0`. The first claim bounds the character sum
itself and not its square.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS

variable {ι : Type} {w : ι → ℝ} {c : ι → ℕ} {q J L : ℕ} [Fact q.Prime]

/-- The number `η`, a quarter of the smaller probability of the two letters. -/
def gap (w : ι → ℝ) (x₁ x₂ : ι) : ℝ := min (w x₁) (w x₂) / 4

/-- The distance from `1` of the phase of `(x₁ - x₂) z`. -/
def chord (c : ι → ℕ) (x₁ x₂ : ι) {N : ℕ} [NeZero N] (z : ZMod N) : ℝ :=
  ‖ZMod.stdAddChar (((c x₁ : ZMod N) - (c x₂ : ZMod N)) * z) - 1‖

/-- The bound for a character sum at `z`, as a function of `q z`. The paper writes `U_0`. -/
def cap (w : ι → ℝ) (c : ι → ℕ) (x₁ x₂ : ι) (q : ℕ) {N : ℕ} [NeZero N] (z : ZMod N) : ℝ :=
  1 - gap w x₁ x₂ * (chord c x₁ x₂ z / q) ^ 2

variable {x₁ x₂ : ι}

lemma gap_pos (hw : ∀ s, 0 < w s) : 0 < gap w x₁ x₂ := by
  have := lt_min (hw x₁) (hw x₂)
  unfold gap
  positivity

lemma gap_le [Fintype ι] (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) : gap w x₁ x₂ ≤ 1 / 4 := by
  have h : w x₁ ≤ 1 := by
    rw [← hs]
    exact single_le_sum (fun s _ => (hw s).le) (mem_univ x₁)
  have := (min_le_left (w x₁) (w x₂)).trans h
  unfold gap
  linarith

section Chords

variable {N : ℕ} [NeZero N]

lemma chord_nonneg (z : ZMod N) : 0 ≤ chord c x₁ x₂ z := norm_nonneg _

lemma chord_le_two (z : ZMod N) : chord c x₁ x₂ z ≤ 2 := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [AddChar.norm_apply, norm_one]
  norm_num

lemma chord_nsmul (i : ℕ) (z : ZMod N) : chord c x₁ x₂ (i • z) ≤ i * chord c x₁ x₂ z := by
  unfold chord
  rw [mul_smul_comm, AddChar.map_nsmul_eq_pow]
  exact chord_pow (AddChar.norm_apply _ _) i

lemma chord_sub (y z : ZMod N) : chord c x₁ x₂ (y - z) ≤ chord c x₁ x₂ y + chord c x₁ x₂ z := by
  unfold chord
  rw [mul_sub]
  generalize ((c x₁ : ZMod N) - (c x₂ : ZMod N)) * y = a
  generalize ((c x₁ : ZMod N) - (c x₂ : ZMod N)) * z = b
  calc
    _ = ‖(ZMod.stdAddChar (a - b) - 1) * ZMod.stdAddChar b‖ := by
      rw [norm_mul, AddChar.norm_apply, mul_one]
    _ = ‖(ZMod.stdAddChar a - 1) - (ZMod.stdAddChar b - 1)‖ := by
      rw [sub_mul, ← AddChar.map_add_eq_mul, sub_add_cancel, one_mul, sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _

lemma phase_le_chord [Fintype ι] (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hx : x₁ ≠ x₂) (z : ZMod N) :
    phase w c z ≤ 1 - gap w x₁ x₂ * chord c x₁ x₂ z ^ 2 := by
  have h : chord c x₁ x₂ z ≤
      ‖ZMod.stdAddChar ((c x₁ : ZMod N) * z) - ZMod.stdAddChar ((c x₂ : ZMod N) * z)‖ := by
    apply le_of_eq
    calc
      _ = ‖(ZMod.stdAddChar (((c x₁ : ZMod N) - (c x₂ : ZMod N)) * z) - 1) * ZMod.stdAddChar ((c x₂ : ZMod N) * z)‖ := by
        rw [norm_mul, AddChar.norm_apply, mul_one, chord]
      _ = _ := by rw [sub_mul (ZMod.stdAddChar _), ← AddChar.map_add_eq_mul, one_mul, sub_mul, sub_add_cancel]
  refine (weighted_chord_gap w (fun s => ZMod.stdAddChar ((c s : ZMod N) * z)) hw hs
    (fun s => AddChar.norm_apply _ _) hx (chord_nonneg z) h).trans_eq ?_
  unfold gap
  ring

lemma cap_nonneg [Fintype ι] (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (z : ZMod N) :
    0 ≤ cap w c x₁ x₂ q z := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have h1 : chord c x₁ x₂ z / q ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact (chord_le_two z).trans hq
  have h2 := pow_le_one₀ (n := 2) (div_nonneg (chord_nonneg z) (by linarith)) h1
  have h3 := gap_le (x₁ := x₁) (x₂ := x₂) hw hs
  have h4 := gap_pos (x₁ := x₁) (x₂ := x₂) hw
  unfold cap
  nlinarith

omit [Fact q.Prime] in
lemma cap_le_one (hw : ∀ s, 0 < w s) (z : ZMod N) : cap w c x₁ x₂ q z ≤ 1 := by
  have := gap_pos (x₁ := x₁) (x₂ := x₂) hw
  unfold cap
  exact sub_le_self _ (by positivity)

/-- The first claim: a character sum at `z` is bounded in terms of `q z`. -/
theorem phase_le_cap [Fintype ι] (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hx : x₁ ≠ x₂) (z : ZMod N) :
    phase w c z ≤ cap w c x₁ x₂ q (q • z) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  refine (phase_le_chord hw hs hx z).trans ?_
  have h1 : chord c x₁ x₂ (q • z) / q ≤ chord c x₁ x₂ z := by
    rw [div_le_iff₀' hq]
    exact chord_nsmul q z
  have h2 := pow_le_pow_left₀ (div_nonneg (chord_nonneg _) hq.le) h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 (gap_pos (x₁ := x₁) (x₂ := x₂) hw).le
  unfold cap
  linarith

/-- Phases that are not too close to `1` make the bound at most `dip`. -/
lemma cap_le_dip (hw : ∀ s, 0 < w s) {z : ZMod N} (hz : 1 / (q : ℝ) ^ L / 2 ≤ chord c x₁ x₂ z) :
    cap w c x₁ x₂ q z ≤ dip (gap w x₁ x₂) q L := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have h1 : 1 / (2 * (q : ℝ) ^ (L + 1)) ≤ chord c x₁ x₂ z / q := by
    rw [le_div_iff₀ hq]
    refine le_trans (le_of_eq ?_) hz
    rw [pow_succ]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
    (gap_pos (x₁ := x₁) (x₂ := x₂) hw).le
  unfold cap dip
  linarith

end Chords

section Grid

/-- The difference of two letters with distinct residues is a unit. -/
lemma isUnit_diff (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (J : ℕ) :
    IsUnit ((c x₁ : ZMod (q ^ J)) - (c x₂ : ZMod (q ^ J))) := by
  have h : ¬ (q : ℤ) ∣ (c x₁ : ℤ) - c x₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_ne_zero.mpr hx
  have hc : IsCoprime (((q ^ J : ℕ) : ℤ)) ((c x₁ : ℤ) - c x₂) := by
    push_cast
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr h).pow_left
  have := (ZMod.isUnit_intCast_iff_isCoprime _ (q ^ J)).mpr hc
  simpa using this

lemma chord_lower' (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) {z : ZMod (q ^ J)} (hz : z ≠ 0)
    (hL : (q ^ L : ℕ) • z = 0) : 1 / (q : ℝ) ^ L ≤ chord c x₁ x₂ z := by
  have hd : ((c x₁ : ZMod (q ^ J)) - (c x₂ : ZMod (q ^ J))) * z ≠ 0 := by
    rwa [Ne, (isUnit_diff hx J).mul_right_eq_zero]
  have hne : ZMod.stdAddChar (((c x₁ : ZMod (q ^ J)) - (c x₂ : ZMod (q ^ J))) * z) ≠ (1 : ℂ) := by
    rw [← (ZMod.stdAddChar (N := q ^ J)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne hd
  have hpow : ZMod.stdAddChar (((c x₁ : ZMod (q ^ J)) - (c x₂ : ZMod (q ^ J))) * z) ^ (q ^ L) = (1 : ℂ) := by
    rw [← AddChar.map_nsmul_eq_pow, ← mul_smul_comm, hL, mul_zero, AddChar.map_zero_eq_one]
  have h := JSS.chord_lower (pow_pos (Fact.out : q.Prime).pos L) (AddChar.norm_apply _ _) hne hpow
  rwa [Nat.cast_pow] at h

/-- The second claim: a nonzero frequency killed by `q^L` has a character sum at most `dip`. -/
theorem phase_le_dip [Fintype ι] (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) {z : ZMod (q ^ J)} (hz : z ≠ 0) (hL : (q ^ L : ℕ) • z = 0) :
    phase w c z ≤ dip (gap w x₁ x₂) q L := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hx' : x₁ ≠ x₂ := fun h => hx (by rw [h])
  refine (phase_le_chord hw hs hx' z).trans ?_
  have h1 : 1 / (2 * (q : ℝ) ^ (L + 1)) ≤ chord c x₁ x₂ z := by
    refine le_trans ?_ (chord_lower' hx hz hL)
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < q) L]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
    (gap_pos (x₁ := x₁) (x₂ := x₂) hw).le
  unfold dip
  linarith

private lemma grid_separated (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (φ : ZMod (q ^ L) →+ ZMod (q ^ J))
    (hφ : Function.Injective φ) (y : ZMod (q ^ J)) {x x' : ZMod (q ^ L)} (hne : x ≠ x') :
    1 / (q : ℝ) ^ L ≤ chord c x₁ x₂ (y + φ x) + chord c x₁ x₂ (y + φ x') := by
  have h : (q ^ L : ℕ) • (φ x - φ x') = 0 := by
    rw [← map_sub, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hsub := chord_sub (c := c) (x₁ := x₁) (x₂ := x₂) (y + φ x) (y + φ x')
  rw [add_sub_add_left_eq_sub] at hsub
  exact (chord_lower' hx (sub_ne_zero.mpr (hφ.ne hne)) h).trans hsub

/-- The third claim: at most one point of a shifted grid has a phase close to `1`. -/
theorem grid_sum_le [Fintype ι] (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q))
    (φ : ZMod (q ^ L) →+ ZMod (q ^ J)) (hφ : Function.Injective φ) (y : ZMod (q ^ J)) (T : ℕ) :
    ∑ x, cap w c x₁ x₂ q (y + φ x) ^ T ≤ 1 + (q : ℝ) ^ L * dip (gap w x₁ x₂) q L ^ T := by
  have hq := (Fact.out : q.Prime).two_le
  have hd : 0 ≤ dip (gap w x₁ x₂) q L :=
    (dip_pos ((gap_le hw hs).trans (by norm_num)) hq L).le
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image univ (fun x => chord c x₁ x₂ (y + φ x)) univ_nonempty
  have hrest : ∑ x ∈ univ.erase j, cap w c x₁ x₂ q (y + φ x) ^ T ≤
      (q : ℝ) ^ L * dip (gap w x₁ x₂) q L ^ T := by
    calc
      _ ≤ ∑ _x ∈ univ.erase j, dip (gap w x₁ x₂) q L ^ T := by
        apply sum_le_sum
        intro x hx'
        apply pow_le_pow_left₀ (cap_nonneg hw hs _) (cap_le_dip hw _)
        linarith only [grid_separated hx φ hφ y (mem_erase.mp hx').1, hmin x (mem_univ _)]
      _ ≤ ∑ _x : ZMod (q ^ L), dip (gap w x₁ x₂) q L ^ T :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => pow_nonneg hd T)
      _ = _ := by simp [ZMod.card]
  rw [← sum_erase_add _ _ hj, add_comm]
  exact add_le_add (pow_le_one₀ (cap_nonneg hw hs _) (cap_le_one hw _)) hrest

end Grid

end FiniteMath.LawEvery.Small
