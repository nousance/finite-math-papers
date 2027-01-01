module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The last window of a path in Fixed corank, Section 6. Steps have indices
0 through 5R-1. The argument assumes the local tail bounds proved on the
page. It does not concern the probabilities of the steps.
-/

namespace FixedWindow

noncomputable section

variable {L R : ℕ} {W : ℕ → ℕ → ℝ} {costly : ℕ → Prop}
variable {err z : ℝ}

def Clear (costly : ℕ → Prop) (i j : ℕ) : Prop :=
  ∀ t, i ≤ t → t < j → ¬costly t

def Descent (W : ℕ → ℕ → ℝ) (costly : ℕ → Prop) (L : ℕ) (err : ℝ) : Prop :=
  ∀ t, t < L → ¬costly t → ∀ s, 2 ≤ s → W (t+1) s ≤ W t (s+1) + err

/-- Run the threshold backwards while indices increase forwards. -/
theorem run (step : Descent W costly L err) (i n s : ℕ)
    (size : i+n ≤ L) (lo : 2 ≤ s) (free : Clear costly i (i+n)) :
    W (i+n) s ≤ W i (s+n) + n * err := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have a := step (i+n) (by omega) (free (i+n) (by omega) (by omega)) s lo
    have b := ih (s+1) (by omega) (by omega) (fun t ht ht' => free t ht (by omega))
    rw [show s+n.succ = s+1+n by omega]
    push_cast
    rw [show i+n.succ = i+n+1 by omega]
    linarith only [a, b]

/-- After R uncharged steps the height-two tail is small. -/
theorem small_end (step : Descent W costly L err)
    (tail : ∀ i, i ≤ L → W i (2+R) ≤ z/4) (i : ℕ)
    (size : i ≤ L) (hi : R ≤ i) (free : Clear costly (i-R) i) :
    W i 2 ≤ z/4 + R * err := by
  have h := run step (i-R) R 2 (by omega) le_rfl (by rwa [Nat.sub_add_cancel hi])
  rw [Nat.sub_add_cancel hi] at h
  exact le_trans h (add_le_add_left (tail (i-R) (by omega)) _)

/-- With a large terminal tail, the path pays either at a pair starting
low, or at two distinct positions. The two width-one comparisons are
stated separately since only one of the two steps has to be uncharged. -/
theorem two_costs (hR : 0 < R) (hz : 0 < z) (he : 0 ≤ err)
    (margin : (2*(R:ℝ)+1) * err ≤ z/2)
    (pair : ℕ → Prop)
    (step : Descent W costly (5*R) err)
    (tail : ∀ i, i ≤ 5*R → W i (2+R) ≤ z/4)
    (one : ∀ t, t < 5*R → ¬pair t → W (t+1) 2 ≤ W t 1)
    (before : ∀ t, t < 5*R → ¬pair t → ¬costly t → W (t+1) 1 ≤ W t 2 + err)
    (dec : ∀ i, i ≤ 5*R → ∀ j, 2 ≤ j → W i j ≤ W i 2)
    (final : z < W (5*R) 2) :
    (∃ t, t < 5*R ∧ pair t ∧ W t 2 ≤ z) ∨
    (∃ i j, i < j ∧ j < 5*R ∧ costly i ∧ costly j) := by
  have total : z/4 + R * err < z := by linarith
  have last : ∃ t, 5*R-R ≤ t ∧ t < 5*R ∧ costly t := by
    by_contra h
    have f : Clear costly (5*R-R) (5*R) :=
      fun t ht ht' hc => h ⟨t, ht, ht', hc⟩
    exact (not_lt_of_ge (small_end step tail _ le_rfl (by omega) f))
      (total.trans final)
  obtain ⟨t,lo,hi,hc⟩ := last
  by_contra h
  have f : Clear costly 0 t := by
    intro i _ hit hci
    exact h (.inr ⟨i, t, hit, hi, hci, hc⟩)
  have s : Clear costly (t+1) (5*R) := by
    intro i hit hil hci
    exact h (.inr ⟨t, i, hit, hil, hc, hci⟩)
  have small (i : ℕ) (a : R ≤ i) (b : i ≤ t) :=
    small_end step tail i (by omega) a (fun j _ hj => f j (by omega) (by omega))
  have singles (i : ℕ) (a : R ≤ i) (b : i ≤ t) : ¬pair i :=
    fun hp => h (.inl ⟨i, by omega, hp, (small i a b).trans total.le⟩)
  have w := before (t-1) (by omega) (singles _ (by omega) (by omega))
    (f _ (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at w
  have w' := one t hi (singles _ (by omega) le_rfl)
  have mid := small (t-1) (by omega) (by omega)
  let n := 5*R-(t+1)
  have en : t+1+n = 5*R := by dsimp [n]; omega
  have after := run step (t+1) n 2 en.le le_rfl (by rwa [en])
  rw [en] at after
  have b : (n : ℝ) ≤ R := by
    have : n ≤ R := by dsimp [n]; omega
    exact_mod_cast this
  have e := mul_le_mul_of_nonneg_right b he
  have ar := dec (t+1) (by omega) (2+n) (by omega)
  linarith only [ar, e, after, w, w', mid, margin, final, hz]

end
end FixedWindow
