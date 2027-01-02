module

public import Review.BallsFiniteSearchProof.Search
public import Review.BallsSwitchProof.Final

@[expose] public section

/-! # The finite search in terms of explicit tables -/

noncomputable section
namespace BallsFin
open Finset BallsMove
open BallsStab (Full)
open BallsSw (Table ball ball_eq)
open scoped Classical

/-- t full blocks along the diagonal, then Y. -/
def withBlocks (d t : ℕ) {m : ℕ} (Y : Table m) : Table (t * d + m) := fun i j =>
  if hi : t * d ≤ i.val then
    if hj : t * d ≤ j.val then Y ⟨i.val - t * d, by omega⟩ ⟨j.val - t * d, by omega⟩ else false
  else if t * d ≤ j.val then false else decide (i.val / d = j.val / d)

def wb (d t : ℕ) {m : ℕ} (Y : Table m) : Table (t * d + m) := fun i j =>
  Fin.addCases (fun a => Fin.addCases (fun b => decide (a.val / d = b.val / d)) (fun _ => false) j)
    (fun a => Fin.addCases (fun _ => false) (fun b => Y a b) j) i

lemma wb_eq (d t : ℕ) {m : ℕ} (Y : Table m) : wb d t Y = withBlocks d t Y := by
  funext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp [wb, withBlocks, not_le.mpr a.2, not_le.mpr b.2]

/-- The first d lines and the others. -/
def front (d t m : ℕ) : Fin ((t + 1) * d + m) ≃ Fin d ⊕ Fin (t * d + m) :=
  (finCongr (by ring)).trans finSumFinEquiv.symm

lemma front_l (d t m : ℕ) (a : Fin d) : ((front d t m).symm (.inl a)).val = a.val := by
  simp [front]
lemma front_r (d t m : ℕ) (a : Fin (t * d + m)) : ((front d t m).symm (.inr a)).val = d + a.val := by
  simp [front]

lemma step (d t : ℕ) (hd : 0 < d) {m : ℕ} (Y : Table m) :
    Same (withBlocks d (t + 1) Y) (adj d (withBlocks d t Y)) (front d t m) (front d t m) := by
  intro i j
  obtain ⟨x, rfl⟩ := (front d t m).symm.surjective i
  obtain ⟨y, rfl⟩ := (front d t m).symm.surjective j
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have e : (t + 1) * d = d + t * d := by ring
  have q (k : ℕ) : (d + k) / d = k / d + 1 := by rw [add_comm, Nat.add_div_right _ hd]
  rcases x with x | x <;> rcases y with y | y
  · have hx := x.2; have hy := y.2
    simp only [withBlocks, front_l, adj, e]
    rw [dif_neg (by omega), if_neg (by omega), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]; simp
  · have hx := x.2
    simp only [withBlocks, front_l, front_r, adj, e]
    rw [dif_neg (by omega), Nat.div_eq_of_lt hx, q]; simp
  · have hy := y.2
    simp only [withBlocks, front_l, front_r, adj, e]
    split_ifs
    · omega
    · rfl
    · rfl
    · rw [Nat.div_eq_of_lt hy, q]; simp
  · simp only [withBlocks, front_r, adj, e, q, Nat.add_le_add_iff_left, Nat.add_sub_add_left,
      Nat.add_right_cancel_iff]

lemma zero_blocks (d : ℕ) {m : ℕ} (Y : Table m) (e : Fin (0 * d + m) ≃ Fin m)
    (he : ∀ i, (e i).val = i.val) : Same (withBlocks d 0 Y) Y e e := by
  intro i j
  simp only [withBlocks, zero_mul, Nat.zero_le, dif_pos, Nat.sub_zero]
  congr 1 <;> exact Fin.ext (by simp [he])

theorem explicit {d : ℕ} (hd : 0 < d) {m : ℕ} (Y : Table m) (hY : Regular Y d) (t : ℕ) :
    Regular (withBlocks d t Y) d ∧ F (withBlocks d t Y) d = F Y d + t * Hn d ^ 2 ∧
      #(changes (withBlocks d t Y) d) = val d t Y := by
  induction t with
  | zero =>
    have hs := zero_blocks d Y (finCongr (by simp)) (fun i => by simp)
    have hr := (same_regular hs).mpr hY
    refine ⟨hr, by rw [same_F hs]; simp, by rw [same_changes hs hr]; simp [val]⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := step d t hd Y
    have hr := (same_regular hs).mpr (adj_regular.mpr h1)
    refine ⟨hr, ?_, ?_⟩
    · rw [same_F hs, F_adj, h2, Hn]; ring
    · rw [same_changes hs hr, changes_adj h1, h2, h3, val, val, Nat.choose_succ_succ' t 1,
        Nat.choose_one_right]
      ring

/-- The largest ball of radius one. -/
def M (n d : ℕ) : ℕ := (univ.filter fun X : Table n => Regular X d).sup fun X => ball 1 X

lemma M_eq {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : M n d = 1 + top n d := by
  obtain ⟨X, hX, hm⟩ := top_mem hd hn
  apply le_antisymm
  · refine Finset.sup_le fun Z hZ => ?_
    rw [ball_eq _ (mem_filter.mp hZ).2]
    exact Nat.add_le_add_left (top_ge (mem_filter.mp hZ).2) 1
  · rw [← hm, ← ball_eq _ hX]
    exact le_sup (f := fun X : Table n => ball 1 X) (mem_filter.mpr ⟨mem_univ _, hX⟩)

theorem residual {d : ℕ} (hd : 0 < d) {m : ℕ} (Y : Table m) (hY : Regular Y d) (t : ℕ) :
    Regular (withBlocks d t Y) d ∧ ball 1 (withBlocks d t Y) - 1 =
      t.choose 2 * ((2 * d).choose d - 1) ^ 2 + t * F Y d + (ball 1 Y - 1) := by
  obtain ⟨h1, -, h3⟩ := explicit hd Y hY t
  refine ⟨h1, ?_⟩
  rw [ball_eq _ h1, ball_eq _ hY, h3, val, Hn]
  omega

theorem maximum {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) :
    IsGreatest {c | ∃ (t m : ℕ) (Y : Table m), n = t * d + m ∧ m < 100 * d ∧ Regular Y d ∧
      (∀ i, ¬ ∃ I J : Finset (Fin m), #I = d ∧ #J = d ∧ i ∈ I ∧ ∀ i' ∈ I, ∀ j ∈ J, Y i' j = true) ∧
      c = ball 1 (withBlocks d t Y)} (M n d) := by
  have hr := Nat.mod_lt n hd
  have hh : 1 ≤ n / d := (Nat.one_le_div_iff hd).mpr hn
  have e : n / d * d + n % d = n := by rw [mul_comm]; exact Nat.div_add_mod n d
  have key := search hd hr hh
  rw [e] at key
  rw [M_eq hd hn]
  constructor
  · obtain ⟨t, m, Y, h1, h2, h3, h4, h5⟩ := key.1
    refine ⟨t, m, Y, h1, h2, h3, fun i hi => h4 i ((BallsStab.full_iff hd h3 i).mpr hi), ?_⟩
    obtain ⟨g1, -, g3⟩ := explicit hd Y h3 t
    rw [ball_eq _ g1, g3, h5]
  · rintro c ⟨t, m, Y, h1, h2, h3, h4, rfl⟩
    obtain ⟨g1, -, g3⟩ := explicit hd Y h3 t
    rw [ball_eq _ g1, g3]
    exact Nat.add_le_add_left (key.2 ⟨t, m, Y, h1, h2, h3,
      fun i hi => h4 i ((BallsStab.full_iff hd h3 i).mp hi), rfl⟩) 1

theorem quadratic {d : ℕ} (hd : 0 < d) {r : ℕ} (hr : r < d) : ∃ (b c : ℝ) (h₀ : ℕ), ∀ h : ℕ,
    h₀ ≤ h → (M (h * d + r) d : ℝ) =
      (((2 * d).choose d : ℝ) - 1) ^ 2 / 2 * h ^ 2 + b * h + c := by
  obtain ⟨b, c, h₀, key⟩ := polynomial hd hr
  refine ⟨b, c + 1, max h₀ 1, fun h hh => ?_⟩
  have h1 : 1 ≤ h := (le_max_right _ _).trans hh
  rw [M_eq hd (by nlinarith)]
  push_cast
  rw [key h ((le_max_left _ _).trans hh), Hn_cast, BallsStab.H]
  ring

end BallsFin
