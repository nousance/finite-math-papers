module

public import Review.BallsMoveProof.Move
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Zeros in the outer corner and the entropy of a list -/

noncomputable section
namespace BallsCor
open Finset BallsMove Real
open scoped Classical

def F (u v : ℝ) : ℝ := (u + v) * log (u + v) - u * log u - v * log v

lemma part {u s p : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hp : 0 < p) (h : 0 < u → 0 < s) :
    u * log p + u * log s - u * log u ≤ p * s - u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp; positivity
  · have hs := h hu
    have := log_le_sub_one_of_pos (show 0 < p * s / u by positivity)
    rw [log_div (by positivity) hu.ne', log_mul hp.ne' hs.ne'] at this
    have := mul_le_mul_of_nonneg_left this hu.le
    have e : u * (p * s / u - 1) = p * s - u := by field_simp
    linarith

lemma gibbs {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < p) (hp1 : p < 1) :
    F u v ≤ -(u * log p) - v * log (1 - p) := by
  have h1 := part hu (add_nonneg hu hv) hp (fun h => by linarith)
  have h2 := part hv (add_nonneg hu hv) (sub_pos.mpr hp1) (fun h => by linarith)
  unfold F
  linarith

lemma F_zero (u : ℝ) : F u 0 = 0 ∧ F 0 u = 0 := by unfold F; simp

lemma F_self {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    F u v = -(u * log (u / (u + v))) - v * log (1 - u / (u + v)) := by
  have : 1 - u / (u + v) = v / (u + v) := by field_simp; ring
  rw [this, log_div hu.ne' (by linarith), log_div hv.ne' (by linarith)]
  unfold F; ring

lemma F_double (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : F u v = 2 * F (u / 2) (v / 2) := by
  have e (x : ℝ) (hx : 0 ≤ x) : x / 2 * log (x / 2) = x / 2 * log x - x / 2 * log 2 := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · rw [log_div hx.ne' two_ne_zero]; ring
  unfold F
  rw [show u / 2 + v / 2 = (u + v) / 2 by ring, e _ (add_nonneg hu hv), e _ hu, e _ hv]; ring

/-- F is superadditive. -/
lemma F_add {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u') (hv' : 0 ≤ v') :
    F u v + F u' v' ≤ F (u + u') (v + v') := by
  rcases (add_nonneg hu hu').eq_or_lt with h | h
  · obtain rfl : u = 0 := by linarith
    obtain rfl : u' = 0 := by linarith
    simp [F_zero]
  rcases (add_nonneg hv hv').eq_or_lt with h' | h'
  · obtain rfl : v = 0 := by linarith
    obtain rfl : v' = 0 := by linarith
    simp [F_zero]
  have p0 : 0 < (u + u') / (u + u' + (v + v')) := by positivity
  have p1 : (u + u') / (u + u' + (v + v')) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have g := gibbs hu hv p0 p1
  have g' := gibbs hu' hv' p0 p1
  rw [F_self h h']
  linarith

lemma F_mid {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u') (hv' : 0 ≤ v') :
    F u v + F u' v' ≤ 2 * F ((u + u') / 2) ((v + v') / 2) :=
  (F_add hu hv hu' hv').trans_eq (F_double _ _ (by linarith) (by linarith))

lemma choose_le (a b : ℕ) : log ((a + b).choose a) ≤ F a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [F_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [F_zero]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set p : ℝ := a / (a + b) with hp
  have p0 : 0 < p := by positivity
  have p1 : 0 < 1 - p := by rw [sub_pos, hp, div_lt_one (by positivity)]; linarith
  have hc : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h : p ^ a * (1 - p) ^ b * (a + b).choose a ≤ 1 := by
    have h1 := add_pow p (1 - p) (a + b)
    rw [add_sub_cancel, one_pow] at h1
    refine le_trans ?_ h1.symm.le
    have := single_le_sum (f := fun m => p ^ m * (1 - p) ^ (a + b - m) * ((a + b).choose m : ℝ))
      (s := range (a + b + 1)) (fun m _ => by positivity) (mem_range.mpr (by omega : a < a + b + 1))
    simpa using this
  have h2 := log_le_log (by positivity) h
  rw [log_one, log_mul (by positivity) hc.ne', log_mul (by positivity) (by positivity), log_pow,
    log_pow] at h2
  rw [F_self ha' hb']
  linarith

variable {n : ℕ}

/-- Conflicts: a one at equal signs or a zero at opposite signs. -/
def conflicts (X : Board (Fin n)) (Ap Am Bp Bm : Finset (Fin n)) : ℕ :=
  #{c ∈ Ap ×ˢ Bp ∪ Am ×ˢ Bm | X c.1 c.2 = true} + #{c ∈ Ap ×ˢ Bm ∪ Am ×ˢ Bp | X c.1 c.2 = false}

/-- Zeros outside all listed lines. -/
def outside (X : Board (Fin n)) (Ap Am Bp Bm : Finset (Fin n)) : ℕ :=
  #{c : Fin n × Fin n | c.1 ∉ Ap ∪ Am ∧ c.2 ∉ Bp ∪ Bm ∧ X c.1 c.2 = false}

lemma row_zeros {X : Board (Fin n)} {d : ℕ} (hX : Regular X d) (hd : d ≤ n) (S : Finset (Fin n)) :
    #{c ∈ S ×ˢ univ | X c.1 c.2 = false} = #S * (n - d) := by
  rw [card_filter, sum_product, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => X i j = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at this
  have h := hX.1 i; unfold row at h
  simp only; omega

lemma col_zeros {X : Board (Fin n)} {d : ℕ} (hX : Regular X d) (hd : d ≤ n) (S : Finset (Fin n)) :
    #{c ∈ univ ×ˢ S | X c.1 c.2 = false} = #S * (n - d) := by
  rw [card_filter, sum_product_right, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => X i j = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at this
  have h := hX.2 j; unfold col at h
  simp only; omega

/-- The first display: count all zeros. -/
theorem corner {X : Board (Fin n)} {d : ℕ} (hX : Regular X d) (hd : d ≤ n)
    {Ap Am Bp Bm : Finset (Fin n)} (hA : Disjoint Ap Am) (hB : Disjoint Bp Bm) :
    (outside X Ap Am Bp Bm : ℝ) - conflicts X Ap Am Bp Bm ≤
      ((n - d : ℝ) - #Ap) * ((n - d : ℝ) - #Bp) + ((n - d : ℝ) - #Am) * ((n - d : ℝ) - #Bm) -
        (n - d) * (n - 2 * d) := by
  have all := row_zeros hX hd univ
  have ra := row_zeros hX hd (Ap ∪ Am)
  have cb := col_zeros hX hd (Bp ∪ Bm)
  rw [card_univ, Fintype.card_fin] at all
  rw [card_union_of_disjoint hA] at ra
  rw [card_union_of_disjoint hB] at cb
  -- inclusion and exclusion
  have ie : #{c ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) | X c.1 c.2 = false} +
      #{c ∈ (Ap ∪ Am) ×ˢ (Bp ∪ Bm) | X c.1 c.2 = false} =
      #{c ∈ (Ap ∪ Am) ×ˢ (univ : Finset (Fin n)) | X c.1 c.2 = false} +
      #{c ∈ (univ : Finset (Fin n)) ×ˢ (Bp ∪ Bm) | X c.1 c.2 = false} + outside X Ap Am Bp Bm := by
    unfold outside
    set R' := {c ∈ (Ap ∪ Am) ×ˢ (univ : Finset (Fin n)) | X c.1 c.2 = false} with hR
    set C' := {c ∈ (univ : Finset (Fin n)) ×ˢ (Bp ∪ Bm) | X c.1 c.2 = false} with hC
    set O := ({c : Fin n × Fin n | c.1 ∉ Ap ∪ Am ∧ c.2 ∉ Bp ∪ Bm ∧ X c.1 c.2 = false} : Finset _)
      with hO
    have i1 : {c ∈ (Ap ∪ Am) ×ˢ (Bp ∪ Bm) | X c.1 c.2 = false} = R' ∩ C' := by
      ext c; simp only [hR, hC, mem_filter, mem_product, mem_inter, mem_univ, true_and, and_true]
      tauto
    have i2 : {c ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) | X c.1 c.2 = false} =
        (R' ∪ C') ∪ O := by
      ext c
      simp only [hR, hC, hO, mem_filter, mem_product, mem_union, mem_univ, true_and, and_true]
      tauto
    have dj : Disjoint (R' ∪ C') O := by
      rw [disjoint_left]; intro c
      simp only [hR, hC, hO, mem_filter, mem_product, mem_union, mem_univ, true_and, and_true]
      tauto
    have u := card_union_add_card_inter R' C'
    rw [i1, i2, card_union_of_disjoint dj]
    omega
  have inn : #{c ∈ (Ap ∪ Am) ×ˢ (Bp ∪ Bm) | X c.1 c.2 = false} ≤
      #Ap * #Bp + #Am * #Bm + conflicts X Ap Am Bp Bm := by
    have sub : {c ∈ (Ap ∪ Am) ×ˢ (Bp ∪ Bm) | X c.1 c.2 = false} ⊆
        (Ap ×ˢ Bp ∪ Am ×ˢ Bm) ∪ {c ∈ Ap ×ˢ Bm ∪ Am ×ˢ Bp | X c.1 c.2 = false} := by
      intro c; simp; tauto
    have h1 := (card_le_card sub).trans (card_union_le _ _)
    have h2 := card_union_le (Ap ×ˢ Bp) (Am ×ˢ Bm)
    rw [card_product, card_product] at h2
    unfold conflicts; omega
  rw [all, ra, cb] at ie
  have ie' := congrArg (Nat.cast (R := ℝ)) ie
  have inn' := (Nat.cast_le (α := ℝ)).mpr inn
  push_cast [Nat.cast_sub hd] at ie' inn'
  linarith

theorem square_bound (q a b a' b' z : ℝ) :
    (q - a) * (q - b) + (q - a') * (q - b') - q * z ≤
      (q - (a + b) / 2) ^ 2 + (q - (a' + b') / 2) ^ 2 - q * z := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a' - b')]

theorem entropy (ap am bp bm : ℕ) :
    log ((ap + am).choose ap * (bp + bm).choose bm : ℕ) ≤ F ap am + F bp bm ∧
      F ap am + F bp bm ≤ 2 * F ((ap + bp) / 2) ((am + bm) / 2) := by
  refine ⟨?_, F_mid (by positivity) (by positivity) (by positivity) (by positivity)⟩
  have h1 : ((ap + am).choose ap : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : ap ≤ ap + am)).ne'
  have h2 : ((bp + bm).choose bm : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : bm ≤ bp + bm)).ne'
  rw [Nat.cast_mul, log_mul h1 h2]
  have := choose_le bp bm
  rw [Nat.choose_symm_add] at this
  exact add_le_add (choose_le ap am) this

end BallsCor
