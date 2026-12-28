module

public import Review.SymmBiasProof.Stay
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Lemma E on finite indices -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Module Matrix
open scoped Classical

variable {κ K : Type} [Fintype κ] [Field K]

def prob {n : ℕ} (w : Fin n → Fin n → κ → ℝ) (S : (Fin n → Fin n → κ) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter S, ∏ i, ∏ j, w i j (ω i j)

def atom (w : κ → ℝ) (v : κ → K) (z : K) : ℝ := ∑ x ∈ univ.filter fun x => v x = z, w x

def symmetric {n : ℕ} (val : Fin n → Fin n → κ → K) (ω : Fin n → Fin n → κ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i ≤ j then val i j (ω i j) else val j i (ω j i)

def extend {m a : ℕ} (M : Matrix (Fin m) (Fin m) K) (val : Fin (m+a) → Fin (m+a) → κ → K)
    (ω : Fin (m+a) → Fin (m+a) → κ) : Matrix (Fin (m+a)) (Fin (m+a)) K :=
  Matrix.of fun i j => if h : (i:ℕ) < m ∧ (j:ℕ) < m then M ⟨i, h.1⟩ ⟨j, h.2⟩
    else symmetric val ω i j

def bits (n : ℕ) (p : ℝ) : Fin n → Fin n → Bool → ℝ := fun _ _ b => if b then p else 1 - p

def hollow {n : ℕ} (ω : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i < j ∧ ω i j = true) ∨ (j < i ∧ ω j i = true) then 1 else 0

/-- Extension of a table by a constant. -/
def ext {α : Type} {n : ℕ} (z : α) (f : Fin n → Fin n → α) (i j : ℕ) : α :=
  if h : i < n ∧ j < n then f ⟨i, h.1⟩ ⟨j, h.2⟩ else z

theorem ext_fin {α : Type} {n : ℕ} (z : α) (f : Fin n → Fin n → α) (i j : Fin n) :
    ext z f i j = f i j := by simp [ext]

theorem ext_lt {α : Type} {n : ℕ} (z : α) (f : Fin n → Fin n → α) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ext z f i j = f ⟨i, hi⟩ ⟨j, hj⟩ := by simp [ext, hi, hj]

theorem prob_eq {n : ℕ} (w : Fin n → Fin n → κ → ℝ) (S : (Fin n → Fin n → κ) → Prop) :
    prob w S = ex (ext (fun _ => 0) w) n fun ω => ind (S ω) := by
  unfold prob ex
  simp only [ext_fin, ind, mul_ite, mul_one, mul_zero]
  rw [sum_filter]

theorem atom_eq (w : κ → ℝ) (v : κ → K) (z : K) : atom w v z = ∑ x, w x * ind (v x = z) := by
  unfold atom ind
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_filter]

theorem available_rank (m a d : ℕ) (M : Matrix (Fin m) (Fin m) K) (hM : ∀ i j, M i j = M j i)
    (hd : M.rank + d = m) (ha : a ≤ d) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1)
    (w : Fin (m+a) → Fin (m+a) → κ → ℝ) (h0 : ∀ i j x, 0 ≤ w i j x)
    (h1 : ∀ i j, ∑ x, w i j x = 1) (val : Fin (m+a) → Fin (m+a) → κ → K)
    (hq : ∀ i j : Fin (m+a), i < j → m ≤ (j:ℕ) → ∀ z, atom (w i j) (val i j) z ≤ q) :
    ∏ j ∈ range a, (1 - q^(d-j)) ≤
      prob w fun ω => (extend M val ω).rank = M.rank + 2*a := by
  let v : ℕ → ℕ → κ → K := fun i j => if h : i < m ∧ j < m then fun _ => M ⟨i, h.1⟩ ⟨j, h.2⟩
    else ext (fun _ => 0) val i j
  have g := grow (val := v) (w := ext (fun _ => 0) w) m M.rank d hd q0 q1.le a ha
    (fun i j hi hj x => by rw [ext_lt _ _ hi hj]; exact h0 _ _ _)
    (fun i j hi hj => by rw [ext_lt _ _ hi hj]; exact h1 _ _)
    (fun i j hij hj hj' z => by
      have := hq ⟨i, hij.trans hj'⟩ ⟨j, hj'⟩ hij hj z
      rw [atom_eq] at this
      have e : v i j = val ⟨i, hij.trans hj'⟩ ⟨j, hj'⟩ := by
        simp only [v]; rw [dif_neg (by omega), ext_lt _ _ (hij.trans hj') hj']
      rw [e, ext_lt _ _ (hij.trans hj') hj']; exact this)
    (fun ω => by
      congr 1; ext i j
      simp only [mat, of_apply, v]
      by_cases hij : i ≤ j
      · rw [ite_eq_left hij, dif_pos ⟨i.2, j.2⟩]
      · rw [ite_eq_right hij, dif_pos ⟨j.2, i.2⟩]; exact hM _ _)
  refine g.trans (le_of_eq ?_)
  rw [prob_eq]
  congr 1; funext ω; congr 3
  ext i j
  simp only [mat, extend, symmetric, of_apply, v]
  by_cases h : (i:ℕ) < m ∧ (j:ℕ) < m
  · rw [dif_pos h, dif_pos h, dif_pos h.symm]
    split
    · rfl
    · exact (hM _ _).symm
  · rw [dif_neg h, dif_neg h, dif_neg fun h' => h h'.symm, ext_fin, ext_fin]

theorem exists_small {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : ∃ D : ℕ, q^D ≤ 1/6 := by
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/6) q1
  exact ⟨D, hD.le⟩

theorem det_of_nul {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (h : nul A ≤ 0) : A.det ≠ 0 := by
  have := rank_add_nul A
  exact isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det A).1 (isUnit_iff_rank.2 (by omega)))

theorem free_nonsingular (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (κ K : Type) [Fintype κ] [Field K] (n : ℕ) (w : Fin n → Fin n → κ → ℝ)
      (_ : ∀ i j x, 0 ≤ w i j x) (_ : ∀ i j, ∑ x, w i j x = 1) (val : Fin n → Fin n → κ → K)
      (_ : ∀ i j, i ≤ j → ∀ z, atom (w i j) (val i j) z ≤ q),
      c ≤ prob w fun ω => (symmetric val ω).det ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_small q0 q1
  have p0 : 0 < 1-q := by linarith
  refine ⟨(1-q)^(2*(D+3)+1) / 2, by positivity, fun κ K _ _ n w h0 h1 val hq => ?_⟩
  have h0' : ∀ i j, i < n → j < n → ∀ x, 0 ≤ ext (fun _ => 0) w i j x :=
    fun i j hi hj x => by rw [ext_lt _ _ hi hj]; exact h0 _ _ _
  have h1' : ∀ i j, i < n → j < n → ∑ x, ext (fun _ => 0) w i j x = 1 :=
    fun i j hi hj => by rw [ext_lt _ _ hi hj]; exact h1 _ _
  have ha : ∀ i j, i ≤ j → j < n → ∀ z, ∑ x, ext (fun _ => 0) w i j x *
      ind (ext (fun _ => (0:K)) val i j x = z) ≤ q := by
    intro i j hij hj z
    rw [ext_lt _ _ (hij.trans_lt hj) hj, ext_lt _ _ (hij.trans_lt hj) hj, ← atom_eq]
    exact hq _ _ hij z
  have hc : ∀ j, j < n → Col (ext (fun _ => 0) w) (ext (fun _ => (0:K)) val) q j := fun j hj =>
    ⟨fun i hi => h0' i j (by omega) hj, fun i hi => h1' i j (by omega) hj, fun i hi => ha i j hi.le hj⟩
  have g := nonsingular (val := ext (fun _ => (0:K)) val) q0 q1 hD 0 n (Nat.zero_le _) h0' h1' hc
    (fun l _ hl ω hu => stay_free q0 q1 (hc l hl) (ha l l le_rfl hl) hu) (by
      have : (fun ω : Fin 0 → Fin 0 → κ => ind (nul (mat (ext (fun _ => (0:K)) val) 0 ω) ≤ 0)) =
          fun _ => 1 := funext fun ω => ind_true (by simp [nul])
      rw [this, ex_const fun i j hi hj => by omega]; linarith)
  refine g.trans ?_
  rw [prob_eq]
  refine ex_nonneg_mono h0' fun ω => ind_mono fun h => ?_
  have e : symmetric val ω = mat (ext (fun _ => (0:K)) val) n ω := by
    ext i j; simp only [symmetric, mat, of_apply, ext_fin]
  rw [e]; exact det_of_nul h

theorem hollow_nonsingular (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 2 ≤ n → 0 ≤ p → p ≤ 1 → max p (1-p) ≤ q →
      c ≤ prob (bits n p) (fun ω => (hollow ω).det ≠ 0) ∧
      ∀ l : ℝ, 1 < l → c ≤ prob (bits n p) fun ω => (hollow ω - Matrix.of fun _ _ => l).det ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_small q0 q1
  have p0 : 0 < 1-q := by linarith
  refine ⟨(1-q)^(2*(D+3)+1) / 2, by positivity, fun n p hn hp hp1 hpq => ?_⟩
  have a1 := (le_max_left _ _).trans hpq
  have a2 := (le_max_right _ _).trans hpq
  have both : ∀ l : ℝ, (l = 0 ∨ 1 < l) → (1-q)^(2*(D+3)+1) / 2 ≤
      prob (bits n p) fun ω => (hollow ω - Matrix.of fun _ _ => l).det ≠ 0 := by
    intro l hl
    let b : ℕ → ℕ → Bool → ℝ := fun _ _ b => if b then p else 1 - p
    have b0 : ∀ i j x, 0 ≤ b i j x := fun i j x => by cases x <;> simp [b] <;> linarith
    have b1 : ∀ i j, ∑ x, b i j x = 1 := fun i j => by simp [b]
    have bq : ∀ i j x, 1-q ≤ b i j x := fun i j x => by cases x <;> simp [b] <;> linarith
    have hc : ∀ j, Col b (shiftVal l) q j := fun j =>
      ⟨fun i _ => b0 i j, fun i _ => b1 i j, fun i hi z => by
        have hij : i ≠ j := hi.ne
        rw [Fintype.sum_bool]
        simp only [b, shiftVal, hij, ne_eq, not_false_eq_true, true_and, if_true, Bool.false_eq_true,
          if_false]
        by_cases z1 : 1 - l = z
        · rw [ind_true z1, ind_false (by intro h; linarith)]; linarith
        · rw [ind_false z1]
          have := mul_le_of_le_one_right (by linarith : 0 ≤ 1-p) (ind_le_one (0 - l = z))
          linarith⟩
    have g := nonsingular (w := b) (val := shiftVal l) q0 q1 hD 2 n hn (fun i j _ _ => b0 i j)
      (fun i j _ _ => b1 i j) (fun j _ => hc j)
      (fun k hk _ ω hu => stay_shift q0 q1 hl (hc k) hk (fun i _ => bq i k) ω hu)
      (start_shift q0 q1 hl (fun i j _ _ => b0 i j) (fun i j _ _ => b1 i j) (bq 0 1))
    have e : prob (bits n p) (fun ω => (hollow ω - Matrix.of fun _ _ => l).det ≠ 0) =
        ex b n fun ω => ind ((mat (shiftVal l) n ω).det ≠ 0) := by
      unfold prob ex
      rw [sum_filter]
      refine sum_congr rfl fun ω _ => ?_
      have e : hollow ω - (Matrix.of fun _ _ => l) = mat (shiftVal l) n ω := by
        ext i j
        rw [Matrix.sub_apply]
        simp only [hollow, mat, shiftVal, of_apply]
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.le, h.not_gt, Fin.val_ne_of_ne h.ne]
        · subst h; simp
        · simp [h, h.not_ge, h.not_gt, Fin.val_ne_of_ne h.ne]
      have e' : (hollow ω - (Matrix.of fun _ _ => l)).det ≠ 0 ↔ (mat (shiftVal l) n ω).det ≠ 0 := by
        rw [e]
      change _ = _ * ind ((mat (shiftVal l) n ω).det ≠ 0)
      by_cases h : (hollow ω - (Matrix.of fun _ _ => l)).det ≠ 0
      · rw [ind_true (e'.1 h), mul_one]; exact ite_eq_left h
      · rw [ind_false (fun h' => h (e'.2 h')), mul_zero]; exact ite_eq_right h
    rw [e]
    exact g.trans (ex_nonneg_mono (fun i j _ _ => b0 i j) fun ω => ind_mono det_of_nul)
  refine ⟨?_, fun l hl => both l (Or.inr hl)⟩
  have h := both 0 (Or.inl rfl)
  have e : ∀ ω : Fin n → Fin n → Bool, hollow ω - (Matrix.of fun _ _ => (0:ℝ)) = hollow ω := by
    intro ω; ext i j; simp
  simpa only [e] using h

end FiniteMath.SymmBias
