module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Fillings of the columns of a strip with prescribed weights, counted by their row sums. -/

noncomputable section
namespace BallsFill
open Finset
open scoped Classical

variable {H : Type} [Fintype H]

/-- The words of weight `t`. -/
def words (H : Type) [Fintype H] (t : ℕ) : Finset (H → Bool) :=
  univ.filter fun x => #{i | x i = true} = t

def val (b : Bool) : ℤ := if b then 1 else 0

lemma mem_words {t : ℕ} {x : H → Bool} : x ∈ words H t ↔ #{i | x i = true} = t := by
  simp [words]

lemma card_words (t : ℕ) : #(words H t) = (Fintype.card H).choose t := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun x => univ.filter fun i => x i = true) (fun A i => decide (i ∈ A)) ?_ ?_ ?_ ?_
  · intro x hx; simpa [words, mem_powersetCard] using hx
  · intro A hA; have h := (mem_powersetCard.1 (mem_coe.1 hA)).2; simp [words, h]
  · intro x _; funext i; simp
  · intro A _; ext i; simp

lemma sum_val (x : H → Bool) : ∑ i, val (x i) = #{i | x i = true} := by
  simp [val]

/-- Split off the first column. -/
lemma sum_cons {α M : Type} [AddCommMonoid M] {n : ℕ} (W : Fin (n + 1) → Finset α)
    (F : (Fin (n + 1) → α) → M) :
    ∑ y ∈ Fintype.piFinset W, F y =
      ∑ x ∈ W 0, ∑ z ∈ Fintype.piFinset (fun j : Fin n => W j.succ), F (Fin.cons x z) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun y => (y 0, Fin.tail y)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨hy 0, fun j => hy j.succ⟩
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hp.1
    · simpa using hp.2 j
  · intro y _; simp
  · intro p _; simp
  · intro y _; simp

/-- Number of fillings with column weights `t` and row sums `s`. -/
def cnt {n : ℕ} (t : Fin n → ℕ) (s : H → ℤ) : ℕ :=
  #{y ∈ Fintype.piFinset (fun j => words H (t j)) | ∀ i, ∑ j, val (y j i) = s i}

lemma cnt_succ {n : ℕ} (t : Fin (n + 1) → ℕ) (s : H → ℤ) :
    cnt t s = ∑ x ∈ words H (t 0), cnt (fun j => t j.succ) (fun i => s i - val (x i)) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [sum_cons]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  congr 1
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, eq_iff_iff]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> linarith

/-- Exchange the two places `i`, `k` of a word. -/
lemma words_swap {M : Type} [AddCommMonoid M] (i k : H) (t : ℕ) (F : (H → Bool) → M) :
    ∑ x ∈ words H t, F x = ∑ x ∈ words H t, F (x ∘ Equiv.swap i k) := by
  have key : ∀ x ∈ words H t, x ∘ Equiv.swap i k ∈ words H t := by
    intro x hx
    rw [mem_words] at hx ⊢
    rw [← hx]
    refine Finset.card_bij' (fun a _ => Equiv.swap i k a) (fun a _ => Equiv.swap i k a) ?_ ?_ ?_ ?_ <;> simp
  symm
  refine Finset.sum_nbij' (fun x => x ∘ Equiv.swap i k) (fun x => x ∘ Equiv.swap i k) key key ?_ ?_ ?_
  · intro x _; funext a; simp
  · intro x _; funext a; simp
  · intro x _; rfl

/-- Making two row sums more equal does not decrease the count. -/
lemma cnt_mono (i k : H) (hik : i ≠ k) : ∀ {n : ℕ} (t : Fin n → ℕ) (s s' : H → ℤ),
    (∀ a, a ≠ i → a ≠ k → s a = s' a) → s i + s k = s' i + s' k →
    |s i - s k| ≤ |s' i - s' k| → cnt t s' ≤ cnt t s := by
  intro n
  induction n with
  | zero =>
    intro t s s' h0 h1 h2
    unfold cnt
    refine Finset.card_le_card fun y hy => ?_
    simp only [mem_filter, univ_eq_empty, sum_empty] at hy ⊢
    refine ⟨hy.1, fun a => ?_⟩
    have hi := hy.2 i
    have hk := hy.2 k
    rw [← hi, ← hk] at h2
    have h3 : s i - s k = 0 := by simpa using h2
    rw [← hi, ← hk] at h1
    by_cases ha : a = i
    · subst ha; omega
    by_cases hb : a = k
    · subst hb; omega
    rw [h0 a ha hb]; exact hy.2 a
  | succ n ih =>
    intro t s s' h0 h1 h2
    rw [cnt_succ, cnt_succ]
    -- reduce to ordered differences
    have flip : ∀ (u : H → ℤ), (∑ x ∈ words H (t 0), cnt (fun j => t j.succ) (fun a => u a - val (x a))) * 2
        = ∑ x ∈ words H (t 0), (cnt (fun j => t j.succ) (fun a => u a - val (x a)) +
          cnt (fun j => t j.succ) (fun a => u a - val (x (Equiv.swap i k a)))) := by
      intro u
      rw [Finset.sum_add_distrib, mul_two]
      congr 1
      exact words_swap i k (t 0) _
    refine Nat.le_of_mul_le_mul_right (c := 2) ?_ (by norm_num)
    rw [flip, flip]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsi : Equiv.swap i k i = k := Equiv.swap_apply_left i k
    have hsk : Equiv.swap i k k = i := Equiv.swap_apply_right i k
    have hso : ∀ a, a ≠ i → a ≠ k → Equiv.swap i k a = a := fun a => Equiv.swap_apply_of_ne_of_ne
    have par : ∃ q : ℤ, (s i - s k) - (s' i - s' k) = 2 * q := ⟨s i - s' i, by linarith⟩
    obtain ⟨q, hq⟩ := par
    have two : ∀ (x x' : H → Bool), (∀ a, a ≠ i → a ≠ k → x a = x' a) → x i = x' i → x k = x' k →
        |s i - val (x i) - (s k - val (x k))| ≤ |s' i - val (x' i) - (s' k - val (x' k))| →
        cnt (fun j => t j.succ) (fun a => s' a - val (x' a)) ≤ cnt (fun j => t j.succ) (fun a => s a - val (x a)) := by
      intro x x' h3 h4 h5 h6
      refine ih _ _ _ ?_ ?_ h6
      · intro a ha hb; show _ - _ = _ - _; rw [h0 a ha hb, h3 a ha hb]
      · show _ - _ + (_ - _) = _ - _ + (_ - _); rw [h4, h5]; linarith
    have cross : ∀ (x x' : H → Bool), (∀ a, a ≠ i → a ≠ k → x a = x' a) → x i = x' k → x k = x' i →
        |s i - val (x i) - (s k - val (x k))| ≤ |s' i - val (x' i) - (s' k - val (x' k))| →
        cnt (fun j => t j.succ) (fun a => s' a - val (x' a)) ≤ cnt (fun j => t j.succ) (fun a => s a - val (x a)) := by
      intro x x' h3 h4 h5 h6
      refine ih _ _ _ ?_ ?_ h6
      · intro a ha hb; show _ - _ = _ - _; rw [h0 a ha hb, h3 a ha hb]
      · show _ - _ + (_ - _) = _ - _ + (_ - _); rw [h4, h5]; linarith
    have hy0 : ∀ a, a ≠ i → a ≠ k → x (Equiv.swap i k a) = x a := fun a ha hb => by rw [hso a ha hb]
    by_cases hc : (0 ≤ s i - s k ↔ 0 ≤ s' i - s' k)
    · refine Nat.add_le_add (two x x (fun _ _ _ => rfl) rfl rfl ?_)
        (two (fun a => x (Equiv.swap i k a)) (fun a => x (Equiv.swap i k a)) (fun _ _ _ => rfl) rfl rfl ?_)
      all_goals
        try simp only [hsi, hsk]
        cases x i <;> cases x k <;> simp only [val] <;> grind
    · rw [add_comm]
      refine Nat.add_le_add (cross x (fun a => x (Equiv.swap i k a)) (fun a ha hb => (hy0 a ha hb).symm) ?_ ?_ ?_)
        (cross (fun a => x (Equiv.swap i k a)) x hy0 ?_ ?_ ?_)
      all_goals
        simp only [hsi, hsk]
      all_goals
        cases x i <;> cases x k <;> simp only [val] <;> grind

/-- Equal row sums maximize the count. -/
lemma cnt_le_const {n : ℕ} (t : Fin n → ℕ) (d : ℤ) : ∀ (N : ℕ) (s : H → ℤ),
    ∑ i, |s i - d| ≤ N → ∑ i, s i = Fintype.card H * d → cnt t s ≤ cnt t (fun _ : H => d) := by
  intro N
  induction N with
  | zero =>
    intro s h1 _
    have : ∀ i, s i = d := by
      intro i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (s i - d))).1
        (le_antisymm (by simpa using h1) (Finset.sum_nonneg fun i _ => abs_nonneg _)) i (mem_univ i)
      have := abs_eq_zero.1 h2; linarith
    rw [show s = fun _ => d from funext this]
  | succ N ih =>
    intro s h1 h2
    by_cases hall : ∀ i, s i = d
    · rw [show s = fun _ => d from funext hall]
    have hz : ∑ i, (s i - d) = 0 := by rw [Finset.sum_sub_distrib, h2]; simp
    obtain ⟨i, hi⟩ : ∃ i, d < s i := by
      by_contra hcon
      push Not at hcon
      have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => sub_nonpos.2 (hcon i))).1 hz
      exact hall fun i => by have := this i (mem_univ i); linarith
    obtain ⟨k, hk⟩ : ∃ k, s k < d := by
      by_contra hcon
      push Not at hcon
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hcon i))).1 hz
      exact hall fun i => by have := this i (mem_univ i); linarith
    have hik : i ≠ k := by rintro rfl; omega
    set s1 : H → ℤ := Function.update (Function.update s i (s i - 1)) k (s k + 1) with hs1
    have e1 : s1 i = s i - 1 := by simp [hs1, hik]
    have e2 : s1 k = s k + 1 := by simp [hs1]
    have e3 : ∀ a, a ≠ i → a ≠ k → s1 a = s a := fun a ha hb => by simp [hs1, ha, hb]
    have split : ∀ F : H → ℤ, ∑ a, F a = F i + F k + ∑ a ∈ (univ.erase i).erase k, F a := by
      intro F
      rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hik.symm, mem_univ k⟩)]
      ring
    have rest : ∀ F G : H → ℤ, (∀ a, a ≠ i → a ≠ k → F a = G a) →
        ∑ a ∈ (univ.erase i).erase k, F a = ∑ a ∈ (univ.erase i).erase k, G a := by
      intro F G h
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [mem_erase, mem_univ, and_true] at ha
      exact h a ha.2 ha.1
    refine (cnt_mono i k hik t s1 s e3 (by rw [e1, e2]; ring) ?_).trans (ih s1 ?_ ?_)
    · rw [e1, e2, abs_of_nonneg (by omega : (0:ℤ) ≤ s i - 1 - (s k + 1)), abs_of_nonneg (by omega)]; omega
    · rw [split] at h1 ⊢
      rw [rest (fun a => |s1 a - d|) (fun a => |s a - d|) (fun a ha hb => by simp only [e3 a ha hb]), e1, e2]
      rw [abs_of_nonneg (by omega : (0:ℤ) ≤ s i - d), abs_of_nonpos (by omega : s k - d ≤ 0)] at h1
      rw [abs_of_nonneg (by omega : (0:ℤ) ≤ s i - 1 - d), abs_of_nonpos (by omega : s k + 1 - d ≤ 0)]
      push_cast at h1
      omega
    · rw [← h2, split, split s, rest s1 s e3, e1, e2]; ring

end BallsFill
