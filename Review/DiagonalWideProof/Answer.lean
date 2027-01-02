module

public import Review.DiagonalWideProof.Display

@[expose] public section

/-! # Display (chisq) in the paper's notation -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset Filter Topology
open FiniteMath.Verification.DiagonalIdentities
open scoped Classical

theorem card_bal (m : ℕ) : Fintype.card (Bal m) = m.choose (m / 2) := by
  have e : Fintype.card (Bal m) = #(powersetCard (m / 2) (univ : Finset (Fin m))) := by
    rw [Fintype.card_subtype]
    refine card_bij (fun x _ => univ.filter fun i => x i = true) (fun x hx => ?_) (fun x _ y _ h => ?_) fun s hs => ?_
    · rw [mem_powersetCard]; exact ⟨subset_univ _, (mem_filter.mp hx).2⟩
    · funext i; have := Finset.ext_iff.mp h i; simp at this
      cases h1 : x i <;> cases h2 : y i <;> simp_all
    · refine ⟨fun i => decide (i ∈ s), ?_, by ext i; simp⟩
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
      rw [filter_mem_eq_inter, univ_inter]; exact (mem_powersetCard.mp hs).2
  rw [e, card_powersetCard, card_univ, Fintype.card_fin]

def sgn (b : Bool) : ℝ := if b then 1 else -1

def normH {m n : ℕ} (H : Fin m → Fin n → Bool) : ℝ :=
  ∑ i, ∑ j with i < j, (1 / √n * ∑ l, (sgn (H i l) * sgn (H j l) + 1 / ((m : ℝ) - 1))) ^ 2

theorem normH_eq {m n : ℕ} (c : Fin n → Bal m) : normH (tb c) = normU c := by
  set f : Fin m → Fin m → ℝ := fun i j => (∑ l, Xe i j (c l)) ^ 2 with hf
  have s : ∀ i j, f i j = f j i := fun i j => by simp only [hf, Xe_comm i j]
  have z : ∀ i, f i i = 0 := fun i => by simp [hf, Xe]
  have e1 : ∀ i, ∑ j with i < j, (1 / √(n : ℝ) * ∑ l, (sgn (tb c i l) * sgn (tb c j l) + 1 / ((m : ℝ) - 1))) ^ 2 = ∑ j with i < j, f i j / n := by
    intro i
    refine sum_congr rfl fun j hj => ?_
    have hij := (mem_filter.mp hj).2.ne
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [hf, Xe, if_neg hij]
    rw [one_div, inv_mul_eq_div]; rfl
  have e2 : ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j with i < j, f i j := by
    have a : ∀ i j, f i j = (if i < j then f i j else 0) + if j < i then f j i else 0 := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h, if_neg h.not_gt, add_zero]
      · subst h; simp [z]
      · rw [if_neg h.not_gt, if_pos h, zero_add, s]
    calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) + if j < i then f j i else 0) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => a i j
      _ = ∑ i, ∑ j, (if i < j then f i j else 0) + ∑ i, ∑ j, (if j < i then f j i else 0) := by simp only [sum_add_distrib]
      _ = _ := by rw [sum_comm (f := fun i j => if j < i then f j i else 0), ← two_mul]; simp only [sum_filter]
  rw [normH, sum_congr rfl fun i _ => e1 i, normU]
  change _ = (∑ i, ∑ j, f i j) / (2 * n)
  rw [e2]; simp only [← sum_div]; rw [mul_div_mul_left _ _ two_ne_zero]

theorem identity' {m n d : ℕ} (hm : Even m) (h4 : 4 ≤ m) (hn : 1 ≤ n) (hd : 2 * d = n) (H : Fin m → Fin n → Bool)
    (hH : Regular d (m / 2) H) : 8 * (Y d H - Y₀ m n d) / (gam m * n) = normH H / gam m - m * (m - 3) / 2 := by
  have e : H = tb fun j => (⟨fun i => H i j, hH.2 j⟩ : Bal m) := rfl
  rw [e, normH_eq]; exact identity hm h4 hn hd _

theorem limit_law {m : ℕ} (hm : Even m) (h4 : 4 ≤ m) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hb : ∃ M, ∀ t, |ψ t| ≤ M) :
    Tendsto (fun k : ℕ => mean m (m.choose (m / 2) * k) (m.choose (m / 2) * k / 2) (m / 2) (fun _ => True)
      fun H => ψ (8 * (Y (m.choose (m / 2) * k / 2) H - Y₀ m (m.choose (m / 2) * k) (m.choose (m / 2) * k / 2)) /
        (gam m * ((m.choose (m / 2) * k : ℕ) : ℝ)))) atTop
      (𝓝 (chi (m * (m - 3) / 2) fun t => ψ (t - m * (m - 3) / 2))) := by
  obtain ⟨M, hM⟩ := hb
  have ne : Nonempty (Bal m) := Fintype.card_pos_iff.mp (by rw [card_bal]; exact Nat.choose_pos (Nat.div_le_self _ _))
  have ev : 2 ∣ m.choose (m / 2) := by
    obtain ⟨q, rfl⟩ := hm
    rw [show (q + q) / 2 = q by omega, ← two_mul]
    exact Nat.two_dvd_centralBinom_of_one_le (by omega)
  rw [← tendsto_add_atTop_iff_nat 1]
  have gen : ∀ N : ℕ, N = Fintype.card (Bal m) → Tendsto (fun k : ℕ => mean m (N * (k + 1)) (N * (k + 1) / 2) (m / 2) (fun _ => True)
      fun H => ψ (8 * (Y (N * (k + 1) / 2) H - Y₀ m (N * (k + 1)) (N * (k + 1) / 2)) / (gam m * ((N * (k + 1) : ℕ) : ℝ)))) atTop
      (𝓝 (chi (m * (m - 3) / 2) fun t => ψ (t - m * (m - 3) / 2))) := by
    rintro _ rfl
    exact display hm h4 (fun k => Fintype.card (Bal m) * (k + 1) / 2) (fun k => Nat.mul_div_cancel' (by rw [card_bal]; exact ev.mul_right _)) hψ hM
  exact gen _ (card_bal m).symm

end DiagonalWide
