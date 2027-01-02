module

public import Review.SquaresMainProof.Final
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # Moving the degree by one -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain MarginMatch Filter
open scoped Classical Topology

/-- The probability of singularity. -/
def sing (n d : ℕ) : ℝ := prob n d fun X => 1 ≤ defi X

lemma sing_lead (cgm : MarginPairs.DenseEnumeration) (d : ℕ → ℕ) (hd : ∀ m : ℕ, 2 ≤ m → (2 * m : ℝ) ≤ 6 * d m ∧ (6 * d m : ℝ) ≤ 5 * (2 * m)) :
    Tendsto (fun m : ℕ => sing (2 * m) (d m) / lead (2 * m) (d m)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ν, hν, h⟩ := surplus
  obtain ⟨n₀, H⟩ := main_answer cgm hν (show 0 < δ / 2 by positivity)
  refine ⟨max n₀ 2, fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hd m (by omega)
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have p1 : 1 / 6 ≤ (d m : ℝ) / (2 * m) := by rw [le_div_iff₀ (by positivity)]; linarith
  have p2 : (d m : ℝ) / (2 * m) ≤ 5 / 6 := by rw [div_le_iff₀ (by positivity)]; linarith
  have := (H (2 * m) (by omega) _ (by linarith) (by linarith) (h _ p1 p2) (d m) (by push_cast; field_simp)).1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt this (by linarith)

lemma lead_pos {n a : ℕ} (hn : 2 ≤ n) (ha : a ≤ n) : 0 < lead n a := by
  unfold lead
  have c : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos ha
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (0 : ℝ) < n - 1 := by linarith
  have : (0 : ℝ) ≤ if 2 * a = n then Real.exp 1 else 0 := by split_ifs <;> positivity
  have := Real.exp_pos (-1)
  positivity

lemma lead_step {m : ℕ} (hm : 2 ≤ m) : lead (2 * m) (m + 1) / lead (2 * m) m = (1 + 1 / (m : ℝ)) * (1 / (1 + Real.exp 2)) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have c := Nat.choose_succ_right_eq (2 * m) m
  rw [show 2 * m - m = m by omega] at c
  have c' : ((2 * m).choose (m + 1) : ℝ) * (m + 1) = (2 * m).choose m * m := by exact_mod_cast c
  have c0 : (0 : ℝ) < (2 * m).choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have c1 : ((2 * m).choose (m + 1) : ℝ) = (2 * m).choose m * m / (m + 1) := by field_simp; linarith
  unfold lead
  rw [ite_eq_right (show ¬ 2 * (m + 1) = 2 * m by omega), ite_eq_left (show 2 * m = 2 * m from rfl), c1]
  have e2 : Real.exp 1 = Real.exp (-1) * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have n1 : (2 * m - 1 : ℝ) ≠ 0 := by linarith
  have x0 := Real.exp_pos (-1)
  have x1 := Real.exp_pos 2
  rw [e2]
  push_cast
  field_simp
  ring

lemma lead_symm {n a : ℕ} (ha : a ≤ n) : lead n (n - a) = lead n a := by
  unfold lead
  rw [Nat.choose_symm ha]
  congr 2
  exact if_congr (by omega) rfl rfl

lemma step_ratio (d : ℕ → ℕ) (hl : ∀ m : ℕ, 2 ≤ m → lead (2 * m) (d m) = lead (2 * m) (m + 1)) :
    Tendsto (fun m : ℕ => lead (2 * m) (d m) / lead (2 * m) m) atTop (𝓝 (1 / (1 + Real.exp 2))) := by
  have t : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) * (1 / (1 + Real.exp 2))) atTop (𝓝 ((1 + 0) * (1 / (1 + Real.exp 2)))) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).mul_const _
  rw [add_zero, one_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [hl m hm, lead_step hm]

lemma jump_aux (cgm : MarginPairs.DenseEnumeration) (d : ℕ → ℕ) (hd : ∀ m : ℕ, 2 ≤ m → (2 * m : ℝ) ≤ 6 * d m ∧ (6 * d m : ℝ) ≤ 5 * (2 * m))
    (hl : ∀ m : ℕ, 2 ≤ m → lead (2 * m) (d m) = lead (2 * m) (m + 1)) :
    Tendsto (fun m : ℕ => sing (2 * m) (d m) / sing (2 * m) m) atTop (𝓝 (1 / (1 + Real.exp 2))) := by
  have a1 := sing_lead cgm d hd
  have a2 := sing_lead cgm (fun m => m) fun m _ => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    constructor <;> linarith
  have t := (a1.mul (step_ratio d hl)).div a2 one_ne_zero
  rw [one_mul, div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have l0 := lead_pos (n := 2 * m) (a := m) (by omega) (by omega)
  have l1 := lead_pos (n := 2 * m) (a := m + 1) (by omega) (by omega)
  rw [← hl m hm] at l1
  simp only [Pi.div_apply]
  field_simp

theorem jump_up (cgm : MarginPairs.DenseEnumeration) :
    Tendsto (fun m : ℕ => sing (2 * m) (m + 1) / sing (2 * m) m) atTop (𝓝 (1 / (1 + Real.exp 2))) := by
  refine jump_aux cgm (fun m => m + 1) (fun m hm => ?_) fun _ _ => rfl
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  constructor <;> linarith

theorem jump_down (cgm : MarginPairs.DenseEnumeration) :
    Tendsto (fun m : ℕ => sing (2 * m) (m - 1) / sing (2 * m) m) atTop (𝓝 (1 / (1 + Real.exp 2))) := by
  refine jump_aux cgm (fun m => m - 1) (fun m hm => ?_) fun m hm => ?_
  · have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    constructor <;> linarith
  · rw [← lead_symm (n := 2 * m) (a := m + 1) (by omega)]; congr 1; omega

end SquaresCt
