module

public import Review.BallsLeadersProof.Tables
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A uniform half-full center has exponentially fewer neighbors than X₀. -/

noncomputable section
namespace BallsPictures
open Finset BallsWeights BallsLeaders Filter Topology
open BallsSigns (Table)
open BallsConc (HalfFull errs Best mem_errs)
open scoped Classical

variable {r n h : ℕ}

/-- The tables that are a given sign product off the lines R, C. -/
def nearBy (R C : Finset (Fin n)) (s t : Fin n → Bool) : Finset (Table n) :=
  {X | ∀ i ∉ R, ∀ j ∉ C, X i j = xor (s i) (t j)}

theorem nearBy_card (R C : Finset (Fin n)) (s t : Fin n → Bool) {k : ℕ} (hR : #R ≤ k) (hC : #C ≤ k) :
    #(nearBy R C s t) ≤ 2 ^ (2 * k * n) := by
  set L : Finset (Fin n × Fin n) := R ×ˢ univ ∪ univ ×ˢ C
  have cL : #L ≤ 2 * k * n := by
    refine (card_union_le _ _).trans ?_
    rw [card_product, card_product, card_univ, Fintype.card_fin]
    nlinarith
  calc #(nearBy R C s t) ≤ #(univ : Finset (L → Bool)) := by
        refine card_le_card_of_injOn (fun X c => X c.1.1 c.1.2) (fun _ _ => mem_univ _) ?_
        intro X hX Y hY e
        have hX := (mem_filter.mp hX).2; have hY := (mem_filter.mp hY).2
        funext i j
        by_cases c : (i, j) ∈ L
        · exact congr_fun e ⟨(i, j), c⟩
        · have c' : i ∉ R ∧ j ∉ C := by simpa [L, not_or] using c
          rw [hX i c'.1 j c'.2, hY i c'.1 j c'.2]
    _ = 2 ^ #L := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) cL

/-- Tables whose best signs have a small matching number. -/
theorem few_near (n k : ℕ) : #{X : Table n | ∃ s t, Best X s t ∧ matching (errs X s t) ≤ k} ≤ 2 ^ (4 * n + 2 * k * n) := by
  let I := (Finset (Fin n) × Finset (Fin n)) × ((Fin n → Bool) × (Fin n → Bool))
  let G : Finset I := {p | #p.1.1 ≤ k ∧ #p.1.2 ≤ k}
  have sub : ({X : Table n | ∃ s t, Best X s t ∧ matching (errs X s t) ≤ k} : Finset (Table n)) ⊆
      G.biUnion fun p => nearBy p.1.1 p.1.2 p.2.1 p.2.2 := by
    intro X hX
    obtain ⟨s, t, -, hm⟩ := (mem_filter.mp hX).2
    obtain ⟨M, -, i1, i2, eq, cover⟩ := largest (errs X s t)
    refine mem_biUnion.mpr ⟨((M.image Prod.fst, M.image Prod.snd), (s, t)), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · rw [card_image_of_injOn i1]; omega
    · rw [card_image_of_injOn i2]; omega
    · intro i hi j hj
      by_contra g
      exact (cover (i, j) (mem_errs.mpr g)).elim hi hj
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (2 ^ (2 * k * n)) fun p hp => ?_).trans ?_)
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
    exact nearBy_card _ _ _ _ h1 h2
  · rw [pow_add]
    refine Nat.mul_le_mul_right _ ((card_le_univ G).trans (le_of_eq ?_))
    simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    ring

/-- A square of order h and its complement give a half-full table of order 2h. -/
def double (h : ℕ) (Y : Fin h → Fin h → Bool) : Table (2 * h) := fun i j =>
  if hi : i.val % h < h ∧ j.val % h < h then
    xor (xor (decide (i.val < h)) (decide (j.val < h))) (Y ⟨i.val % h, hi.1⟩ ⟨j.val % h, hi.2⟩) else false

theorem two_halves (h : ℕ) (f : Fin h → Bool) (b : Bool) : ∀ h0 : 0 < h,
    2 * #{j : Fin (2 * h) | xor (xor b (decide (j.val < h))) (f ⟨j.val % h, Nat.mod_lt _ h0⟩) = true} = 2 * h := by
  intro h0
  congr 1
  refine Eq.trans ?_ (Fintype.card_fin h)
  rw [← card_univ]
  symm
  refine card_nbij' (fun i : Fin h => if xor b (f i) then ⟨i.val + h, by omega⟩ else ⟨i.val, by omega⟩)
    (fun j => ⟨j.val % h, Nat.mod_lt _ h0⟩) ?_ ?_ ?_ ?_
  · intro i _
    have e1 : (i.val + h) % h = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have e2 : i.val % h = i.val := Nat.mod_eq_of_lt i.isLt
    cases b <;> cases hf : f i <;> simp [hf, e1, e2]
  · intro _ _; exact mem_coe.mpr (mem_univ _)
  · intro i _
    have e1 : (i.val + h) % h = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have e2 : i.val % h = i.val := Nat.mod_eq_of_lt i.isLt
    refine Fin.ext ?_
    dsimp only; split_ifs <;> simp [e1, e2]
  · intro j hj
    have hj : xor (xor b (decide (j.val < h))) (f ⟨j.val % h, Nat.mod_lt _ h0⟩) = true := by simpa using hj
    refine Fin.ext ?_
    by_cases c : j.val < h
    · have e2 : j.val % h = j.val := Nat.mod_eq_of_lt c
      simp only [c, decide_true] at hj
      have : xor b (f ⟨j.val % h, Nat.mod_lt _ h0⟩) = false := by revert hj; cases b <;> cases f ⟨j.val % h, _⟩ <;> simp
      dsimp only; rw [this]; simp [e2]
    · have := j.isLt
      have e2 : j.val % h + h = j.val := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [c, decide_false, Bool.xor_false] at hj
      simp [hj, e2]

theorem double_eq (h0 : 0 < h) (Y : Fin h → Fin h → Bool) (i j : Fin (2 * h)) : double h Y i j =
    xor (xor (decide (i.val < h)) (decide (j.val < h))) (Y ⟨i.val % h, Nat.mod_lt _ h0⟩ ⟨j.val % h, Nat.mod_lt _ h0⟩) := by
  unfold double; rw [dif_pos ⟨Nat.mod_lt _ h0, Nat.mod_lt _ h0⟩]

theorem double_half (h0 : 0 < h) (Y : Fin h → Fin h → Bool) : HalfFull (double h Y) := by
  constructor
  · intro i; simp only [double_eq h0]; exact two_halves h _ _ h0
  · intro j; simp only [double_eq h0]
    simp_rw [Bool.xor_comm _ (decide (j.val < h))]
    exact two_halves h (fun i => Y i ⟨j.val % h, Nat.mod_lt _ h0⟩) _ h0

theorem many_half (h0 : 0 < h) : 2 ^ (h * h) ≤ #{X : Table (2 * h) | HalfFull X} := by
  calc 2 ^ (h * h) = #(univ : Finset (Fin h → Fin h → Bool)) := by simp [pow_mul]
    _ ≤ _ := card_le_card_of_injOn (double h) (fun Y _ => mem_filter.mpr ⟨mem_univ _, double_half h0 Y⟩) (by
      intro Y _ Y' _ e
      funext i j
      have := congr_fun (congr_fun e ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
      rw [double_eq h0, double_eq h0] at this
      simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this)

theorem random_center (hr : 1 ≤ r) : ∃ c : ℝ, 0 < c ∧ Tendsto (fun h : ℕ =>
    (#{X : Table (2 * h) | HalfFull X ∧ Real.exp (-(c * (2 * h : ℕ))) * #(ball r (center (2 * h))) < #(ball r X)} : ℝ) /
      #{X : Table (2 * h) | HalfFull X}) atTop (𝓝 0) := by
  obtain ⟨C, c, c0, H⟩ : ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, HalfFull X →
      ∀ σ τ : Fin n → ℝ, BallsSigns.Minimizing X σ τ →
      (#(ball r X) : ℝ) / #(ball r (center n)) ≤ C * Real.exp (-(c * matching (BallsSigns.errors X σ τ))) := by
    obtain ⟨c, C, c0, -, h'⟩ := (answer hr).2
    exact ⟨C, c, c0, fun n hn ev X hX σ τ mn => (h' n hn ev X hX σ τ mn).2⟩
  refine ⟨c / 32, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 1 / (c / 32))
  have lim : Tendsto (fun h : ℕ => ((1 : ℝ) / 2) ^ h) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ lim
  filter_upwards [eventually_ge_atTop (max N 18)] with h hh
  have hN' : N ≤ h := (le_max_left _ _).trans hh
  have h18 : 18 ≤ h := (le_max_right _ _).trans hh
  have big : C ≤ Real.exp (c / 32 * (2 * h : ℕ)) := by
    rw [div_lt_iff₀ (by positivity)] at hN
    have : (N : ℝ) ≤ h := by exact_mod_cast hN'
    have h1 : C ≤ c / 32 * (2 * h : ℕ) := by
      push_cast
      have := le_max_left C 1
      have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith
    linarith [Real.add_one_le_exp (c / 32 * (2 * h : ℕ))]
  have sub : ({X : Table (2 * h) | HalfFull X ∧ Real.exp (-(c / 32 * (2 * h : ℕ))) * #(ball r (center (2 * h))) < #(ball r X)} : Finset (Table (2 * h))) ⊆
      ({X | ∃ s t, Best X s t ∧ matching (errs X s t) ≤ 2 * h / 16} : Finset (Table (2 * h))) := by
    intro X hX
    obtain ⟨half, lt⟩ := (mem_filter.mp hX).2
    obtain ⟨s, t, hb⟩ := best_exists X
    refine mem_filter.mpr ⟨mem_univ _, s, t, hb, ?_⟩
    by_contra g; push Not at g
    have u := H (2 * h) (by omega) (even_two_mul h) X half _ _ (rs_min hb)
    rw [rs_errors] at u
    have g' : ((2 * h : ℕ) : ℝ) ≤ 16 * matching (errs X s t) := by
      exact_mod_cast (by omega : 2 * h ≤ 16 * matching (errs X s t))
    have B : (0 : ℝ) < #(ball r (center (2 * h))) := by exact_mod_cast ball_pos (r := r) _
    rw [← lt_div_iff₀ B] at lt
    have v : C * Real.exp (-(c * matching (errs X s t))) ≤ Real.exp (-(c / 32 * (2 * h : ℕ))) := by
      calc _ ≤ Real.exp (c / 32 * (2 * h : ℕ)) * Real.exp (-(c * matching (errs X s t))) := by gcongr
        _ = Real.exp (c / 32 * (2 * h : ℕ) + -(c * matching (errs X s t))) := (Real.exp_add _ _).symm
        _ ≤ _ := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith
    linarith
  have top := (card_le_card sub).trans (few_near (2 * h) (2 * h / 16))
  have bot := many_half (h := h) (by omega)
  have ex : 4 * (2 * h) + 2 * (2 * h / 16) * (2 * h) + h ≤ h * h := by
    have : 2 * h / 16 * 8 ≤ h := by omega
    nlinarith
  have B : (0 : ℝ) < #{X : Table (2 * h) | HalfFull X} := by exact_mod_cast lt_of_lt_of_le (by positivity) bot
  rw [div_le_iff₀ B, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have := calc _ * 2 ^ h ≤ 2 ^ (4 * (2 * h) + 2 * (2 * h / 16) * (2 * h)) * 2 ^ h := Nat.mul_le_mul_right (2 ^ h) top
    _ = 2 ^ (4 * (2 * h) + 2 * (2 * h / 16) * (2 * h) + h) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by norm_num) ex
    _ ≤ _ := bot
  exact_mod_cast this

end BallsPictures
