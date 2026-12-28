module

public import Review.CliqueTopologyProof.OrderForm
public import Review.CliqueTopologyProof.OrderReadings

@[expose] public section

/-! # The law for topologies

All six deficits lie between the bound from the clique counts and the reserve of the theorem on the
interval. -/

noncomputable section
namespace CliqueTopology

open Finset Filter Real Asymptotics
open scoped Classical Topology
open CliqueCounts (spectrum)
open CliqueCounts.Build (level checks stride)

/-- Every residue class has a member among `M` consecutive integers. -/
theorem residue_after (n y : ℕ) {M : ℕ} (hM : 0 < M) : ∃ x, n < x ∧ x ≤ n+M ∧ x ≡ y [MOD M] := by
  let d := y+(n+1)*M-(n+1)
  have hd : n+1 ≤ y+(n+1)*M := (Nat.le_mul_of_pos_right _ hM).trans (Nat.le_add_left _ _)
  refine ⟨n+1+d%M, by omega, by have := Nat.mod_lt d hM; omega, ?_⟩
  refine (Nat.ModEq.add_left (n+1) (show d%M ≡ d [MOD M] from Nat.mod_mod ..)).trans ?_
  rw [show n+1+d = y+(n+1)*M from Nat.add_sub_of_le hd]
  exact Nat.add_mul_modulus_modEq_iff.mpr rfl

/-- The interval of the theorem, as a part of `T₀(n)`. -/
theorem interval_mem {s g N n : ℕ} (hs : 0 < s) (hg : 0 < g) (hN : 0 < N) (hNg : N ≤ 2^g)
    (hn : n ≤ 2^N) {y : ℕ} (hy : n < y) (room : Nat.log 2 y + orderReserve s g N ≤ n) : y ∈ T₀ n := by
  rw [T₀_eq]
  exact order_interval hs hg hN hNg hn hy room

/-- What is known for large `n`. -/
theorem window : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ orderBudget n + 1 ≤ n ∧ n ≤ 2^(n-orderBudget n-1) ∧
    n ≤ #(spectrum n) ∧ ∀ y, n < y → y ≤ 2^(n-orderBudget n) → y ∈ T₀ n := by
  filter_upwards [CliqueCounts.Build.works, budget_enough, CliqueCounts.wide, eventually_ge_atTop 2]
    with n hw he hc hn
  have hN : 0 < level n := by
    rcases Nat.eq_zero_or_pos (level n) with h | h
    · have := hw.1
      rw [h] at this
      omega
    · exact h
  refine ⟨by omega, by omega, hw.1.trans (Nat.pow_le_pow_right two_pos (by omega)), hc.2,
    fun y h1 h2 => interval_mem hw.2.2.1 hw.2.2.2 hN hw.2.1.le hw.1 h1 ?_⟩
  have h3 := Nat.log_mono_right (b := 2) h2
  rw [Nat.log_pow one_lt_two] at h3
  change _ + orderBudget n ≤ n
  omega

theorem log_between {n Q x S : ℕ} (hQ : Q+1 ≤ n) (h1 : 2^(n-Q-1) ≤ x) (h2 : x ≤ 4*S) :
    (n:ℝ) - logb 2 S - 2 ≤ n - logb 2 x ∧ (n:ℝ) - logb 2 x ≤ Q+1 := by
  have hx : 0 < x := (Nat.two_pow_pos _).trans_le h1
  have hS : (0:ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have a : ((n-Q-1 : ℕ):ℝ) ≤ logb 2 x := by
    rw [le_logb_iff_rpow_le one_lt_two (by exact_mod_cast hx), rpow_natCast]
    exact_mod_cast h1
  have b : logb 2 x ≤ logb 2 (S*4) :=
    logb_le_logb_of_le one_lt_two (by exact_mod_cast hx) (by exact_mod_cast (by omega : x ≤ S*4))
  rw [logb_mul hS.ne' (by norm_num), show (4:ℝ) = 2^2 by norm_num, logb_pow,
    logb_self_eq_one one_lt_two] at b
  have c : ((n-Q-1 : ℕ):ℝ) = n - Q - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hQ]
    push_cast
    ring
  rw [c] at a
  norm_num at b
  constructor <;> linarith

/-- The bounds for the seven numbers. -/
theorem seven : ∀ᶠ n : ℕ in atTop, orderBudget n + 1 ≤ n ∧
    ∀ x ∈ [(T₀ n).ncard, runEnd (T₀ n) (n+1), 2^width (T₀ n), (T n).ncard, runEnd (T n) 2,
      2^width (T n), firstMissing n], 2^(n-orderBudget n-1) ≤ x ∧ x ≤ 4*#(spectrum n) := by
  filter_upwards [window] with n ⟨hn, he, hp, hc, hT⟩
  refine ⟨he, ?_⟩
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, -, f⟩ := readings hn
  have double : 2^(n-orderBudget n) = 2^(n-orderBudget n-1) + 2^(n-orderBudget n-1) := by
    rw [← mul_two, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have grow : T₀ n ⊆ T n := Set.subset_union_left.trans (T_sup hn)
  have cover : ∀ y : ℕ, ∃ x ∈ T₀ n, x ≡ y [MOD 2^(n-orderBudget n-1)] := by
    intro y
    obtain ⟨x, h1, h2, h3⟩ := residue_after n y (Nat.two_pow_pos (n-orderBudget n-1))
    exact ⟨x, hT x h1 (by omega), h3⟩
  -- the lower bounds
  have w₀ : 2^(n-orderBudget n-1) ≤ 2^width (T₀ n) := Nat.pow_le_pow_right two_pos (a3.2 cover)
  have w₁ : 2^(n-orderBudget n-1) ≤ 2^width (T n) := by
    refine Nat.pow_le_pow_right two_pos (b3.2 fun y => ?_)
    obtain ⟨x, h1, h2⟩ := cover y
    exact ⟨x, grow h1, h2⟩
  have r₀ : 2^(n-orderBudget n) ≤ runEnd (T₀ n) (n+1) := a2.2 fun y h1 h2 => hT y h1 h2
  have r₁ : 2^(n-orderBudget n) ≤ runEnd (T n) 2 := b2.2 fun y h1 h2 => by
    rcases Nat.lt_or_ge (n+1) y with h | h
    · exact grow (hT y (by omega) h2)
    · exact T_sup hn (.inr ⟨h1, h⟩)
  have k₀ := residues_card (T₀_finite n) a3.1
  have k₁ := residues_card (T_finite n) b3.1
  -- the upper bounds
  have c₀ : (T₀ n).ncard ≤ #(spectrum n) := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (T₀_sub n) (Finset.finite_toSet _)
  have c₁ : (T n).ncard ≤ #(spectrum n) + n := by
    refine (Set.ncard_le_ncard (T_sub hn) ((Finset.finite_toSet _).union (Set.finite_Icc _ _))).trans
      ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_coe_finset, ← coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have e₀ : runEnd (T₀ n) (n+1) - n ≤ (T₀ n).ncard := by
    rw [← Nat.card_Ioc, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun y hy => ?_) (T₀_finite n)
    have := mem_Ioc.mp (mem_coe.mp hy)
    exact a2.1 y this.1 this.2
  have e₁ : runEnd (T n) 2 + 1 - 2 ≤ (T n).ncard := by
    rw [← Nat.card_Icc, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun y hy => ?_) (T_finite n)
    have := mem_Icc.mp (mem_coe.mp hy)
    exact b2.1 y this.1 this.2
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨w₀.trans k₀, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨w₀, by omega⟩
  · exact ⟨w₁.trans k₁, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨w₁, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- One deficit. -/
theorem form_of_seven {x : ℕ → ℕ} (h : ∀ n, x n ∈ [(T₀ n).ncard, runEnd (T₀ n) (n+1), 2^width (T₀ n),
    (T n).ncard, runEnd (T n) 2, 2^width (T n), firstMissing n]) :
    Form fun n => n - logb 2 (x n) := by
  refine form_between ?_
  filter_upwards [seven] with n hn
  have := hn.2 _ (h n)
  exact log_between hn.1 this.1 this.2

/-- The theorem on finite topologies, as in the paper. -/
theorem topologies :
    Form (fun n => n - logb 2 (T₀ n).ncard) ∧
    Form (fun n => n - logb 2 (runEnd (T₀ n) (n+1))) ∧
    Form (fun n => (n:ℝ) - width (T₀ n)) ∧
    Form (fun n => n - logb 2 (T n).ncard) ∧
    Form (fun n => n - logb 2 (runEnd (T n) 2)) ∧
    Form (fun n => (n:ℝ) - width (T n)) := by
  have power (w : ℕ → ℕ) (h : Form fun n => n - logb 2 ((2^w n : ℕ):ℝ)) :
      Form fun n => (n:ℝ) - w n := by
    have e (n : ℕ) : logb 2 ((2^w n : ℕ):ℝ) = w n := by
      rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one one_lt_two, mul_one]
    simpa only [e] using h
  exact ⟨form_of_seven fun n => by simp, form_of_seven fun n => by simp,
    power _ (form_of_seven fun n => by simp), form_of_seven fun n => by simp,
    form_of_seven fun n => by simp, power _ (form_of_seven fun n => by simp)⟩

/-- The first missing number, as in the paper. -/
theorem first_size :
    Form (fun n => n - logb 2 (firstMissing n)) ∧
    ∀ s g N n : ℕ, 0 < s → 0 < g → 0 < N → 0 < n → N ≤ 2^g → n ≤ 2^N →
      (2:ℝ)^((n:ℝ) - orderReserve s g N) < firstMissing n := by
  refine ⟨form_of_seven fun n => by simp, fun s g N n hs hg hN hn hNg hnN => ?_⟩
  obtain ⟨h2, hf⟩ := (first_least n).1
  have large : n+1 < firstMissing n := by
    by_contra! h
    exact hf (T_sup hn (.inr ⟨h2, h⟩))
  have room : n < Nat.log 2 (firstMissing n) + orderReserve s g N := by
    by_contra! h
    exact hf (T_sup hn (.inl (interval_mem hs hg hN hNg hnN (by omega) h)))
  calc (2:ℝ)^((n:ℝ) - orderReserve s g N) < 2^((Nat.log 2 (firstMissing n):ℕ):ℝ) := by
        refine rpow_lt_rpow_of_exponent_lt one_lt_two ?_
        rw [sub_lt_iff_lt_add]
        exact_mod_cast room
    _ ≤ firstMissing n := by
        rw [rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)

end CliqueTopology
