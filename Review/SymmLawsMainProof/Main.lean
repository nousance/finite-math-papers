module

public import Review.SymmLawsMainProof.Upper

@[expose] public section

/-! # Graphs with a fixed number of edges and low rank -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open FiniteMath.SymmCount (omega Catalogues CharBound FreimanRuzsa scaleT scaleT_le one_le_scaleT inv_le_omega)
open scoped Classical

theorem ones_card {F : Type} [Fintype F] (y : ℕ) :
    ((univ : Finset (F → Bool)).filter fun x => ones x = y).card = (Fintype.card F).choose y := by
  rw [← card_univ (α := F), ← card_powersetCard]
  refine card_bij (fun x _ => univ.filter fun f => x f = true) ?_ ?_ ?_
  · intro x hx
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_filter]; exact (mem_filter.1 hx).2
  · intro x _ x' _ h
    funext f
    have := Finset.ext_iff.1 h f
    simpa using this
  · intro S hS
    refine ⟨fun f => decide (f ∈ S), ?_, by ext; simp⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    unfold ones
    rw [← card_filter, ← (mem_powersetCard.1 hS).2]; congr 1; ext; simp

/-- The number of labelled graphs with `m` edges. -/
theorem graphs_card (n m : ℕ) :
    {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m}.ncard = (n.choose 2).choose m := by
  rw [← card_pairs, ← ones_card, ← Set.ncard_coe_finset]
  let g : (Pairs n → Bool) → SimpleGraph (Fin n) := fun x => toGraph (tab x) (tab_symm x) (tab_self x)
  have ge : ∀ x, (g x).edgeSet.ncard = ones x := by
    intro x
    have h1 := twice_edges (g x)
    have h2 := tab_sum x
    have h3 : ∑ i, ∑ j, (if (g x).Adj i j then 1 else 0) = ∑ i, ∑ j, if tab x i j = true then 1 else 0 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
    omega
  symm
  refine Set.ncard_congr (fun x _ => g x) ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [ge, hx]
  · intro x x' _ _ h
    funext p
    rw [← tab_pair x, ← tab_pair x']
    have := congrArg (fun G : SimpleGraph (Fin n) => G.Adj p.1.1 p.1.2) h
    exact Bool.eq_iff_iff.2 (iff_of_eq this)
  · intro G hG
    have e : g (fun p => decide (G.Adj p.1.1 p.1.2)) = G := by
      ext i j
      change tab _ i j = true ↔ _
      unfold tab
      rcases lt_trichotomy i j with h | h | h
      · simp [h]
      · subst h; simp
      · simp [h, h.not_gt, G.adj_comm]
    refine ⟨_, ?_, e⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hG ⊢
    rw [← ge, e, hG]

theorem count_mono (n m t : ℕ) (e : Bool) : count n m t true ≤ count n m t e ∧ count n m t e ≤ count n m t false := by
  constructor <;>
  · refine Set.ncard_le_ncard (fun G hG => ?_) (Set.toFinite _)
    obtain ⟨h1, h2⟩ := hG
    refine ⟨h1, ?_⟩
    cases e <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h2 ⊢ <;> omega

theorem linear_absorb {n t : ℕ} (ht : 1 ≤ t) : (n:ℝ) ≤ 2*((n:ℝ)*t*omega t) := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h1 := inv_le_omega (by linarith : (0:ℝ) ≤ t)
  have h2 := scaleT_le ht
  have h3 := one_le_scaleT (by linarith : (0:ℝ) ≤ t)
  have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have h5 : 1 ≤ 2*(t*omega t) := by nlinarith
  calc (n:ℝ) = n*1 := by ring
    _ ≤ n*(2*(t*omega t)) := by gcongr
    _ = _ := by ring

theorem scale_sqrt {t : ℝ} (ht : 1 ≤ t) : scaleT t ≤ 6*Real.sqrt t := by
  have s1 : 1 ≤ Real.sqrt t := by rw [Real.one_le_sqrt]; exact ht
  have st : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  have l2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : t+2 ≤ (2*Real.sqrt t)^2 := by nlinarith
  unfold scaleT Real.logb
  rw [div_le_iff₀ (by linarith)]
  calc Real.log (t+2) ≤ Real.log ((2*Real.sqrt t)^2) := Real.log_le_log (by linarith) h1
    _ = 2*Real.log (2*Real.sqrt t) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 2*(2*Real.sqrt t - 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*Real.sqrt t); linarith
    _ ≤ 6*Real.sqrt t*(2/3) := by linarith
    _ ≤ _ := by gcongr

theorem sqrt_absorb {n t : ℕ} {η : ℝ} (η0 : 0 < η) (η1 : η < 1/2) (ht : 1 ≤ t) (h : η*n/2 ≤ t) :
    (n:ℝ)*Real.sqrt n ≤ 24/η*((n:ℝ)*t*omega t) := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h1 := inv_le_omega (by linarith : (0:ℝ) ≤ t)
  have h3 := one_le_scaleT (by linarith : (0:ℝ) ≤ t)
  have h2 := scale_sqrt t1
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have s0 : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
  have st : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
  have h5 : 1 ≤ omega t * (6*Real.sqrt t) := h4.trans (by gcongr)
  have h6 : Real.sqrt n ≤ 4/η*Real.sqrt t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, sq (Real.sqrt t), st, div_pow]
    have : (n:ℝ) ≤ 2/η*t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ η0]; linarith
    refine this.trans ?_
    have h7 : 2/η ≤ 4^2/η^2 := by
      rw [div_le_div_iff₀ η0 (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_right h7 (by linarith)
  calc (n:ℝ)*Real.sqrt n ≤ n*(4/η*Real.sqrt t*1) := by rw [mul_one]; gcongr
    _ ≤ n*(4/η*Real.sqrt t*(omega t*(6*Real.sqrt t))) := by gcongr
    _ = 24/η*(n*(Real.sqrt t*Real.sqrt t)*omega t) := by ring
    _ = _ := by rw [st]

/-- Theorem 1.1. -/
theorem main_count (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {η : ℝ} (η0 : 0 < η) (η1 : η < 1/2) :
    ∃ (t₀ : ℕ) (K : ℝ), ∀ (n m t : ℕ) (e : Bool), t₀ ≤ t → t ≤ n → η * (n.choose 2 : ℕ) ≤ m →
      (m:ℝ) ≤ (1-η) * (n.choose 2 : ℕ) → 0 < count n m t e ∧
      |lg (count n m t e) - bits n m t| ≤ K*((n:ℝ)*t*omega t) ∧
      |-lg (count n m t e / ({G : SimpleGraph (Fin n) | G.edgeSet.ncard = m}.ncard : ℝ)) -
        ((n.choose 2 : ℕ) * H2 (m / (n.choose 2 : ℕ)) - bits n m t)| ≤ K*((n:ℝ)*t*omega t) := by
  obtain ⟨c, hc⟩ := SymmCount.character_bias_sample p Cf hFR
  have hN := SymmCount.catalogues_of_naming (SymmCount.naming_of_inputs hc
    (SymmNaming.peeling_input p (Fact.out : p.Prime).two_le) (SymmNaming.short_input Cf hFR))
  obtain ⟨K, K0, U⟩ := upper hc hN
  obtain ⟨t₀, C, C0, h8, L, -⟩ := loss η0 η1
  refine ⟨t₀, (K + 2) + C*(2+24/η) + 4, ?_⟩
  intro n m t e ht htn hm1 hm2
  obtain ⟨N0, B1, -, -⟩ := L n m t ht htn hm1 hm2
  have t1 : 1 ≤ t := by omega
  have t1' : (1:ℝ) ≤ t := by exact_mod_cast t1
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  have n0 : (0:ℝ) < n := by linarith
  have f0 : 0 < free n t := lt_of_lt_of_le (by positivity) (free_ge (n := n) (by omega) htn)
  obtain ⟨c1, c2⟩ := count_mono n m t e
  have Ne : 0 < count n m t e := lt_of_lt_of_le N0 c1
  have l1 : lg (count n m t true) ≤ lg (count n m t e) := lg_mono (by exact_mod_cast N0) (by exact_mod_cast c1)
  have l2 : lg (count n m t e) ≤ lg (count n m t false) := lg_mono (by exact_mod_cast Ne) (by exact_mod_cast c2)
  have u := U n m t η η0 η1 (by omega) htn f0 hm1 hm2 (lt_of_lt_of_le Ne c2)
  have ab := linear_absorb (n := n) t1
  set V := (n:ℝ)*t*omega t with hV
  have V0 : 0 ≤ V := by linarith
  have low : bits n m t ≤ lg (count n m t true) + C*(2+24/η)*V := by
    rcases B1 with B | ⟨h, B⟩
    · have : C*(n:ℝ) ≤ C*(2*V) := by gcongr
      have : 0 ≤ C*(24/η)*V := by positivity
      linarith
    · have s := sqrt_absorb η0 η1 t1 h
      have h1 : ((n:ℝ)-t)*Real.sqrt n ≤ n*Real.sqrt n :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have : C*((n:ℝ) + ((n:ℝ)-t)*Real.sqrt n) ≤ C*(2*V + 24/η*V) :=
        mul_le_mul_of_nonneg_left (by linarith) C0
      linarith
  have CV : 0 ≤ C*(2+24/η)*V := by positivity
  have KV : 0 ≤ K*V := by positivity
  have first : |lg (count n m t e) - bits n m t| ≤ ((K + 2) + C*(2+24/η))*V := by
    rw [abs_le]; constructor <;> linarith
  refine ⟨Ne, first.trans (by linarith), ?_⟩
  rw [graphs_card]
  have M0r : (0:ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have mM : m ≤ n.choose 2 := by
    have : (m:ℝ) ≤ (n.choose 2 : ℕ) := hm2.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le mM
  have hqr : ((n.choose 2 : ℕ):ℝ) = m + q := by rw [hq]; push_cast; rfl
  have b1 := binom_lower m q
  have b2 := binom_upper m q
  rw [← hq] at b1 b2
  have b3 : lg ((m:ℝ)+q+1) ≤ 2*n := by
    refine lg_small (by positivity) ?_
    rw [← hqr, choose_real]; nlinarith
  have g : ((n.choose 2 : ℕ):ℝ) * H2 (m/(n.choose 2 : ℕ)) = gain m q := by
    rw [hqr]; exact gain_eq (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rw [← hqr]; exact M0r)
  have cp : (0:ℝ) < ((n.choose 2).choose m : ℕ) := by exact_mod_cast Nat.choose_pos mM
  have l3 : lg (count n m t e / ((n.choose 2).choose m : ℕ)) = lg (count n m t e) - lg ((n.choose 2).choose m : ℕ) :=
    Real.logb_div (by exact_mod_cast Ne.ne') cp.ne'
  rw [l3, g]
  have f := abs_le.1 first
  rw [abs_le]; constructor <;> linarith [f.1, f.2]

end FiniteMath.SymmLaws
