module

public import Review.SymmGridProof.PivotSum
public import Review.SymmWeightProof.Exact

@[expose] public section

/-! # The weighted sum over one exact rank -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC pow_two
  costC_nonneg family_mass label_mass heavy_dense lossC batchC sum_le_inj sum_cover rankLoss)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

theorem all_pivots {a : ℝ} {σ : Fin s → Fin s → Γ.Sym → ℝ} (hσ : IsSym Γ a σ) :
    ∑ U ∈ pivots Γ s, bwt σ U ≤ a^s.choose 2 * (2:ℝ)^(Γ.bits*s) := by
  have h1 := hσ.sum_le
  rw [Fintype.card_fin, Γ.size_pow] at h1
  exact le_trans (sum_le_inj (pivots Γ s) univ (fun U => symAt U) (fun _ _ => mem_univ _)
    (fun U hU V hV e => by funext i j; exact symAt_eq (mem_filter.1 hU).2.1 (mem_filter.1 hV).2.1 e i j) _
    (fun f => ∏ z, cell σ f z) (fun f => Finset.prod_nonneg fun z _ => hσ.cell_nonneg _ _) fun U _ => le_rfl) h1

theorem comp_all {a : ℝ} (U : Tab Γ s) (R : ℕ) (u : Fin R → Fin s → Γ.Sym → ℝ)
    (hu : ∀ i, IsGrid a (u i)) (a0 : 0 ≤ a) : compMass U R u ≤ (a^s)^R := by
  calc compMass U R u ≤ ∑ z : Fin R → Word Γ s, ∏ i, wgt (u i) (z i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
          Finset.prod_nonneg fun i _ => (hu i).wgt_nonneg _
    _ = ∏ i, ∑ x, wgt (u i) x := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ _i : Fin R, a^s := prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => (hu i).wgt_nonneg _) fun i _ => by
        have := (hu i).sum_le; rwa [Fintype.card_fin] at this
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The level of a pivot, in bits. -/
def levelOf (β κ : ℝ) (U : Tab Γ s) : ℕ :=
  Nat.findGreatest (fun j => j = 0 ∨ Big Γ (dens β s) (AllGrids Γ κ) (j:ℝ) U) ⌈κ*s⌉₊

theorem levelOf_top (U : Tab Γ s) :
    ¬ Big Γ (dens β s) (AllGrids Γ κ) ((levelOf β κ U : ℕ) + 1 : ℝ) U := by
  intro hb
  by_cases h : levelOf β κ U + 1 ≤ ⌈κ*s⌉₊
  · have := Nat.findGreatest_is_greatest (P := fun j => j = 0 ∨ Big Γ (dens β s) (AllGrids Γ κ) (j:ℝ) U)
      (Nat.lt_succ_self (levelOf β κ U)) h
    exact this (Or.inr (by push_cast; exact hb))
  · obtain ⟨u, hu, X, c, hX⟩ := hb
    have w0 : ∀ q, 0 ≤ labW u q := fun q => (hu q.1).wgt_nonneg _
    have h1 : mass (labW u) (hvy (dens β s) U u X c) ≤ ((2:ℝ)^κ)^s := by
      refine (mass_mono w0 ((filter_subset _ _).trans inter_subset_right)).trans ?_
      rw [label_mass]
      have := (hu c).sum_le
      rwa [Fintype.card_fin] at this
    have h2 := hX.trans h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, Real.rpow_le_rpow_left_iff one_lt_two] at h2
    have h3 := Nat.le_ceil (κ*s)
    have h4 : (⌈κ*s⌉₊:ℝ) < (levelOf β κ U : ℕ) + 1 := by exact_mod_cast not_le.1 h
    linarith

theorem levelOf_attained (U : Tab Γ s) (h : levelOf β κ U ≠ 0) :
    Big Γ (dens β s) (AllGrids Γ κ) ((levelOf β κ U : ℕ) : ℝ) U := by
  have := Nat.findGreatest_spec (P := fun j => j = 0 ∨ Big Γ (dens β s) (AllGrids Γ κ) (j:ℝ) U)
    (Nat.zero_le ⌈κ*s⌉₊) (Or.inl rfl)
  exact this.resolve_left h

theorem exact_param_mass (hsn : s ≤ n) (r₀ : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 < κ)
    {σ : Fin n → Fin n → Γ.Sym → ℝ} (hσ : IsSym Γ ((2:ℝ)^κ) σ) {Q a μ : ℝ} {M e : ℕ}
    (hQ : ∀ σ : Fin s → Fin s → Γ.Sym → ℝ, IsSym Γ ((2:ℝ)^κ) σ → NamedMass b Γ n₀ c₀ s κ σ Q) (Q0 : 0 ≤ Q)
    (a0 : 0 ≤ a) (μ0 : 0 ≤ μ) (hC : CatalogueK b Γ n₀ c₀ s M e a) (hM : (M:ℝ) ≤ (2:ℝ)^μ) :
    ∑ X ∈ family Γ n s true, bwt σ X ≤
      (2:ℝ)^(κ*lead n s + (n + (κ*s+1) + (Γ.bits*s + rankLoss β (B+2*q) κ Q a μ e n s))) := by
  have h := r₀.base
  have bb := Γ.bits_nonneg
  set R := n - s with hRdef
  have Rr : (R:ℝ) = n - s := by rw [hRdef, Nat.cast_sub hsn]
  have s1 := h.sR
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have ℓ0 : 0 ≤ lossC (B+2*q) s := by
    have := h.B0; have := h.one_le_quot; unfold lossC; positivity
  set W := κ*lead n s + (Γ.bits*s + rankLoss β (B+2*q) κ Q a μ e n s) with hW
  have key : ∑ X ∈ family Γ n s true, bwt σ X ≤ (n.choose s : ℝ) * ((2:ℝ)^(κ*s+1) * (2:ℝ)^W) := by
    refine pivot_mass hsn hσ _ fun f g hf hg hfg => ?_
    have hσ' := hσ.comap hf
    set σ' : Fin s → Fin s → Γ.Sym → ℝ := fun i j => σ (f i) (f j)
    set u : Fin R → Fin s → Γ.Sym → ℝ := fun j k => σ (f k) (g j)
    have hu : ∀ j, IsGrid ((2:ℝ)^κ) (u j) := fun j =>
      ⟨fun _ => hσ.nonneg _ _, fun _ => hσ.le_one _ _, fun k => hσ.total _ _ (hfg k j)⟩
    have each : ∀ j, ∑ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j), bwt σ' U * compMass U R u ≤
        (2:ℝ)^W := by
      intro j
      rcases ((pivots Γ s).filter (fun U => levelOf β κ U = j)).eq_empty_or_nonempty with he | ⟨U₀, hU₀⟩
      · rw [he, sum_empty]; positivity
      have cm : ∀ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j),
          compMass U R u ≤ (2:ℝ)^(R*((j:ℝ)+1+1) + ((R:ℝ)/s+1)*batchC β κ s) := by
        intro U hU
        have ht := levelOf_top (β := β) (κ := κ) U
        rw [(mem_filter.1 hU).2] at ht
        exact comp_mass r₀ κ0.le U ((j:ℝ)+1) (by positivity) ht R u hu
      have pm : ∑ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j), bwt σ' U ≤
          (2:ℝ)^(2*μ + κ*((s:ℝ)^2/2 + e*s) - (j - lossC (B+2*q) s - 1 - a - κ)*s/4 + Q + (Γ.bits*s + s)) ∧
          (j:ℝ) ≤ κ*s/2 + lossC (B+2*q) s := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · refine ⟨?_, by simp only [Nat.cast_zero]; positivity⟩
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ => hσ'.bwt_nonneg U).trans
            ((all_pivots hσ').trans ?_)
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have ch : ((s.choose 2 : ℕ):ℝ) ≤ (s:ℝ)^2/2 := by
            rw [Nat.choose_two_right]
            refine Nat.cast_div_le.trans ?_
            have : ((s*(s-1) : ℕ):ℝ) ≤ (s:ℝ)*s := by exact_mod_cast Nat.mul_le_mul_left s (Nat.sub_le s 1)
            push_cast at this ⊢
            linarith
          have c1 := mul_le_mul_of_nonneg_left ch κ0.le
          have c2 : 0 ≤ κ*(e*s:ℝ) := by positivity
          have c3 : 0 ≤ (lossC (B+2*q) s + 1 + a + κ)*s/4 := by positivity
          simp only [Nat.cast_zero]
          linarith
        · have jp : (0:ℝ) < j := by exact_mod_cast hj
          have att : ∀ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j),
              Big Γ (dens β s) (AllGrids Γ κ) (j:ℝ) U := by
            intro U hU
            have hl := (mem_filter.1 hU).2
            have := levelOf_attained (β := β) (κ := κ) U (by omega)
            rwa [hl] at this
          constructor
          · have lm := level_mass r₀ κ0 hσ' (hQ σ' hσ') hC a0 (AllGrids Γ κ) (fun u hu => hu) j jp
            refine (sum_le_sum_of_subset_of_nonneg (fun U hU => mem_filter.2 ⟨(mem_filter.1 hU).1, att U hU⟩)
              fun U _ _ => hσ'.bwt_nonneg U).trans (lm.trans ?_)
            have e1 : (2:ℝ)^(2*μ + κ*((s:ℝ)^2/2 + e*s) - (j - lossC (B+2*q) s - 1 - a - κ)*s/4 + Q + (Γ.bits*s + s)) =
                (2:ℝ)^(2*μ) * (2:ℝ)^(κ*((s:ℝ)^2/2 + e*s) - (j - lossC (B+2*q) s - 1 - a - κ)*s/4 + Q) * (2:ℝ)^(Γ.bits*s + s) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
            rw [e1]
            have e2 : (M:ℝ)^2 ≤ (2:ℝ)^(2*μ) := by
              calc (M:ℝ)^2 ≤ ((2:ℝ)^μ)^2 := by gcongr
                _ = (2:ℝ)^(2*μ) := by rw [mul_comm, Real.rpow_mul two_pos.le]; norm_num
            have e3 : (1:ℝ) ≤ (2:ℝ)^(Γ.bits*s + s) := Real.one_le_rpow one_le_two (by positivity)
            refine (mul_le_mul_of_nonneg_right e2 (by positivity)).trans (le_mul_of_one_le_right (by positivity) e3)
          · obtain ⟨u₀, hu₀, X₀, c₀, h₀⟩ := att U₀ hU₀
            exact heavy_half_mass r₀ κ0.le U₀ (mem_filter.1 hU₀).1 u₀ hu₀ X₀ c₀ j jp h₀
      calc _ ≤ ∑ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j), bwt σ' U *
            (2:ℝ)^(R*((j:ℝ)+1+1) + ((R:ℝ)/s+1)*batchC β κ s) :=
            sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (cm U hU) (hσ'.bwt_nonneg U)
        _ = (∑ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j), bwt σ' U) *
            (2:ℝ)^(R*((j:ℝ)+1+1) + ((R:ℝ)/s+1)*batchC β κ s) := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right pm.1 (by positivity)
        _ = _ := (Real.rpow_add two_pos _ _).symm
        _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have main : κ*((s:ℝ)^2/2) + j*(R - s/4) ≤ κ*lead n s + lossC (B+2*q) s*R := by
            have h1 : (s:ℝ)^2/2 ≤ lead n s := le_max_left _ _
            have h2 : (n:ℝ)*s/2 - (s:ℝ)^2/8 ≤ lead n s := le_max_right _ _
            have k1 := mul_le_mul_of_nonneg_left h1 κ0.le
            have k2 := mul_le_mul_of_nonneg_left h2 κ0.le
            have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
            rcases le_total ((R:ℝ) - s/4) 0 with h' | h'
            · nlinarith [mul_nonneg ℓ0 R0, mul_nonpos_of_nonneg_of_nonpos j0 h']
            · have h3 := mul_le_mul_of_nonneg_right pm.2 h'
              have h4 : 0 ≤ lossC (B+2*q) s*(s/4) := by positivity
              have h5 : (n:ℝ) = R + s := by rw [Rr]; ring
              rw [h5] at k2 ⊢
              linarith
          rw [hW]; unfold rankLoss; rw [← Rr]
          linarith
    have cov : ∑ U ∈ pivots Γ s, bwt σ' U * compMass U R u ≤
        ∑ j ∈ range (⌈κ*s⌉₊+1), ∑ U ∈ (pivots Γ s).filter (fun U => levelOf β κ U = j), bwt σ' U * compMass U R u :=
      sum_cover _ _ _ _ (fun U => mul_nonneg (hσ'.bwt_nonneg U)
        (sum_nonneg fun z _ => Finset.prod_nonneg fun i _ => (hu i).wgt_nonneg _))
        fun U hU => ⟨levelOf β κ U, mem_range.2 (Nat.lt_succ_of_le (Nat.findGreatest_le _)),
          mem_filter.2 ⟨hU, rfl⟩⟩
    refine cov.trans ((sum_le_sum fun j _ => each j).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have c1 : ((⌈κ*s⌉₊+1 : ℕ):ℝ) ≤ (2:ℝ)^(⌈κ*s⌉₊:ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := ⌈κ*s⌉₊))
    exact c1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one (by positivity)).le)
  have ch : (n.choose s : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow n s
  refine key.trans ((mul_le_mul_of_nonneg_right ch (by positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 1; rw [hW]; ring

theorem trivial_mass (hsn : s ≤ n) (hs : 1 ≤ s) (κ0 : 0 ≤ κ)
    {σ : Fin n → Fin n → Γ.Sym → ℝ} (hσ : IsSym Γ ((2:ℝ)^κ) σ) :
    ∑ X ∈ family Γ n s true, bwt σ X ≤ (2:ℝ)^((2+2*κ+Γ.bits)*((n:ℝ)*s)) := by
  have a0 : (0:ℝ) ≤ (2:ℝ)^κ := by positivity
  have key := pivot_mass hsn hσ ((((2:ℝ)^κ)^s.choose 2 * (2:ℝ)^(Γ.bits*s)) * (((2:ℝ)^κ)^s)^(n-s))
    fun f g hf hg hfg => by
      have hσ' := hσ.comap hf
      have hu : ∀ j, IsGrid ((2:ℝ)^κ) (fun k => σ (f k) (g j)) := fun j =>
        ⟨fun _ => hσ.nonneg _ _, fun _ => hσ.le_one _ _, fun k => hσ.total _ _ (hfg k j)⟩
      calc _ ≤ ∑ U ∈ pivots Γ s, bwt (fun i j => σ (f i) (f j)) U * (((2:ℝ)^κ)^s)^(n-s) :=
            sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (comp_all U _ _ hu a0) (hσ'.bwt_nonneg U)
        _ ≤ _ := by
            rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (all_pivots hσ') (by positivity)
  have ch : (n.choose s : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n s
  refine key.trans ((mul_le_mul_of_nonneg_right ch (by positivity)).trans ?_)
  have e : (2:ℝ)^n * ((((2:ℝ)^κ)^s.choose 2 * (2:ℝ)^(Γ.bits*s)) * (((2:ℝ)^κ)^s)^(n-s)) =
      (2:ℝ)^((n:ℝ) + κ*((s.choose 2 + s*(n-s) : ℕ):ℝ) + Γ.bits*s) := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_mul two_pos.le κ, Real.rpow_natCast]
    ring
  rw [e]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 : n + s ≤ 2*(n*s) := by nlinarith
  have h2 : s.choose 2 + s*(n-s) ≤ 2*(n*s) := by
    have a1 : s.choose 2 ≤ s*s := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left s (Nat.sub_le s 1))
    have a2 : s*(n-s) ≤ s*n := Nat.mul_le_mul_left s (Nat.sub_le n s)
    have a3 : s*s ≤ s*n := Nat.mul_le_mul_left s hsn
    nlinarith
  have h1' : ((n+s : ℕ):ℝ) ≤ 2*((n:ℝ)*s) := by exact_mod_cast h1
  have h2' : ((s.choose 2 + s*(n-s) : ℕ):ℝ) ≤ 2*((n:ℝ)*s) := by exact_mod_cast h2
  have h3 := mul_le_mul_of_nonneg_left h2' κ0
  have h4 : (s:ℝ) ≤ n*s := by exact_mod_cast Nat.le_mul_of_pos_left s (hs.trans hsn)
  have h5 := mul_le_mul_of_nonneg_left h4 Γ.bits_nonneg
  push_cast at h1'
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  linarith


end FiniteMath.SymmGrid
