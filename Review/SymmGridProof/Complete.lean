module

public import Review.SymmGridProof.Level
public import Review.SymmWeightProof.Complete

@[expose] public section

/-! # The weight of the completions of a pivot, in batches of columns -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when loss loss_nonneg Regime dens lights costC pow_two
  costC_nonneg family_mass label_mass heavy_dense lossC batchC sum_le_inj sum_cover rankLoss)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K} {n s d q n₀ c₀ : ℕ}
  {β B κ : ℝ}

/-- All systems of grids for the labels. -/
def AllGrids (Γ : Pool K) (κ : ℝ) (u : Fin s → Fin s → Γ.Sym → ℝ) : Prop := ∀ c, IsGrid ((2:ℝ)^κ) (u c)

/-- The weight of the ordered lists of `R` pairwise compatible columns. -/
def compMass (U : Tab Γ s) (R : ℕ) (u : Fin R → Fin s → Γ.Sym → ℝ) : ℝ :=
  ∑ z ∈ (univ : Finset (Fin R → Word Γ s)).filter (fun z => ∀ i j, i < j → Compatible Γ U (z i) (z j)),
    ∏ i, wgt (u i) (z i)

theorem batch_mass (r₀ : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 ≤ κ) (U : Tab Γ s) (t : ℝ) (t0 : 0 ≤ t)
    (hU : ¬ Big Γ (dens β s) (AllGrids Γ κ) t U) (R : ℕ) (hR : R ≤ s) (u : Fin R → Fin s → Γ.Sym → ℝ)
    (hu : ∀ i, IsGrid ((2:ℝ)^κ) (u i)) :
    compMass U R u ≤ (2:ℝ)^(R*(t+1) + batchC β κ s) := by
  have h := r₀.base
  have a1 : (1:ℝ) ≤ (2:ℝ)^κ := Real.one_le_rpow one_le_two κ0
  let u' : Fin s → Fin s → Γ.Sym → ℝ := fun c => if hc : (c:ℕ) < R then u ⟨c, hc⟩ else fun _ => dot Γ.zero
  have hu' : AllGrids Γ κ u' := by
    intro c
    by_cases hc : (c:ℕ) < R
    · simp only [u', hc, dite_true]; exact hu _
    · simp only [u', hc, dite_false]
      exact dot_grid a1 _
  have eu : ∀ i : Fin R, u' (Fin.castLE hR i) = u i := fun i => dif_pos i.2
  have w0 : ∀ q, 0 ≤ labW u' q := fun q => (hu' q.1).wgt_nonneg _
  have lab : ∀ c, mass (labW u') (univ.filter fun a : Fin s × Word Γ s => a.1 = c) ≤ ((2:ℝ)^κ)^s := by
    intro c
    rw [label_mass]
    have := (hu' c).sum_le
    rwa [Fintype.card_fin] at this
  have tot : mass (labW u') univ * dens β s ^ lights β κ s ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h.dens_pos.le _)) (h.lights_small κ0 le_rfl)
    have : mass (labW u') univ = ∑ c, ∑ x, labW u' (c, x) := Fintype.sum_prod_type _
    rw [this]
    calc _ ≤ ∑ _c : Fin s, ((2:ℝ)^κ)^s := sum_le_sum fun c _ => by rw [← label_mass]; exact lab c
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key := family_mass (fun i j : Fin s => i < j) (Equiv.refl (Fin R)) (fun i => Fin.castLE hR i)
    (fun i j hij => hij) (fun a b => Compatible Γ U a.2 b.2) w0 (dens β s) (((2:ℝ)^κ)^s) ((2:ℝ)^t)
    h.dens_pos (one_le_pow₀ a1) (Real.one_le_rpow one_le_two t0) (fun c => by convert lab c)
    (fun c X => by
      by_contra hcon
      push Not at hcon
      refine hU ⟨u', hu', X, c, hcon.le.trans (le_of_eq ?_)⟩
      unfold hvy; congr!) (lights β κ s) tot
    ((univ : Finset (Fin R → Word Γ s)).filter (fun z => ∀ i j, i < j → Compatible Γ U (z i) (z j)))
    (fun x hx c c' hcc => (mem_filter.1 hx).2 c c' hcc)
  have e0 : ∀ z : Fin R → Word Γ s, ∏ i, labW u' (Fin.castLE hR i, z i) = ∏ i, wgt (u i) (z i) :=
    fun z => prod_congr rfl fun i _ => by simp only [labW, eu]
  simp only [e0] at key
  refine key.trans ?_
  have pw : ∀ (x : ℝ) (n : ℕ), ((2:ℝ)^x)^n = (2:ℝ)^(x*n) := fun x n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  rw [pw, pw, pw, ← Real.rpow_natCast 2 R, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have ll := h.lights_le κ0
  have : κ*s*lights β κ s ≤ batchC β κ s := by
    unfold batchC
    calc κ*s*lights β κ s ≤ κ*s*((4*(κ+1)/β+1)*(s/scaleT s)) := by gcongr
      _ = _ := by ring
  linarith

theorem comp_split (U : Tab Γ s) (R R' : ℕ) (u : Fin (R+R') → Fin s → Γ.Sym → ℝ)
    (hu : ∀ i, IsGrid ((2:ℝ)^κ) (u i)) :
    compMass U (R+R') u ≤ compMass U R (fun i => u (Fin.castAdd R' i)) *
      compMass U R' (fun i => u (Fin.natAdd R i)) := by
  unfold compMass
  rw [sum_mul_sum, ← sum_product']
  refine sum_le_inj _ _ (fun z => (fun i => z (Fin.castAdd R' i), fun i => z (Fin.natAdd R i))) ?_ ?_ _ _
    (fun y => mul_nonneg (Finset.prod_nonneg fun i _ => (hu _).wgt_nonneg _)
      (Finset.prod_nonneg fun i _ => (hu _).wgt_nonneg _)) ?_
  · intro z hz
    have hz := (mem_filter.1 hz).2
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun i j hij => hz _ _ hij⟩,
      mem_filter.2 ⟨mem_univ _, fun i j hij => hz _ _ (by
        rw [Fin.lt_def]; simp only [Fin.val_natAdd]; exact Nat.add_lt_add_left hij R)⟩⟩
  · intro z _ z' _ e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    funext i
    refine Fin.addCases (fun i => congrFun e1 i) (fun i => congrFun e2 i) i
  · intro z _
    rw [Fin.prod_univ_add]

/-- All columns: batches of at most `s`, with no test between batches. -/
theorem comp_mass (r₀ : Reg b Γ β B n₀ c₀ q s) (κ0 : 0 ≤ κ) (U : Tab Γ s) (t : ℝ) (t0 : 0 ≤ t)
    (hU : ¬ Big Γ (dens β s) (AllGrids Γ κ) t U) : ∀ (R : ℕ) (u : Fin R → Fin s → Γ.Sym → ℝ)
    (_ : ∀ i, IsGrid ((2:ℝ)^κ) (u i)),
    compMass U R u ≤ (2:ℝ)^(R*(t+1) + ((R:ℝ)/s+1)*batchC β κ s) := by
  have h := r₀.base
  have b0 : 0 ≤ batchC β κ s := by
    have := h.β0; have := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
    unfold batchC; positivity
  have s0 : (0:ℝ) < s := by linarith [h.sR]
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    intro u hu
    rcases le_or_gt R s with hR | hR
    · refine (batch_mass r₀ κ0 U t t0 hU R hR u hu).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have : 0 ≤ (R:ℝ)/s*batchC β κ s := by positivity
      linarith
    · obtain ⟨R', rfl⟩ : ∃ R', R = s + R' := ⟨R-s, by omega⟩
      have h1 := batch_mass r₀ κ0 U t t0 hU s le_rfl (fun i => u (Fin.castAdd R' i)) (fun i => hu _)
      have h2 := ih R' (by have := h.hs; omega) (fun i => u (Fin.natAdd s i)) (fun i => hu _)
      have n2 : 0 ≤ compMass U R' (fun i => u (Fin.natAdd s i)) :=
        sum_nonneg fun z _ => Finset.prod_nonneg fun i _ => (hu _).wgt_nonneg _
      refine (comp_split U s R' u hu).trans ((mul_le_mul h1 h2 n2 (by positivity)).trans (le_of_eq ?_))
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast; field_simp; ring


end FiniteMath.SymmGrid
