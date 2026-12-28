module

public import FiniteMath.FiniteLaw.JSSShannonResidualRate
public import FiniteMath.FiniteLaw.JSSExtremizerTerminal
public import FiniteMath.FiniteLaw.JSSMultiplicityForcing
public import FiniteMath.FiniteLaw.JSSSpecializeMultiplicative

@[expose] public section

/-!
# Exponentially small complement of the dominant mechanisms

For a nonuniform positive finite law in a characteristic-zero field, every
rank-deficient matrix outside the explicit zero-row, proportional-row and
transposed events has probability exponentially smaller than the sharp
corank base. The subspace, entropy and specialization inputs are all theorems.
-/

noncomputable section
namespace JSS.Shannon
open Finset Filter Matrix JSS.Sparse JSS.Shannon.Residual
open scoped Classical

variable {ι : Type} [Fintype ι] [Nontrivial ι]
    {F : Type*} [Field F] [Algebra ℚ F]

/-- Outside the explicit dominant events, the corank-k probability has a
strictly smaller exponential base. The event uses scalar symmetries of the
original law, not symmetries introduced by reduction modulo a prime. -/
theorem off_dominant_exponential (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧
      T < max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)) ∧
      ∀ᶠ n : ℕ in atTop,
        (∑ X : Matrix (Fin n) (Fin n) ι,
          if (X.map a).rank + k ≤ n ∧
            ¬Multiplicity.dominant {t | Multipliers.IsLawMultiplier w a t} k (X.map a)
          then ∏ i, ∏ j, w (X i j) else 0) ≤ T^n := by
  obtain ⟨q, hq, _, A, heq, hz, _, hprod, hrank⟩ :=
    exists_specialization_multiplicative a 0
  have : Fact q.Prime := hq
  let b : ι → ZMod q := fun i => PadicInt.toZMod (A i)
  have hb : Function.Injective b := fun i j hij => ha ((heq i j).mp hij)
  let z := ∑ i, if a i = 0 then w i else 0
  have hz0 : 0 ≤ z := sum_nonneg fun i _ =>
    ite_nonneg (hpos i).le le_rfl
  have hzsum : (∑ i, if b i = 0 then w i else 0) = z := by
    dsimp [b, z]
    simp only [hz]
  obtain ⟨β, hβ, hβpow, hzβ, hmβ, hβH⟩ :=
    RateGap.exists_root_entropy_gap hz0 hpos hsum hnu hk
  have hp : SpaceBound w b β k := by
    intro I _ _ S d hdim hdk
    exact sparse_subspace_le hpos hsum hb hk hβ.le hmβ (hzsum.trans_le hzβ) S hdim hdk
  let Good := Extremizer.geometricExceptional (symbolMass w b) k
  obtain ⟨τ, hτ, hτM, hgap⟩ := Extremizer.alphabet_terminal_gap hpos hsum hb hnu hk
  have hτβ : τ < β^k := by
    rw [hβpow]
    simpa only [RateGap.base, RateGap.collision, hzsum] using hτM
  let D (n : ℕ) (X : Square n ι) :=
    Multiplicity.dominant {t | Multipliers.IsLawMultiplier w a t} k (X.map a)
  have hnz : ∃ i, a i ≠ 0 := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    by_contra! hall
    exact hij (ha ((hall i).trans (hall j).symm))
  have hforce (n : ℕ) : ForcesEvent b Good (D n) := by
    intro R S X hgood hcols
    exact Multiplicity.exceptional_subspace_forces_original w hpos a ha b hb hz
      (fun i j l m h => (hprod i j l m).mp h) hnz R S X hgood hcols
  have hDt (n : ℕ) (X : Square n ι) : D n Xᵀ ↔ D n X := by
    simpa only [D, Matrix.transpose_map] using
      Multiplicity.dominant_transpose {t | Multipliers.IsLawMultiplier w a t} k (X.map a)
  obtain ⟨T, hT, hTβ, hoff⟩ := off_event_exponential (a := A) (Good := Good) (D := D)
    hpos hsum hb hk hβ hβH hp (fun C => ⟨τ, hτ, hτβ, hgap C⟩) hforce hDt
  refine ⟨T, hT, ?_, ?_⟩
  · simpa only [hβpow, RateGap.base, RateGap.collision, z] using hTβ
  · filter_upwards [hoff] with n hn
    have hm : mass w (fun X : Square n ι => (X.map a).rank + k ≤ n ∧ ¬D n X) ≤ T^n := by
      refine (mass_mono hpos (F := fun X : Square n ι =>
        ((X.map A).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n ∧ ¬D n X) ?_).trans hn
      intro X hX
      refine ⟨?_, hX.2⟩
      have hr := (Nat.add_le_add_right (hrank n n X) k).trans hX.1
      simpa only [Matrix.map_map, Function.comp_def] using hr
    simpa only [mass_eq, D] using hm

end JSS.Shannon
