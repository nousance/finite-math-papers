module

public import FiniteMath.Corank.Events

@[expose] public section

/-!
# Exhausting the two graph events

Select a maximal subgroup on which all nonzero middle coefficients
are small. If the row probability crosses the threshold the heavy
event already holds. Otherwise every missing direction supplies one
of the simultaneous doubled witnesses required in the light event.
-/
noncomputable section
namespace Regime
open GraphLaw Finset
open scoped DyadicDual
variable {n k : ℕ} {δ τ : ℝ} (p : Regime n k δ τ) (E : p.Layout)

/-- Forbidden frequencies for the chosen lift in a fixed ordering. -/
def forbidden (V : p.Lifted) : Set p.Host :=
  {z | z ≠ 0 ∧ 1 / (2:ℝ) ^ p.r < ∏ i, Grid.b (p.middle E V z i)}

lemma quiet_of_avoids (V : p.Lifted) (P : AddSubgroup p.Host)
    (hs : Witness.Avoids (p.forbidden E V) P) :
    quiet (restricted E V P) (1 / 2 ^ p.r) := by
  intro z hz
  exact le_of_not_gt fun h => hs z.val z.property ⟨fun he => hz (Subtype.ext he), h⟩

lemma compatible_witness {V : p.Lifted} {P : AddSubgroup p.Host}
    {I : Type} [Fintype I] (w : I → p.Host) (z : I → P)
    (hw : ∀ i, w i ∈ p.forbidden E V) (hz : ∀ i, 2 • w i = (z i).val)
    (hgrid : Witness.Prescribes (ZMod (2 ^ p.L)) z) :
    ∃ z' : Fin (Fintype.card I) → P, Witness.Prescribes (ZMod (2 ^ p.L)) z' ∧
      GridCount.compatible Grid.u z' p.r (restricted E V P).2.1 := by
  let e := Fintype.equivFin I
  refine ⟨z ∘ e.symm, ?_, ?_⟩
  · intro c
    obtain ⟨v, hv⟩ := hgrid (c ∘ e)
    refine ⟨v, fun i => ?_⟩
    simp only [Function.comp_apply, hv, Equiv.apply_symm_apply]
  · apply GridCount.compatible_of_double _ (fun i => p.middle E V (w (e.symm i)))
      (fun i => (hw (e.symm i)).2.le)
    intro i j
    change V (z (e.symm i)).val _ = (2 : ℕ) • V (w (e.symm i)) _
    rw [← hz, map_nsmul, Pi.smul_apply]

theorem dichotomy (W : SignRank.Square n) (h : p.eligible E W) :
    p.heavy E W ∨ p.light E W := by
  obtain ⟨V, hI, hW, hsmall⟩ := h
  have safe : ∀ z, (2 ^ p.L : ℕ) • z = 0 → z ∉ p.forbidden E V :=
    fun z h0 hz => not_lt.mpr (hsmall z hz.1 h0) hz.2
  obtain ⟨P, r, e, _, hmax, hr, _, w, z, hw, hz, _, hgrid⟩ :=
    Witness.maximal_grid p.hL p.hJ safe
  let v := restricted E V P
  have ann : annihilates (output E P v) W :=
    (annihilates_restricted E V P hI W).mpr fun x _ => hW x
  rcases lt_or_ge (1 + δ/2) (Nat.card P * π (output E P v)) with hgt | hle
  · exact Or.inl ⟨P, v, p.quiet_of_avoids E V P hmax.1, hgt, ann⟩
  · let b := Fintype.card {i // r i < p.J}
    have hb : b ≤ k := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_le_of_injective (fun i : {i // r i < p.J} => i.val) Subtype.val_injective)
    exact Or.inr ⟨b, hb, P, ⟨r, fun i => (hr i).2, rfl, ⟨e⟩⟩, v,
      p.compatible_witness E w z hw hz hgrid, hle, ann⟩

lemma union_le {P Q R : SignRank.Square n → Prop} (h : ∀ W, P W → Q W ∨ R W) :
    Sparse.prob P ≤ Sparse.prob Q + Sparse.prob R := by
  simp only [prob_eq_pr, Smooth.pr, ← Finset.expect_add_distrib]
  apply expect_le_expect
  intro W _
  by_cases hp : P W
  · rcases h W hp with hq | hr
    · exact le_add_of_le_of_nonneg (Smooth.flag_mono fun _ => hq) (Smooth.flag_nonneg _)
    · exact le_add_of_nonneg_of_le (Smooth.flag_nonneg _) (Smooth.flag_mono fun _ => hr)
  · simpa only [Smooth.flag, ite_eq_right hp] using
      add_nonneg (Smooth.flag_nonneg (Q W)) (Smooth.flag_nonneg (R W))

theorem fixed_of_cases (hheavy : Sparse.prob (p.heavy E) ≤ p.cost)
    (hlight : Sparse.prob (p.light E) ≤ p.cost) :
    Sparse.prob (p.eligible E) ≤ p.fixed := by
  refine (union_le (p.dichotomy E)).trans ((add_le_add hheavy hlight).trans_eq ?_)
  unfold fixed cost
  ring

end Regime
