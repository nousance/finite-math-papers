module

public import FiniteMath.FiniteLaw.JSSPeak
public import FiniteMath.FiniteLaw.JSSRare

@[expose] public section

/-!
# The first obstruction along a chain of precisions

At any quiet and light level we may try the next precision. The peak
mass cannot increase. Either the next graph is still quiet and light,
it exhibits a capped crossing, or its predecessor has a projected
witness. The first L levels are quiet by restriction.
-/

noncomputable section
namespace JSS
open Finset
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι]
variable {q J i m b r L : ℕ} [Fact q.Prime]
variable {w : ι → ℝ} {a : ι → ℤ_[q]} {μ : (Fin m → ι) → ℝ} {θ ρ : ℝ}

/-- Both exceptional graph classes share the same cap on the peak mass. -/
def Charged (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (θ ρ : ℝ) (L : ℕ) (V : Smooth.Blocks (G q i r) m b) : Prop :=
  (blockExcess w a μ θ ρ V ∨ Rare L V.2.1) ∧
    peakMass w a μ V ≤ (q:ℝ)^r * (1+θ) / Fintype.card (G q i r)

theorem charged_pr {σ τ : ℝ}
    (he : pr (blockExcess w a μ θ ρ : Smooth.Blocks (G q i r) m b → Prop) ≤ σ)
    (hr : pr (fun V : Smooth.Blocks (G q i r) m b => Rare L V.2.1) ≤ τ) :
    pr (Charged w a μ θ ρ L : Smooth.Blocks (G q i r) m b → Prop) ≤ σ + τ := by
  refine le_trans ?_ (add_le_add he hr)
  rw [pr, pr, pr, ← expect_add_distrib]
  refine expect_le_expect fun V _ => ?_
  by_cases hv : Charged w a μ θ ρ L V
  · rw [flag, ite_eq_left hv]
    rcases hv.1 with h | h
    · rw [flag, ite_eq_left h]
      exact le_add_of_nonneg_right (Smooth.flag_nonneg _)
    · rw [show flag (Rare L V.2.1) = 1 by simp [flag, h]]
      exact le_add_of_nonneg_left (Smooth.flag_nonneg _)
  · rw [flag, ite_eq_right hv]
    exact add_nonneg (Smooth.flag_nonneg _) (Smooth.flag_nonneg _)

private theorem cap_next (hw : ∀ x, 0 ≤ w x) (hμ : ∀ x, 0 ≤ μ x)
    (V : Smooth.Blocks (G q (i+1) r) m b)
    (hl : (Fintype.card (G q i r) : ℝ) *
      peakMass w a μ (reduceBlocks (Nat.le_succ i) V) ≤ 1+θ) :
    peakMass w a μ V ≤ (q:ℝ)^r * (1+θ) / Fintype.card (G q (i+1) r) := by
  have he : (Fintype.card (G q (i+1) r) : ℝ) =
      (q:ℝ)^r * Fintype.card (G q i r) := by
    rw [card_G, card_G, Nat.cast_pow, Nat.cast_pow, Nat.succ_mul, pow_add, mul_comm]
  rw [le_div_iff₀' (by positivity), he, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (peakMass_reduce (Nat.le_succ i) hw hμ a V) (Nat.cast_nonneg _)).trans hl) (by positivity)

private theorem cap_here {p : ℝ} (hθ : 0 ≤ θ)
    (hp : (Fintype.card (G q i r) : ℝ) * p ≤ 1+θ) :
    p ≤ (q:ℝ)^r * (1+θ) / Fintype.card (G q i r) := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_le
  rw [le_div_iff₀' (by positivity)]
  exact hp.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq))

theorem precision_cases (hLJ : L ≤ J) (hθ : 0 ≤ θ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x ≤ 1)
    (hstep : ∀ {i : ℕ} (M : Fin b → G q (i+1) r), L ≤ i →
      Quiet w a ρ (fun t => reduce (Nat.le_succ i) (M t)) →
      ¬Quiet w a ρ M → Rare L (fun t => reduce (Nat.le_succ i) (M t)))
    (V : Smooth.Blocks (G q J r) m b) (hq : Quiet w a ρ (reduceBlocks hLJ V).2.1) :
    peakMass w a μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
      ∃ i : Fin (J+1), Charged w a μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V) := by
  let bad := ∃ i : Fin (J+1), Charged w a μ θ ρ L
    (reduceBlocks (Nat.le_of_lt_succ i.isLt) V)
  have initial (i : ℕ) (h : i ≤ L) :
      Quiet w a ρ (reduceBlocks (h.trans hLJ) V).2.1 := by
    have h' := hq.restrict h
    change Quiet w a ρ (reduceBlocks h (reduceBlocks hLJ V)).2.1 at h'
    rwa [reduceBlocks_comp] at h'
  have claim (i : ℕ) (hi : i ≤ J) :
      (Quiet w a ρ (reduceBlocks hi V).2.1 ∧ (Fintype.card (G q i r) : ℝ) *
        peakMass w a μ (reduceBlocks hi V) ≤ 1+θ) ∨ bad := by
    induction i with
    | zero =>
      left
      refine ⟨initial 0 (Nat.zero_le _), ?_⟩
      rw [card_G, zero_mul, pow_zero, Nat.cast_one, one_mul]
      exact (peakMass_le_one hw hsum hμ hmass a _).trans (le_add_of_nonneg_right hθ)
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      rcases ih hi' with ⟨hquiet, hcap⟩ | hbad
      · let Y := reduceBlocks hi V
        by_cases hnew : Quiet w a ρ Y.2.1
        · rcases le_or_gt ((Fintype.card (G q (i+1) r) : ℝ) * peakMass w a μ Y) (1+θ)
            with h | h
          · exact Or.inl ⟨hnew, h⟩
          · right
            refine ⟨⟨i+1, Nat.lt_succ_of_le hi⟩,
              Or.inl (blockExcess_iff_peakMass.mpr ⟨hnew, h⟩), cap_next hw hμ Y ?_⟩
            unfold Y
            rwa [reduceBlocks_comp]
        · have hLi : L ≤ i := le_of_not_gt fun h => hnew (initial (i+1) h)
          have hprev : Quiet w a ρ (reduceBlocks (Nat.le_succ i) Y).2.1 := by
            unfold Y
            rwa [reduceBlocks_comp]
          have hrare : Rare L (reduceBlocks (Nat.le_succ i) Y).2.1 :=
            hstep Y.2.1 hLi hprev hnew
          unfold Y at hrare
          rw [reduceBlocks_comp] at hrare
          exact Or.inr ⟨⟨i, Nat.lt_succ_of_le hi'⟩, Or.inr hrare, cap_here hθ hcap⟩
      · exact Or.inr hbad
  rcases claim J le_rfl with ⟨_, h⟩ | h
  · left
    rw [reduceBlocks_self] at h
    exact (le_div_iff₀' (by positivity)).mpr h
  · exact Or.inr h

theorem exists_precision_cases [Nontrivial ι] (w : ι → ℝ) (a : ι → ℤ_[q])
    (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x))) (hL : 0 < L)
    (hρ : 0 < ρ) :
    ∃ H : ℕ, ∀ {J r m b : ℕ} {θ : ℝ} {μ : (Fin m → ι) → ℝ},
      ∀ (hLJ : L ≤ J), 2 * H ≤ b → 0 ≤ θ → (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 →
      ∀ V : Smooth.Blocks (G q J r) m b, Quiet w a ρ (reduceBlocks hLJ V).2.1 →
      peakMass w a μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
        ∃ i : Fin (J+1), Charged w a μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V) := by
  obtain ⟨H, hH⟩ := exists_projection_cutoff w a hpos hsum ha hL hρ
  refine ⟨H, ?_⟩
  intro J r m b θ μ hLJ hb hθ hμ hmass
  exact precision_cases hLJ hθ (fun x => (hpos x).le) hsum hμ hmass
    (fun M hi => hH M hi hb)

end JSS
