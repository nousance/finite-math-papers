module

public import FiniteMath.FiniteLaw.JSSHeavy
public import FiniteMath.FiniteLaw.JSSLight
public import FiniteMath.FiniteLaw.JSSPrecision
public import FiniteMath.FiniteLaw.JSSRowMass

@[expose] public section

/-!
# The three events at a fixed layout

First count the atypical rows of the original array. On the complementary
event their positions can be listed once. At full light precision retain
all equations, including the exposed ones. At a charged precision discard
the listed equations after projecting the graph.
-/

noncomputable section
namespace JSS
open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q J L m n r a b i : ℕ}

/-- Reducing the precision preserves the identity columns at the pivots. -/
theorem reduce_liftAssemble (h : i ≤ J) (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (j : Fin n) :
    reduce h (liftAssemble E V j) = liftAssemble E (reduceBlocks h V) j := by
  obtain ⟨t, rfl⟩ := E.symm.surjective j
  rcases t with t | t | t | t <;>
    simp only [liftAssemble_pivot, liftAssemble_first, liftAssemble_middle,
      liftAssemble_last, reduce_single, map_one, reduceBlocks]

variable [Fact q.Prime]

theorem rowHits_reduce (h : i ≤ J) (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (y : Fin n → ℤ_[q]) (hy : rowHits E V y) :
    rowHits E (reduceBlocks h V) y := by
  unfold rowHits at hy ⊢
  simpa only [map_sum, map_zero, reduce_nsmul_toZModPow, reduce_liftAssemble]
    using congrArg (reduce h) hy

/-- The part of the dense event carried by this one ordering. -/
def fixedLayoutEvent (w : ι → ℝ) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (W : ℕ) (ρ : ℝ) (hLJ : L ≤ J)
    (x : Fin m → Fin n → ι) : Prop :=
  NoShortRight W ((Matrix.of fun j ↦ shiftedRow A (s j) (x j)).map PadicInt.toZMod)ᵀ ∧
  ∃ V : Smooth.Blocks (G q J r) a b,
    (∀ j, rowHits E V (shiftedRow A (s j) (x j))) ∧ Quiet w A ρ (reduceBlocks hLJ V).2.1

/-- At least R atypical rows, independent of any choice of graph. -/
def layoutAtypical (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) (R : ℕ)
    (x : Fin m → Fin n → ι) : Prop :=
  ∃ e : Fin R ↪ Fin m, ∀ j, ¬ rowTypical E T (x (e j))

def layoutCharged (w : ι → ℝ) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (θ ρ : ℝ) (L R i : ℕ) (x : Fin m → Fin n → ι) : Prop :=
  ∃ ℓ < R, ∃ e : Fin ℓ ↪ Fin m, ∃ v : Smooth.Blocks (G q i r) a b,
    Charged w A μ θ ρ L v ∧ ∀ j, j ∉ Set.range e →
      rowTypical E T (x j) ∧ rowHits E v (shiftedRow A (s j) (x j))

def layoutLight (w : ι → ℝ) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (θ : ℝ) (W R J : ℕ) (x : Fin m → Fin n → ι) : Prop :=
  ∃ ℓ < R, ∃ e : Fin ℓ ↪ Fin m, fullLightEvent A s E e T
    (fun V : Smooth.Blocks (G q J r) a b ↦
      peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r)) W x

/-- A data-dependent choice of graph still implies this ordinary finite union. -/
theorem fixed_layout_cases (w : ι → ℝ) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (θ ρ : ℝ) (W R : ℕ) (hLJ : L ≤ J)
    (hcases : ∀ V : Smooth.Blocks (G q J r) a b, Quiet w A ρ (reduceBlocks hLJ V).2.1 →
      peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
        ∃ i : Fin (J+1), Charged w A μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V))
    (x : Fin m → Fin n → ι) (hx : fixedLayoutEvent w A s E W ρ hLJ x) :
    (layoutAtypical E T R x ∨ ∃ i : Fin (J+1), layoutCharged w A s E T μ θ ρ L R i x) ∨
       layoutLight w A s E T μ θ W R J x := by
  obtain ⟨hshort, V, hhit, hquiet⟩ := hx
  rcases split_atypical_rows (fun j ↦ ¬ rowTypical E T (x j)) R with h | ⟨ℓ, hℓ, e, he⟩
  · exact Or.inl (Or.inl h)
  have hgood (j : Fin m) (hj : j ∉ Set.range e) : rowTypical E T (x j) :=
    by_contra fun h ↦ hj ((he j).mp h)
  rcases hcases V hquiet with hlight | ⟨i, hi⟩
  · exact Or.inr ⟨ℓ, hℓ, e, hshort, V, hlight, hhit, hgood⟩
  · exact Or.inl (Or.inr ⟨i, ℓ, hℓ, e, _, hi, fun j hj ↦
      ⟨hgood j hj, rowHits_reduce _ E V _ (hhit j)⟩⟩)

end JSS
