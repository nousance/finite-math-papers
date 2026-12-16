module

public import FiniteMath.FiniteLaw.JSSLayoutCases
public import FiniteMath.FiniteLaw.JSSHeavyCost

@[expose] public section

/-!
# Weighted mass of one fixed layout

The atypical-row event is paid once, before summing over precisions.
For a full light graph, every exceptional row must still annihilate the graph.
Those equations are used by the exposed-row estimate in JSSLight.
-/

noncomputable section
namespace JSS
open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q J L m n r a b R W k : ℕ} [Fact q.Prime]
variable {w : ι → ℝ} {θ ρ p σ : ℝ}

/-- Assign a separate cost to the charged event at each precision. -/
theorem fixed_layout_of_charged (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q]) (E : LiftOrder n r a b)
    (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (hJ : 0 < J) (hLJ : L ≤ J) (hRW : R ≤ W + 1)
    (hn : r + (a + 2*b) ≤ m) (hθ : 0 ≤ θ)
    (hbad : hitMass (rowWeight w) (fun x ↦ ¬ rowTypical E T x) ≤ p)
    (hrow : ∀ (V : Smooth.Blocks (G q J r) a b) (j : Fin m),
      hitMass (rowWeight w) (fun x ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A (s j) x)) ≤
        peakMass w A μ V)
    (hcases : ∀ V : Smooth.Blocks (G q J r) a b, Quiet w A ρ (reduceBlocks hLJ V).2.1 →
      peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
        ∃ i : Fin (J+1), Charged w A μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V))
    (C : Fin (J+1) → ℝ)
    (hC : ∀ i : Fin (J+1), hitMass (rowProduct (rowWeight w))
      (layoutCharged w A s E T μ θ ρ L R i) ≤ C i) :
    hitMass (rowProduct (rowWeight w)) (fixedLayoutEvent w A s E W ρ hLJ) ≤
      (m : ℝ)^R * p^R + (∑ i, C i) +
      ∑ ℓ ∈ range R, (m : ℝ)^ℓ * ((1+θ)^m / (Fintype.card (G q J r) : ℝ)^r) := by
  have hposRow : ∀ x : Fin n → ι, 0 < rowWeight w x := rowProduct_pos hpos
  have hsumRow : ∑ x : Fin n → ι, rowWeight w x = 1 := rowProduct_sum hsum
  have hnonneg : ∀ x : Fin m → Fin n → ι, 0 ≤ rowProduct (rowWeight w) x :=
    rowProduct_nonneg hposRow
  have hp := (hitMass_nonneg (fun x ↦ (hposRow x).le) _).trans hbad
  have hA : hitMass (rowProduct (rowWeight w)) (layoutAtypical (m := m) E T R) ≤
      (m : ℝ)^R * p^R :=
    hitMass_atypical_rows R hposRow hsumRow hp
      (fun (_ : Fin m) x ↦ ¬ rowTypical E T x) (fun _ ↦ hbad)
  have hB : hitMass (rowProduct (rowWeight w))
      (fun x ↦ ∃ i : Fin (J+1), layoutCharged w A s E T μ θ ρ L R i x) ≤ ∑ i, C i :=
    (hitMass_union_le hnonneg
      (fun i : Fin (J+1) ↦ layoutCharged w A s E T μ θ ρ L R i)).trans
        (sum_le_sum fun i _ ↦ hC i)
  let Light := fun V : Smooth.Blocks (G q J r) a b ↦
    peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r)
  have hD : hitMass (rowProduct (rowWeight w)) (layoutLight w A s E T μ θ W R J) ≤
      ∑ ℓ ∈ range R, (m : ℝ)^ℓ * ((1+θ)^m / (Fintype.card (G q J r) : ℝ)^r) := by
    apply hitMass_exception_union R hnonneg
      (fun ℓ (e : Fin ℓ ↪ Fin m) ↦ fullLightEvent A s E e T Light W)
      (fun _ ↦ (1+θ)^m / (Fintype.card (G q J r) : ℝ)^r) (fun _ _ ↦ by positivity)
    intro ℓ hℓ e
    exact full_light_bound hpos hsum hJ A s E e (by omega) T Light
      (le_add_of_nonneg_right hθ) hn (fun V hv j ↦ (hrow V j).trans hv)
  refine (hitMass_mono hnonneg (fixed_layout_cases w A s E T μ θ ρ W R hLJ hcases)).trans ?_
  refine (hitMass_or_le hnonneg _ _).trans (add_le_add ?_ hD)
  exact (hitMass_or_le hnonneg _ _).trans (add_le_add hA hB)

/-- The unsimplified union cost, allowing an arbitrary charged-graph fraction. -/
theorem fixed_layout_sum (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q]) (E : LiftOrder n r a b)
    (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (hJ : 0 < J) (hLJ : L ≤ J) (hRW : R ≤ W + 1)
    (hn : r + (a+2*b) ≤ m) (hθ : 0 ≤ θ)
    (hbad : hitMass (rowWeight w) (fun x ↦ ¬ rowTypical E T x) ≤ p)
    (hrow : ∀ {i : ℕ} (V : Smooth.Blocks (G q i r) a b) (j : Fin m),
      hitMass (rowWeight w) (fun x ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A (s j) x)) ≤
        peakMass w A μ V)
    (hcases : ∀ V : Smooth.Blocks (G q J r) a b, Quiet w A ρ (reduceBlocks hLJ V).2.1 →
      peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
        ∃ i : Fin (J+1), Charged w A μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V))
    (hcharged : ∀ i ≤ J, pr (Charged w A μ θ ρ L : Smooth.Blocks (G q i r) a b → Prop) ≤ σ) :
    hitMass (rowProduct (rowWeight w)) (fixedLayoutEvent w A s E W ρ hLJ) ≤
      (m : ℝ)^R * p^R +
      (∑ i : Fin (J+1), ∑ ℓ ∈ range R, (m : ℝ)^ℓ *
        ((Fintype.card (Smooth.Blocks (G q i r) a b) : ℝ) * σ *
          ((q : ℝ)^r * (1+θ) / Fintype.card (G q i r))^(m-ℓ))) +
      ∑ ℓ ∈ range R, (m : ℝ)^ℓ * ((1+θ)^m / (Fintype.card (G q J r) : ℝ)^r) := by
  refine fixed_layout_of_charged hpos hsum A s E T μ hJ hLJ hRW hn hθ hbad hrow hcases _ ?_
  intro i
  exact heavy_union R (wRow := rowWeight (n := n) w) (rowProduct_pos hpos) (rowProduct_sum hsum)
    (u := (q : ℝ)^r * (1+θ) / Fintype.card (G q i r)) (by positivity)
    (Charged w A μ θ ρ L : Smooth.Blocks (G q i r) a b → Prop)
    (fun j x V ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A (s j) x))
    (hcharged i (Nat.le_of_lt_succ i.isLt)) (fun V hv j ↦ (hrow V j).trans hv.2)

/-- After cancellation each charged level costs at most q^(-(k+2)n). -/
theorem fixed_layout_bound (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q]) (E : LiftOrder n r a b)
    (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (hJ : 0 < J) (hLJ : L ≤ J) (hRW : R ≤ W + 1)
    (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2*n) (hr : r ≤ k)
    (hJr : J*r ≤ n) (hs : n = r+a+b+b) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hbad : hitMass (rowWeight w) (fun x ↦ ¬ rowTypical E T x) ≤ p)
    (hrow : ∀ {i : ℕ} (V : Smooth.Blocks (G q i r) a b) (j : Fin m),
      hitMass (rowWeight w) (fun x ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A (s j) x)) ≤
        peakMass w A μ V)
    (hcases : ∀ V : Smooth.Blocks (G q J r) a b, Quiet w A ρ (reduceBlocks hLJ V).2.1 →
      peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
        ∃ i : Fin (J+1), Charged w A μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V))
    (hcharged : ∀ i ≤ J,
      pr (Charged w A μ θ ρ L : Smooth.Blocks (G q i r) a b → Prop) ≤
        2 / (q : ℝ) ^ (20 * (k+R+1) * n)) :
    hitMass (rowProduct (rowWeight w)) (fixedLayoutEvent w A s E W ρ hLJ) ≤
      (m : ℝ)^R * p^R + ((J+1 : ℕ) : ℝ) * (1 / (q : ℝ)^((k+2)*n)) +
      ∑ ℓ ∈ range R, (m : ℝ)^ℓ * ((1+θ)^m / (Fintype.card (G q J r) : ℝ)^r) := by
  let C := fun _ : Fin (J+1) ↦ 1 / (q : ℝ)^((k+2)*n)
  have hC (i : Fin (J+1)) :
      hitMass (rowProduct (rowWeight w)) (layoutCharged w A s E T μ θ ρ L R i) ≤ C i := by
    have hir : (i : ℕ) * r ≤ n :=
      (Nat.mul_le_mul_right r (Nat.le_of_lt_succ i.isLt)).trans hJr
    exact heavy_blocks R hn hm hm' hr hir (by omega : a + 2*b = n - r) hθ hθ1
      (wRow := rowWeight (n := n) w) (rowProduct_pos hpos) (rowProduct_sum hsum)
      (Charged w A μ θ ρ L : Smooth.Blocks (G q i r) a b → Prop)
      (fun j x V ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A (s j) x))
      (hcharged i (Nat.le_of_lt_succ i.isLt)) (fun V hv j ↦ (hrow V j).trans hv.2)
  have h := fixed_layout_of_charged hpos hsum A s E T μ hJ hLJ hRW
    (by omega) hθ.le hbad hrow hcases C hC
  simpa only [C, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

end JSS
