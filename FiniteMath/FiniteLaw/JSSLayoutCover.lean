module

public import FiniteMath.FiniteLaw.JSSLayout
public import FiniteMath.FiniteLaw.JSSLiftLayout
public import FiniteMath.FiniteLaw.JSSTruncationAt

@[expose] public section

/-!
# Returning from one layout to the rectangular matrix law

The covering family is chosen before the entries are sampled. Its proof
produces a graph for a suitable member of the family whenever the dense
event occurs. The weighted union bound therefore involves an ordinary
finite sum, even when the selected graph depends on the sample.
-/

noncomputable section
namespace JSS
open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q J L m n r a b R W k : ℕ} [Fact q.Prime]
variable {w : ι → ℝ} {θ ρ : ℝ}

/-- Uniform control of the mass for each ordering suffices. The two observations
are presented as matrices on the left and as families of rows on the right. -/
theorem dense_layout_union {H : ℕ} (hpos : ∀ i, 0 < w i)
    (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q]) (ρ : ℝ)
    (hL : 0 < L) (hLJ : L ≤ J) (hs : n = r+a+b+b)
    (hw : r+H ≤ W) (hb : H*q^(L*r) ≤ b)
    (hquiet : ∀ V : Fin b → G q L r,
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V)
    {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ E : LiftOrder n r a b,
      hitMass (rowProduct (rowWeight w)) (fixedLayoutEvent w A s E W ρ hLJ) ≤ c) :
    (∑ X : Matrix (Fin m) (Fin n) ι, if DenseResidual W r (X.map A + s) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      ((n:ℝ)+1)^(r+H*q^(L*r)) * c := by
  obtain ⟨S, hS, hcover⟩ := exists_dense_layout_blocks (m := m) w A ρ hL hLJ hs hw hb hquiet
  let event := fun x : Fin m → Fin n → ι ↦ DenseResidual W r ((Matrix.of x).map A + s)
  let events := fun e : ↥S ↦ fixedLayoutEvent w A s e.val W ρ hLJ
  have hμ : ∀ x : Fin m → Fin n → ι, 0 ≤ rowProduct (rowWeight w) x :=
    rowProduct_nonneg (rowProduct_pos hpos)
  have hsubset (x : Fin m → Fin n → ι) (hx : event x) : ∃ e : ↥S, events e x := by
    have heq : (Matrix.of x).map A + s = Matrix.of (fun i ↦ shiftedRow A (s i) (x i)) := by
      ext i j
      exact add_comm _ _
    unfold event at hx
    rw [heq] at hx
    obtain ⟨E, hE', V, hhit, hq⟩ := hcover _ hx
    exact ⟨⟨E, hE'⟩, hx.2.2, V, hhit, hq⟩
  calc
    _ = hitMass (rowProduct (rowWeight w)) event := by
      rw [hitMass]
      symm
      refine Fintype.sum_equiv Matrix.of _ _ ?_
      intro x
      simp [rowProduct, rowWeight, flag, event, mul_ite]
    _ ≤ hitMass (rowProduct (rowWeight w)) (fun x ↦ ∃ e : ↥S, events e x) :=
      hitMass_mono hμ hsubset
    _ ≤ ∑ e : ↥S, hitMass (rowProduct (rowWeight w)) (events e) :=
      hitMass_union_le hμ events
    _ ≤ ∑ _ : ↥S, c := sum_le_sum fun e _ ↦ hE e.val
    _ = (S.card : ℝ) * c := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hc

private theorem light_exception_sum_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∑ ℓ ∈ range R, (m : ℝ)^ℓ * u) ≤ R*((m:ℝ)+1)^R*v := by
  calc
    _ ≤ ∑ _ ∈ range R, ((m:ℝ)+1)^R*v := by
      apply sum_le_sum
      intro ℓ hℓ
      have hm : (m:ℝ)^ℓ ≤ ((m:ℝ)+1)^R :=
        (pow_le_pow_left₀ (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one) ℓ).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg m)) (mem_range.mp hℓ).le)
      exact mul_le_mul hm huv hu (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- Bound the matrix event using the witness and truncation inputs at width n.
The light estimate is supplied at this width. The displayed expression is the
input needed by the separate polynomial absorption argument. -/
theorem dense_layout_cover {H₀ H₁ : ℕ} {δ h : ℝ} {A : ι → ℤ_[q]}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (H : TruncationAt w A k r (20*(k+R+1)) L H₀ H₁ δ h θ ρ n)
    (hL : 0 < L) (hRW : R ≤ W+1) (hw : r+H₀ ≤ W)
    (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2*n) (hr : r ≤ k)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlight : (1+θ)^m / (Fintype.card (G q (maxLevel δ h r n) r) : ℝ)^r ≤
        (q:ℝ)^(-(1-2*δ)*h*r*n)) :
    (∑ X : Matrix (Fin m) (Fin n) ι, if DenseResidual W r (X.map A + s) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      ((n:ℝ)+1)^(r+H₀*q^(L*r)) *
        ((m:ℝ)^R * (badCap q k δ h (firstLen δ r n))^R +
         ((maxLevel δ h r n : ℝ)+1) / (q:ℝ)^((k+2)*n) +
         R*((m:ℝ)+1)^R*(q:ℝ)^(-(1-2*δ)*h*r*n)) := by
  refine dense_layout_union hpos A s ρ hL H.hLJ H.hs hw H.hb H.hquiet ?_ ?_
  · have hc : 0 ≤ badCap q k δ h (firstLen δ r n) := by unfold badCap; positivity
    positivity
  intro E
  have hbound := fixed_layout_bound hpos hsum A s E (firstTypical w q δ h)
    (truncatedLaw w q δ h) (hL.trans_le H.hLJ) H.hLJ hRW hn hm hm' hr H.hJr H.hs hθ hθ1
    (H.hbad E) (fun V j ↦ truncated_row_hits hpos hsum A (s j) E V δ h) H.hcases H.hcharged
  refine hbound.trans (add_le_add ?_ (light_exception_sum_le (by positivity) hlight))
  apply le_of_eq
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]

end JSS
