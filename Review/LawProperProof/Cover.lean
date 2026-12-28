module

public import FiniteMath.FiniteLaw.JSSLayoutCover
public import FiniteMath.FiniteLaw.Moving.Dense

/-! A tall rectangle keeps every row in the exponent. The cutoffs for short
relations are chosen separately for the two kernels. A cutoff of zero for the
left kernel imposes nothing. -/

@[expose] public section
noncomputable section
namespace JSS.Proper

open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q J L m n r a b R V W k : ℕ} [Fact q.Prime]
variable {w : ι → ℝ} {θ ρ p : ℝ}

/-- Rank at most `n-r`, no nonzero right kernel vector of weight at most `W` and
no nonzero left kernel vector of weight at most `V`, both modulo the prime. -/
def Sided (V W r : ℕ) (X : Matrix (Fin m) (Fin n) ℤ_[q]) : Prop :=
  (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + r ≤ n ∧
  NoShortRight W (X.map PadicInt.toZMod) ∧
  NoShortRight V (X.map PadicInt.toZMod)ᵀ

theorem noShort_zero {I K : Type} [Fintype K] (A : Matrix I K (ZMod q)) : NoShortRight 0 A := by
  intro x hx _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem layout_blocks {H : ℕ} (w : ι → ℝ) (A : ι → ℤ_[q]) (ρ : ℝ)
    (hL : 0 < L) (hLJ : L ≤ J) (hs : n = r + a + b + b)
    (hw : r + H ≤ W) (hb : H * q ^ (L*r) ≤ b)
    (hquiet : ∀ V : Fin b → G q L r,
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V) :
    ∃ S : Finset (LiftOrder n r a b), S.card ≤ (n+1)^(r+H*q^(L*r)) ∧
      ∀ X : Matrix (Fin m) (Fin n) ℤ_[q], Sided V W r X →
        ∃ E ∈ S, ∃ V : Smooth.Blocks (G q J r) a b,
          (∀ i, ∑ j, (PadicInt.toZModPow J (X i j)).val • liftAssemble E V j = 0) ∧
          Quiet w A ρ (fun t => reduce hLJ (V.2.1 t)) := by
  obtain ⟨S, hS, hcover⟩ := lift_order_cover hs hb
  refine ⟨S, hS, ?_⟩
  intro X hx
  obtain ⟨I, V, hI, hV⟩ := padic_full_lift X hx.1 J
  let hits (χ : AddChar (G q L r) ℂ) (j : Fin n) := χ (reduce hLJ (V j)) ≠ 1
  obtain ⟨T, hT, ht, hhit⟩ := lift_hit_set I hits hw
    (nonzero_character_columns X hx.2.1 I V hI hV hL hLJ)
  rw [AddChar.card_eq, card_G] at ht
  obtain ⟨E, he, hp, hm⟩ := hcover I T hT ht
  have hp' : ∀ i, V (E.symm (.inl i)) = Pi.single i 1 := fun i => by rw [hp, hI]
  refine ⟨E, he, liftBlocks E V, ?_, hquiet _ ?_⟩
  · rw [liftAssemble_liftBlocks E V hp']
    exact hV
  intro χ hχ
  let pos (t : Fin b) := E.symm (.inr (.inr (.inl t)))
  apply (hhit χ hχ).trans
  apply le_trans _ (card_image_le (f := pos))
  apply card_le_card
  intro j hj
  obtain ⟨hjT, hh⟩ := mem_filter.mp hj
  obtain ⟨t, ht⟩ := hm j hjT
  exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by
    subst ht
    exact hh⟩, ht⟩

theorem layout_union {H : ℕ} (hpos : ∀ i, 0 < w i)
    (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q]) (ρ : ℝ)
    (hL : 0 < L) (hLJ : L ≤ J) (hs : n = r+a+b+b)
    (hw : r+H ≤ W) (hb : H*q^(L*r) ≤ b)
    (hquiet : ∀ V : Fin b → G q L r,
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) → Quiet w A ρ V)
    {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ E : LiftOrder n r a b,
      hitMass (rowProduct (rowWeight w)) (fixedLayoutEvent w A s E V ρ hLJ) ≤ c) :
    (∑ X : Matrix (Fin m) (Fin n) ι, if Sided V W r (X.map A + s) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      ((n:ℝ)+1)^(r+H*q^(L*r)) * c := by
  obtain ⟨S, hS, hcover⟩ := layout_blocks (m := m) (V := V) w A ρ hL hLJ hs hw hb hquiet
  let event := fun x : Fin m → Fin n → ι ↦ Sided V W r ((Matrix.of x).map A + s)
  let events := fun e : ↥S ↦ fixedLayoutEvent w A s e.val V ρ hLJ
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

/-- The full count at the last precision. Every row beyond the width supplies
one more factor of the graph group. -/
theorem light_bound {ℓ e : ℕ} (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (hJ : 0 < J) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (f : Fin ℓ ↪ Fin m) (hℓ : ℓ ≤ W)
    (T : (Fin a → ι) → Prop) (Light : Smooth.Blocks (G q J r) a b → Prop)
    {c : ℝ} (hc : 1 ≤ c) (hn : r + (a + 2*b) + e ≤ m)
    (hrow : ∀ V, Light V → ∀ i : Fin m,
      hitMass (rowWeight w) (fun x => rowTypical E T x ∧
          rowHits E V (shiftedRow A (s i) x)) ≤ c / Fintype.card (G q J r)) :
    hitMass (rowProduct (rowWeight w)) (fullLightEvent A s E f T Light W) ≤
      c ^ m / (Fintype.card (G q J r) : ℝ) ^ (r+e) := by
  have hℓm : ℓ ≤ m := by simpa using Fintype.card_le_of_embedding f
  let g : ℝ := Fintype.card (G q J r)
  have hg : 1 ≤ g := by
    change (1 : ℝ) ≤ (Fintype.card (G q J r) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := G q J r))
  have hg' : 0 < g := zero_lt_one.trans_le hg
  have hc' : 0 ≤ c := zero_le_one.trans hc
  refine le_trans (full_light_mass hpos hsum hJ A s E f hℓ T Light (div_nonneg hc' hg'.le)
    hrow) ?_
  change (g ^ (a + 2*b) / g ^ ℓ) * (c / g) ^ (m - ℓ) ≤ c ^ m / g ^ (r+e)
  rw [div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hℓm,
    div_le_div_iff₀ (pow_pos hg' _) (pow_pos hg' _)]
  calc
    _ = c ^ (m - ℓ) * g ^ (r + (a + 2*b) + e) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hc (Nat.sub_le m ℓ))
      (pow_le_pow_right₀ hg hn) (pow_nonneg hg'.le _) (pow_nonneg hc' _)

theorem layout_bound {e : ℕ} (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q]) (E : LiftOrder n r a b)
    (T : (Fin a → ι) → Prop) (μ : (Fin a → ι) → ℝ)
    (hJ : 0 < J) (hLJ : L ≤ J) (hRW : R ≤ W + 1)
    (hn : 0 < n) (hm : n + e ≤ m) (hm' : m ≤ 2*n) (hr : r ≤ k)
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
      ∑ ℓ ∈ range R, (m : ℝ)^ℓ * ((1+θ)^m / (Fintype.card (G q J r) : ℝ)^(r+e)) := by
  have hposRow : ∀ x : Fin n → ι, 0 < rowWeight w x := rowProduct_pos hpos
  have hsumRow : ∑ x : Fin n → ι, rowWeight w x = 1 := rowProduct_sum hsum
  have hnonneg : ∀ x : Fin m → Fin n → ι, 0 ≤ rowProduct (rowWeight w) x :=
    rowProduct_nonneg hposRow
  have hp := (hitMass_nonneg (fun x ↦ (hposRow x).le) _).trans hbad
  have hA : hitMass (rowProduct (rowWeight w)) (layoutAtypical (m := m) E T R) ≤
      (m : ℝ)^R * p^R :=
    hitMass_atypical_rows R hposRow hsumRow hp
      (fun (_ : Fin m) x ↦ ¬ rowTypical E T x) (fun _ ↦ hbad)
  have hC (i : Fin (J+1)) :
      hitMass (rowProduct (rowWeight w)) (layoutCharged w A s E T μ θ ρ L R i) ≤
        1 / (q : ℝ)^((k+2)*n) := by
    have hir : (i : ℕ) * r ≤ n :=
      (Nat.mul_le_mul_right r (Nat.le_of_lt_succ i.isLt)).trans hJr
    exact heavy_blocks R hn (by omega) hm' hr hir (by omega : a + 2*b = n - r) hθ hθ1
      (wRow := rowWeight (n := n) w) (rowProduct_pos hpos) (rowProduct_sum hsum)
      (Charged w A μ θ ρ L : Smooth.Blocks (G q i r) a b → Prop)
      (fun j x V ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A (s j) x))
      (hcharged i (Nat.le_of_lt_succ i.isLt)) (fun V hv j ↦ (hrow V j).trans hv.2)
  have hB : hitMass (rowProduct (rowWeight w))
      (fun x ↦ ∃ i : Fin (J+1), layoutCharged w A s E T μ θ ρ L R i x) ≤
        ((J+1 : ℕ) : ℝ) * (1 / (q : ℝ)^((k+2)*n)) := by
    refine ((hitMass_union_le hnonneg
      (fun i : Fin (J+1) ↦ layoutCharged w A s E T μ θ ρ L R i)).trans
        (sum_le_sum fun i _ ↦ hC i)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  let Light := fun V : Smooth.Blocks (G q J r) a b ↦
    peakMass w A μ V ≤ (1+θ) / Fintype.card (G q J r)
  have hD : hitMass (rowProduct (rowWeight w)) (layoutLight w A s E T μ θ W R J) ≤
      ∑ ℓ ∈ range R, (m : ℝ)^ℓ * ((1+θ)^m / (Fintype.card (G q J r) : ℝ)^(r+e)) := by
    apply hitMass_exception_union R hnonneg
      (fun ℓ (e : Fin ℓ ↪ Fin m) ↦ fullLightEvent A s E e T Light W)
      (fun _ ↦ (1+θ)^m / (Fintype.card (G q J r) : ℝ)^(r+e)) (fun _ _ ↦ by positivity)
    intro ℓ hℓ f
    exact light_bound hpos hsum hJ A s E f (by omega) T Light
      (le_add_of_nonneg_right hθ.le) (by omega) (fun V hv j ↦ (hrow V j).trans hv)
  refine (hitMass_mono hnonneg (fixed_layout_cases w A s E T μ θ ρ W R hLJ hcases)).trans ?_
  refine (hitMass_or_le hnonneg _ _).trans (add_le_add ?_ hD)
  exact (hitMass_or_le hnonneg _ _).trans (add_le_add hA hB)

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

/-- The sum over layouts. The bound `p` for an atypical row is an input. It may
vanish. -/
theorem layout_cover {A : ι → ℤ_[q]} {δ h ν t : ℝ} {H₀ H₁ e : ℕ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (H : Shannon.TruncationAt w A r (20*(k+R+1)) L H₀ H₁ δ h θ ρ ν n)
    (hbad : ∀ E : LiftOrder n r (firstLen δ r n) (midLen δ n),
      hitMass (rowWeight w) (fun x => ¬rowTypical E (firstTypical w q δ h) x) ≤ p)
    (hp : 0 ≤ p) (hr : r ≤ k)
    (hL : 0 < L) (hRV : R ≤ V+1) (hw : r+H₀ ≤ W)
    (hn : 0 < n) (hm : n + e ≤ m) (hm' : m ≤ 2*n)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlight : (1+θ)^m / (Fintype.card (G q (maxLevel δ h r n) r) : ℝ)^(r+e) ≤ t) :
    (∑ X : Matrix (Fin m) (Fin n) ι, if Sided V W r (X.map A + s) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      ((n:ℝ)+1)^(r+H₀*q^(L*r)) *
        ((m:ℝ)^R * p^R + ((maxLevel δ h r n : ℝ)+1) * (1 / (q:ℝ)^((k+2)*n)) +
         R*((m:ℝ)+1)^R*t) := by
  have ht : 0 ≤ t := le_trans (by positivity) hlight
  refine layout_union hpos A s ρ hL H.hLJ H.hs hw H.hb H.hquiet (by positivity) ?_
  intro E
  have hbound := layout_bound hpos hsum A s E (firstTypical w q δ h)
    (truncatedLaw w q δ h) (hL.trans_le H.hLJ) H.hLJ hRV hn hm hm' hr H.hJr H.hs hθ hθ1
    (hbad E) (fun V j ↦ truncated_row_hits hpos hsum A (s j) E V δ h) H.hcases H.hcharged
  refine hbound.trans (add_le_add ?_ (light_exception_sum_le (by positivity) hlight))
  apply le_of_eq
  rw [Nat.cast_add, Nat.cast_one]

end JSS.Proper
