module

public import FiniteMath.FiniteLaw.JSSPrecision

/-! Uniform Fourier thresholds near any law with two positive atoms.
Only the two reference atoms must persist. Other probabilities may tend
to zero. The estimates on strictly positive laws are extended by continuity
at the final, finite-dimensional probability calculation. -/

@[expose] public section
noncomputable section
namespace JSS.Moving
open Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {q L r i b : ℕ} [Fact q.Prime]

def positiveLaws (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ ∑ i, v i = 1}

def Law (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def Two (w : ι → ℝ) : Prop := ∃ x y, x ≠ y ∧ 0 < w x ∧ 0 < w y

abbrev near (w : ι → ℝ) := 𝓝[positiveLaws ι] w

/-- The product filter uses one dimension cutoff on a whole neighbourhood. -/
abbrev moving (w : ι → ℝ) := near w ×ˢ (atTop : Filter ℕ)

variable {w : ι → ℝ}

theorem eventually_positive (w : ι → ℝ) : ∀ᶠ v in near w, (∀ i, 0 < v i) ∧ ∑ i, v i = 1 :=
  eventually_mem_nhdsWithin

theorem coordinate (w : ι → ℝ) (x : ι) : Tendsto (fun v => v x) (near w) (𝓝 (w x)) :=
  (continuous_apply x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem many_factors {t : Fin b → ℝ} {β ρ : ℝ} {H : ℕ}
    (ht : ∀ j, 0 ≤ t j) (ht' : ∀ j, t j ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hp : β ^ H ≤ ρ) (S : Finset (Fin b)) (hs : H ≤ #S) (hts : ∀ j ∈ S, t j ≤ β) :
    ∏ j, t j ≤ ρ := by
  calc
    _ ≤ ∏ j ∈ S, t j :=
      prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun j _ => ht j) (fun j _ _ => ht' j)
    _ ≤ ∏ _j ∈ S, β := prod_le_prod₀ (fun j _ => ht j) hts
    _ = β ^ #S := prod_const _
    _ ≤ β ^ H := pow_le_pow_of_le_one hβ hβ' hs
    _ ≤ ρ := hp


theorem bias_cutoff (hw : Two w) (a : ι → ℤ_[q])
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ d : ℤ_[q], PadicInt.toZMod d ≠ 0 ∧ ∃ H : ℕ, ∀ᶠ v in near w, ∀ {i r b : ℕ}
      (χ : AddChar (G q i r) ℂ) (V : Fin b → G q i r),
      H ≤ #{j | R ≤ ‖twist d χ (V j) - 1‖} → ∏ j, bias v a χ (V j) ≤ ρ := by
  obtain ⟨x,y,hxy,hx,hy⟩ := hw
  obtain ⟨δ,hδ,hsmall⟩ := exists_between (lt_min hx hy)
  let β := max 0 (1 - δ * R ^ 2 / 4)
  have hβ : 0 ≤ β := le_max_left _ _
  have hβ' : β < 1 := max_lt zero_lt_one (sub_lt_self _ (by positivity))
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one hρ hβ'
  refine ⟨a x - a y, ?_, H, ?_⟩
  · rw [map_sub]
    exact sub_ne_zero.mpr (ha.ne hxy)
  filter_upwards [eventually_positive w,
    (coordinate w x).eventually_const_lt (lt_min_iff.mp hsmall).1,
    (coordinate w y).eventually_const_lt (lt_min_iff.mp hsmall).2]
    with v hv hdx hdy
  intro i r b χ V h
  refine many_factors (fun j => bias_nonneg _ _ _ _) (fun j => bias_le_one a hv.1 hv.2 _ _)
    hβ hβ'.le hH.le _ h ?_
  intro j hj
  have hd := (mem_filter.mp hj).2
  rw [twist_dist] at hd
  refine (weighted_chord_gap v (fun z => χ ((PadicInt.toZModPow i (a z)).val • V j))
    hv.1 hv.2 (fun _ => AddChar.norm_apply _ _) hxy hR.le hd).trans (le_trans ?_ (le_max_right _ _))
  gcongr
  exact le_min hdx.le hdy.le

theorem quiet (hw : Two w) (a : ι → ℤ_[q])
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hL : 0 < L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : ℕ, ∀ᶠ v in near w, ∀ {r b : ℕ} (V : Fin b → G q L r),
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) →
      Quiet v a ρ V := by
  have hp : 0 < q ^ L := pow_pos (Fact.out : q.Prime).pos _
  obtain ⟨d, hd, H, hH⟩ := bias_cutoff hw a ha
    (show 0 < 1 / ((q ^ L : ℕ) : ℝ) by positivity) hρ
  refine ⟨H, ?_⟩
  filter_upwards [hH] with v hv
  intro r b V h χ hχ
  refine hv χ V ((h χ hχ).trans (card_le_card ?_))
  intro j hj
  have hne : twist d χ (V j) ≠ 1 :=
    mt (twist_eq_one d hd hL χ _).mp (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, chord_lower hp (AddChar.norm_apply _ _) hne
    (by rw [← AddChar.map_nsmul_eq_pow, G_killed, AddChar.map_zero_eq_one])⟩

theorem projection (hw : Two w) (a : ι → ℤ_[q])
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x))) (hL : 0 < L)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : ℕ, ∀ᶠ w in near w, ∀ {i r b : ℕ} (V : Fin b → G q (i+1) r), L ≤ i → 2 * H ≤ b →
      Quiet w a ρ (fun j => reduce (Nat.le_succ i) (V j)) →
      ¬Quiet w a ρ V → Rare L (fun j => reduce (Nat.le_succ i) (V j)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let R := 1 / (q : ℝ)^L / 2 / q
  obtain ⟨d, hd, H, hH⟩ := bias_cutoff hw a ha (show 0 < R by unfold R; positivity) hρ
  refine ⟨H, ?_⟩
  filter_upwards [hH] with w hH
  intro i r b V hi hb hlow hhigh
  obtain ⟨χ, hbad, x, hx⟩ := nonquiet_primitive hlow hhigh
  obtain ⟨ψ, hrich, hψ⟩ := project_rich hL hi (twist d χ)
    ⟨x, mt (twist_eq_one d hd (Nat.succ_pos _) χ _).mp hx⟩
  refine ⟨ψ, hrich, ?_⟩
  let far := univ.filter (fun j => R ≤ ‖twist d χ (V j) - 1‖)
  let near := univ.filter (fun j => Near L ψ (reduce (Nat.le_succ i) (V j)))
  have hf : #far < H := lt_of_not_ge fun he => hbad.not_ge (hH χ V he)
  have hc : b ≤ #far + #near := by
    refine le_trans ?_ (card_union_le far near)
    refine (show b = #(univ : Finset (Fin b)) by simp).le.trans ?_
    apply card_le_card
    intro j hj
    apply mem_union.mpr
    rcases le_or_gt R ‖twist d χ (V j) - 1‖ with h | h
    · exact Or.inl (mem_filter.mpr ⟨hj, h⟩)
    · right
      refine mem_filter.mpr ⟨hj, ?_⟩
      rw [Near, hψ, AddChar.map_nsmul_eq_pow]
      exact (chord_pow (AddChar.norm_apply _ _) q).trans_lt ((lt_div_iff₀' hq).mp h)
  change b/2 ≤ #near
  omega

theorem cases_at_precision (hw : Two w) (a : ι → ℤ_[q])
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x))) (hL : 0 < L)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : ℕ, ∀ᶠ w in near w, ∀ {J r m b : ℕ} {θ : ℝ} {μ : (Fin m → ι) → ℝ},
      ∀ (hLJ : L ≤ J), 2 * H ≤ b → 0 ≤ θ → (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 →
      ∀ V : Smooth.Blocks (G q J r) m b, Quiet w a ρ (reduceBlocks hLJ V).2.1 →
      peakMass w a μ V ≤ (1+θ) / Fintype.card (G q J r) ∨
        ∃ i : Fin (J+1), Charged w a μ θ ρ L (reduceBlocks (Nat.le_of_lt_succ i.isLt) V) := by
  obtain ⟨H, hH⟩ := projection hw a ha hL hρ
  refine ⟨H, ?_⟩
  filter_upwards [hH, eventually_positive w] with w hH hv
  obtain ⟨hpos,hsum⟩ := hv
  intro J r m b θ μ hLJ hb hθ hμ hmass
  exact precision_cases hLJ hθ (fun x => (hpos x).le) hsum hμ hmass
    (fun M hi => hH M hi hb)

end JSS.Moving
