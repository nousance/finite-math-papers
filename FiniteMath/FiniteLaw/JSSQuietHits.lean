module

public import FiniteMath.FiniteLaw.JSSChords

@[expose] public section

/-!
# Fixed hit thresholds for quiet normal graphs

Two distinct alphabet residues have a unit difference at every positive
precision. A constant number of sufficiently separated phases forces the
required product bound. On a fixed grid every nontrivial phase qualifies.
-/

noncomputable section
namespace JSS
open Finset
open scoped Classical

variable {q J L b r : ℕ} [Fact q.Prime]
variable {ι : Type} [Fintype ι]

def twist (d : ℤ_[q]) (χ : AddChar (G q J r) ℂ) : AddChar (G q J r) ℂ :=
  χ.compAddMonoidHom (nsmulAddMonoidHom (PadicInt.toZModPow J d).val)

theorem twist_apply (d : ℤ_[q]) (χ : AddChar (G q J r) ℂ) (v : G q J r) :
    twist d χ v = χ ((PadicInt.toZModPow J d).val • v) := rfl

theorem twist_eq_one (d : ℤ_[q]) (hd : PadicInt.toZMod d ≠ 0) (hJ : 0 < J)
    (χ : AddChar (G q J r) ℂ) (v : G q J r) :
    twist d χ v = 1 ↔ χ v = 1 := by
  let u := isUnit_toZModPow hJ hd
  let c : D q J := ↑u.unit⁻¹
  have hc : c * PadicInt.toZModPow J d = 1 := Units.inv_mul u.unit
  have he : c.val • ((PadicInt.toZModPow J d).val • v) = v := by
    funext k
    rw [nsmul_val_G, nsmul_val_G, ← mul_assoc, hc, one_mul]
  rw [twist_apply]
  constructor
  · intro h
    rw [← he, AddChar.map_nsmul_eq_pow, h, one_pow]
  · intro h
    rw [AddChar.map_nsmul_eq_pow, h, one_pow]

theorem twist_dist (x y : ℤ_[q]) (χ : AddChar (G q J r) ℂ) (v : G q J r) :
    ‖twist (x-y) χ v - 1‖ =
      ‖χ ((PadicInt.toZModPow J x).val • v) - χ ((PadicInt.toZModPow J y).val • v)‖ := by
  have he : (PadicInt.toZModPow J (x-y)).val • v + (PadicInt.toZModPow J y).val • v =
      (PadicInt.toZModPow J x).val • v := by
    funext k
    rw [Pi.add_apply, nsmul_val_G, nsmul_val_G, nsmul_val_G, ← add_mul, map_sub,
      sub_add_cancel]
  let z := χ ((PadicInt.toZModPow J y).val • v)
  calc
    _ = ‖(twist (x-y) χ v - 1) * z‖ := by
      rw [norm_mul, show ‖z‖ = 1 from AddChar.norm_apply _ _, mul_one]
    _ = _ := by
      unfold z
      rw [sub_mul, one_mul, twist_apply, ← AddChar.map_add_eq_mul, he]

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

variable [Nontrivial ι]

theorem bias_cutoff (w : ι → ℝ) (a : ι → ℤ_[q]) (hpos : ∀ x, 0 < w x)
    (hsum : ∑ x, w x = 1) (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ d : ℤ_[q], PadicInt.toZMod d ≠ 0 ∧ ∃ H : ℕ, ∀ {i r b : ℕ}
      (χ : AddChar (G q i r) ℂ) (V : Fin b → G q i r),
      H ≤ #{j | R ≤ ‖twist d χ (V j) - 1‖} → ∏ j, bias w a χ (V j) ≤ ρ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
  let β := max 0 (1 - min (w x) (w y) * R ^ 2 / 4)
  have hβ : 0 ≤ β := le_max_left _ _
  have hβ' : β < 1 := by
    have hp : 0 < min (w x) (w y) := lt_min (hpos _) (hpos _)
    exact max_lt zero_lt_one (sub_lt_self _ (by positivity))
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one hρ hβ'
  refine ⟨a x - a y, ?_, H, ?_⟩
  · rw [map_sub]
    exact sub_ne_zero.mpr (ha.ne hxy)
  intro i r b χ V h
  refine many_factors (fun j => bias_nonneg _ _ _ _) (fun j => bias_le_one a hpos hsum _ _)
    hβ hβ'.le hH.le _ h ?_
  intro j hj
  have hd := (mem_filter.mp hj).2
  rw [twist_dist] at hd
  refine le_trans ?_ (le_max_right _ _)
  exact weighted_chord_gap w (fun z => χ ((PadicInt.toZModPow i (a z)).val • V j))
    hpos hsum (fun _ => AddChar.norm_apply _ _) hxy hR.le hd

/-- The threshold depends only on the alphabet law, L and ρ. -/
theorem exists_quiet_hits (w : ι → ℝ) (a : ι → ℤ_[q]) (hpos : ∀ x, 0 < w x)
    (hsum : ∑ x, w x = 1) (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hL : 0 < L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : ℕ, ∀ {r b : ℕ} (V : Fin b → G q L r),
      (∀ χ : AddChar (G q L r) ℂ, χ ≠ 0 → H ≤ #{j | χ (V j) ≠ 1}) →
      Quiet w a ρ V := by
  have hp : 0 < q ^ L := pow_pos (Fact.out : q.Prime).pos _
  obtain ⟨d, hd, H, hH⟩ := bias_cutoff w a hpos hsum ha
    (show 0 < 1 / ((q ^ L : ℕ) : ℝ) by positivity) hρ
  refine ⟨H, fun V h χ hχ => hH χ V ((h χ hχ).trans (card_le_card ?_))⟩
  intro j hj
  have hne : twist d χ (V j) ≠ 1 :=
    mt (twist_eq_one d hd hL χ _).mp (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, chord_lower hp (AddChar.norm_apply _ _) hne
    (by rw [← AddChar.map_nsmul_eq_pow, G_killed, AddChar.map_zero_eq_one])⟩

end JSS
