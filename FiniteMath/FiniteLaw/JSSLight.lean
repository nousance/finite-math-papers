module

public import FiniteMath.FiniteLaw.JSSExposure
public import FiniteMath.FiniteLaw.JSSProjected

@[expose] public section

/-!
# Light graphs at one fixed layout

Each selected row costs exactly one factor of the graph group size.
The remaining rows obey the given typical hit bound. The argument allows
the successful graph to depend on the entire random array.
-/

noncomputable section
namespace JSS
open scoped BigOperators Classical
open Matrix
variable {q J n m r a b ℓ W : ℕ} [Fact q.Prime]
variable {ι : Type} [Fintype ι]

def fullLightEvent (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (e : Fin ℓ ↪ Fin m)
    (T : (Fin a → ι) → Prop) (Light : Smooth.Blocks (G q J r) a b → Prop)
    (W : ℕ) (x : Fin m → Fin n → ι) : Prop :=
  NoShortRight W ((Matrix.of fun i => shiftedRow A (s i) (x i)).map PadicInt.toZMod)ᵀ ∧
  ∃ V, Light V ∧
    (∀ i, rowHits E V (shiftedRow A (s i) (x i))) ∧
    (∀ i, i ∉ Set.range e → rowTypical E T (x i))

/-- Count the free entries of the graph at this layout. -/
theorem graph_blocks_card :
    Fintype.card (Smooth.Blocks (G q J r) a b) =
      Fintype.card (G q J r) ^ (a + 2*b) := by
  rw [Fintype.card_congr (blockVectorEquiv q J r a b), Fintype.card_fun,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, two_mul]

/-- Fixed layout and fixed exposed rows, before simplifying the exponents. -/
theorem full_light_mass {w : ι → ℝ} (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (hJ : 0 < J) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (e : Fin ℓ ↪ Fin m) (hℓ : ℓ ≤ W)
    (T : (Fin a → ι) → Prop) (Light : Smooth.Blocks (G q J r) a b → Prop)
    {u : ℝ} (hu : 0 ≤ u)
    (hrow : ∀ V, Light V → ∀ i : Fin m,
      hitMass (rowWeight w) (fun x => rowTypical E T x ∧
          rowHits E V (shiftedRow A (s i) x)) ≤ u) :
    hitMass (rowProduct (rowWeight w)) (fullLightEvent A s E e T Light W) ≤
      ((Fintype.card (G q J r) : ℝ) ^ (a + 2*b) /
        (Fintype.card (G q J r) : ℝ) ^ ℓ) * u ^ (m - ℓ) := by
  have hposRow : ∀ x : Fin n → ι, 0 < rowWeight w x := rowProduct_pos hpos
  have hsumRow : ∑ x : Fin n → ι, rowWeight w x = 1 := rowProduct_sum hsum
  have hcount (x : Fin m → Fin n → ι) (hx : fullLightEvent A s E e T Light W x) :
      pr (fun V : Smooth.Blocks (G q J r) a b => ∀ j,
        rowHits E V (shiftedRow A (s (e j)) (x (e j)))) ≤
        1 / (Fintype.card (G q J r) : ℝ) ^ ℓ := by
    let Y := Matrix.of fun i => shiftedRow A (s i) (x i)
    obtain ⟨hL, V, _, hhit, _⟩ := hx
    have hi := projected_rows_independent hJ e E V Y hL hℓ hhit
    exact (projected_rows_probability (r := r) hJ E (fun j => Y (e j)) hi).le
  have h := hitMass_exposed_exists hposRow hsumRow e (fullLightEvent A s E e T Light W)
    Light (fun i x V => rowHits E V (shiftedRow A (s i) x))
    (fun _ x => rowTypical E T x) hu (by positivity) (fun _ hx => hx.2) hrow hcount
  rw [graph_blocks_card, Nat.cast_pow, mul_one_div] at h
  exact h

/-- The degree inequality leaves r powers in the denominator. -/
theorem full_light_bound {w : ι → ℝ} (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (hJ : 0 < J) (A : ι → ℤ_[q]) (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (E : LiftOrder n r a b) (e : Fin ℓ ↪ Fin m) (hℓ : ℓ ≤ W)
    (T : (Fin a → ι) → Prop) (Light : Smooth.Blocks (G q J r) a b → Prop)
    {c : ℝ} (hc : 1 ≤ c) (hn : r + (a + 2*b) ≤ m)
    (hrow : ∀ V, Light V → ∀ i : Fin m,
      hitMass (rowWeight w) (fun x => rowTypical E T x ∧
          rowHits E V (shiftedRow A (s i) x)) ≤ c / Fintype.card (G q J r)) :
    hitMass (rowProduct (rowWeight w)) (fullLightEvent A s E e T Light W) ≤
      c ^ m / (Fintype.card (G q J r) : ℝ) ^ r := by
  have hℓm : ℓ ≤ m := by simpa using Fintype.card_le_of_embedding e
  let g : ℝ := Fintype.card (G q J r)
  have hg : 1 ≤ g := by
    change (1 : ℝ) ≤ (Fintype.card (G q J r) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := G q J r))
  have hg' : 0 < g := zero_lt_one.trans_le hg
  have hc' : 0 ≤ c := zero_le_one.trans hc
  refine le_trans (full_light_mass hpos hsum hJ A s E e hℓ T Light (div_nonneg hc' hg'.le)
    hrow) ?_
  change (g ^ (a + 2*b) / g ^ ℓ) * (c / g) ^ (m - ℓ) ≤ c ^ m / g ^ r
  rw [div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hℓm,
    div_le_div_iff₀ (pow_pos hg' _) (pow_pos hg' _)]
  calc
    _ = c ^ (m - ℓ) * g ^ (r + (a + 2*b)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hc (Nat.sub_le m ℓ))
      (pow_le_pow_right₀ hg hn) (pow_nonneg hg'.le _) (pow_nonneg hc' _)

end JSS
