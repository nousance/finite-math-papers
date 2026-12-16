module

public import FiniteMath.FiniteLaw.JSSHeavy
public import FiniteMath.FiniteLaw.JSSReduce

@[expose] public section

/-!
# Counting cost at one heavy or deficient light precision

The graph count is at most g^(n-r). Each nonexceptional row costs a
factor of at most q^r (1+θ) / g. We retain the cancellation of g before
bounding the cost of all choices of exceptional positions.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {m n r k R ℓ q B T : ℕ} {g θ σ u : ℝ}

private lemma nat_le_base_pow {d t : ℕ} (hq : 2 ≤ q) (hdt : d ≤ t) :
    (d : ℝ) ≤ (q : ℝ) ^ t := by
  have h := (Nat.lt_two_pow_self : d < 2 ^ d).le.trans
    ((Nat.pow_le_pow_left hq d).trans (Nat.pow_le_pow_right (by omega) hdt))
  exact_mod_cast h

/-- The graph count and the row denominators cancel before applying the size bound on g. -/
theorem heavy_cancel (hm : n ≤ m) (hℓ : ℓ ≤ R) (hg : 1 ≤ g)
    (hgq : g ≤ (q : ℝ) ^ n) :
    g ^ (n - r) / g ^ (m - ℓ) ≤ (q : ℝ) ^ (R * n) := by
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg
  calc
    _ ≤ g ^ R := by
      rw [div_le_iff₀ (pow_pos hg0 _), ← pow_add]
      exact pow_le_pow_right₀ hg (by omega)
    _ ≤ ((q : ℝ) ^ n) ^ R := pow_le_pow_left₀ hg0.le hgq R
    _ = _ := by rw [← pow_mul, Nat.mul_comm n R]

private lemma heavy_rows_power (hq : 2 ≤ q) (hm : m ≤ 2 * n)
    (hr : r ≤ k) (hg : 1 ≤ g) (hθ : θ ≤ 1)
    (hu : 0 ≤ u) (huq : u ≤ (q : ℝ) ^ r * (1 + θ) / g) (ℓ : ℕ) :
    u ^ (m - ℓ) ≤ (q : ℝ) ^ (2 * (k + 1) * n) / g ^ (m - ℓ) := by
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hcap : u ≤ (q : ℝ) ^ (k + 1) / g := by
    refine huq.trans (div_le_div_of_nonneg_right ?_ hg0.le)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left (show 1 + θ ≤ (q : ℝ) by linarith)
      (by positivity)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq₁ hr)
        (Nat.cast_nonneg _))
  calc
    _ ≤ ((q : ℝ) ^ (k + 1) / g) ^ (m - ℓ) := pow_le_pow_left₀ hu hcap _
    _ = (q : ℝ) ^ ((k + 1) * (m - ℓ)) / g ^ (m - ℓ) := by rw [div_pow, pow_mul]
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (pow_le_pow_right₀ hq₁ ?_) (by positivity)
      exact (Nat.mul_le_mul_left (k + 1) ((Nat.sub_le m ℓ).trans hm)).trans_eq
        (by ring)

/-- One summand includes the choices of the ℓ ignored positions. -/
theorem heavy_term_le (hq : 2 ≤ q) (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hr : r ≤ k) (hℓ : ℓ ≤ R) {C : ℕ} (hg : 1 ≤ g) (hgq : g ≤ (q : ℝ) ^ n)
    (hC : (C : ℝ) ≤ g ^ (n - r)) (hσ : 0 ≤ σ) (hσq : σ ≤ 2 / (q : ℝ) ^ (B*n))
    (hθ : θ ≤ 1) (hu : 0 ≤ u) (huq : u ≤ (q : ℝ) ^ r * (1 + θ) / g) :
    (m : ℝ) ^ ℓ * (C * σ * u ^ (m - ℓ)) ≤
      (q : ℝ) ^ ((3 * R + 2 * k + 3) * n) / (q : ℝ) ^ (B * n) := by
  have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hc : (m : ℝ) ^ ℓ ≤ (q : ℝ) ^ (2 * R * n) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg m) (nat_le_base_pow hq hm') ℓ).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_right₀ hq₁ ?_
    exact (Nat.mul_le_mul_left (2 * n) hℓ).trans_eq (by ring)
  have hs : σ ≤ (q : ℝ) ^ n / (q : ℝ) ^ (B * n) := by
    apply hσq.trans
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact hq₂.trans (le_self_pow₀ hq₁ (by omega))
  calc
    _ ≤ (q : ℝ) ^ (2 * R * n) * (g ^ (n - r) *
        ((q : ℝ) ^ n / (q : ℝ) ^ (B * n)) *
        ((q : ℝ) ^ (2 * (k + 1) * n) / g ^ (m - ℓ))) := by
      exact mul_le_mul hc
        (mul_le_mul (mul_le_mul hC hs hσ (by positivity))
          (heavy_rows_power hq hm' hr hg hθ hu huq ℓ) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (q : ℝ) ^ (2 * R * n) * (g ^ (n - r) / g ^ (m - ℓ)) *
        (q : ℝ) ^ n * (q : ℝ) ^ (2 * (k + 1) * n) / (q : ℝ) ^ (B * n) := by ring
    _ ≤ (q : ℝ) ^ (2 * R * n) * (q : ℝ) ^ (R * n) *
        (q : ℝ) ^ n * (q : ℝ) ^ (2 * (k + 1) * n) / (q : ℝ) ^ (B * n) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (heavy_cancel hm hℓ hg hgq) (by positivity))
          (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      ring_nf

/-- All choices of fewer than R positions. No lower bound on n beyond positivity. -/
theorem heavy_cost_le (hq : 2 ≤ q) (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hr : r ≤ k) {C : ℕ} (hg : 1 ≤ g) (hgq : g ≤ (q : ℝ) ^ n)
    (hC : (C : ℝ) ≤ g ^ (n - r)) (hσ : 0 ≤ σ) (hσq : σ ≤ 2 / (q : ℝ) ^ (B*n))
    (hθ : θ ≤ 1) (hu : 0 ≤ u) (huq : u ≤ (q : ℝ) ^ r * (1 + θ) / g)
    (hB : 4 * R + 2 * k + 3 + T ≤ B) :
    (∑ ℓ ∈ range R, (m : ℝ) ^ ℓ * (C * σ * u ^ (m - ℓ))) ≤
      1 / (q : ℝ) ^ (T * n) := by
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hq₀ : (0 : ℝ) < q := by linarith
  have hR : (R : ℝ) ≤ (q : ℝ) ^ (R * n) :=
    nat_le_base_pow hq (Nat.le_mul_of_pos_right R hn)
  calc
    _ ≤ ∑ _ ∈ range R,
        (q : ℝ) ^ ((3 * R + 2 * k + 3) * n) / (q : ℝ) ^ (B * n) := by
      exact sum_le_sum fun ℓ hℓ => heavy_term_le hq hn hm hm' hr (mem_range.mp hℓ).le
        hg hgq hC hσ hσq hθ hu huq
    _ = (R : ℝ) * ((q : ℝ) ^ ((3 * R + 2 * k + 3) * n) / (q : ℝ) ^ (B * n)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ (R * n) * ((q : ℝ) ^ ((3 * R + 2 * k + 3) * n) /
        (q : ℝ) ^ (B * n)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← pow_add, ← pow_add]
      refine pow_le_pow_right₀ hq₁ ?_
      calc
        _ = (4 * R + 2 * k + 3 + T) * n := by ring
        _ ≤ _ := Nat.mul_le_mul_right n hB

/-- The common choice of the graph error exponent leaves the requested fixed-defect margin. -/
theorem heavy_cost (hq : 2 ≤ q) (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hr : r ≤ k) {C : ℕ} (hg : 1 ≤ g) (hgq : g ≤ (q : ℝ) ^ n)
    (hC : (C : ℝ) ≤ g ^ (n - r)) (hσ : 0 ≤ σ)
    (hσq : σ ≤ 2 / (q : ℝ) ^ (20 * (k + R + 1) * n))
    (hθ : θ ≤ 1) (hu : 0 ≤ u) (huq : u ≤ (q : ℝ) ^ r * (1 + θ) / g) :
    (∑ ℓ ∈ range R, (m : ℝ) ^ ℓ * (C * σ * u ^ (m - ℓ))) ≤
      1 / (q : ℝ) ^ ((k + 2) * n) :=
  heavy_cost_le hq hn hm hm' hr hg hgq hC hσ hσq hθ hu huq (by omega)

end JSS

namespace JSS
open Finset
open scoped BigOperators Classical

variable {X : Type*} [Fintype X] {wRow : X → ℝ} {q i r k m n a b : ℕ} [Fact q.Prime]
variable {θ : ℝ}

/-- The three graph blocks have exactly n-r unconstrained vector positions. -/
theorem card_blocks_real (Y : Type*) [Fintype Y] (hab : a + 2 * b = n - r) :
    (Fintype.card (Smooth.Blocks Y a b) : ℝ) = (Fintype.card Y : ℝ) ^ (n - r) := by
  rw [← hab, two_mul]
  simp only [Smooth.Blocks, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, pow_add]

/-- A fixed-layout graph union at one precision, excluding fewer than R arbitrary rows. -/
theorem heavy_blocks (R : ℕ)
    (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hr : r ≤ k) (hir : i * r ≤ n) (hab : a + 2 * b = n - r)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hpos : ∀ x, 0 < wRow x) (hsum : ∑ x, wRow x = 1)
    (B : Smooth.Blocks (G q i r) a b → Prop)
    (H : Fin m → X → Smooth.Blocks (G q i r) a b → Prop)
    (hB : pr B ≤ 2 / (q : ℝ) ^ (20 * (k + R + 1) * n))
    (hH : ∀ v, B v → ∀ j,
      hitMass wRow (fun x => H j x v) ≤
        (q : ℝ) ^ r * (1 + θ) / Fintype.card (G q i r)) :
    hitMass (rowProduct wRow)
      (fun x => ∃ ℓ < R, ∃ e : Fin ℓ ↪ Fin m,
        ∃ v, B v ∧ ∀ j, j ∉ Set.range e → H j (x j) v) ≤
      1 / (q : ℝ) ^ ((k + 2) * n) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hg : (1 : ℝ) ≤ Fintype.card (G q i r) := by
    rw [card_G, Nat.cast_pow]
    exact one_le_pow₀ hq₁
  have hgq : (Fintype.card (G q i r) : ℝ) ≤ (q : ℝ) ^ n := by
    rw [card_G, Nat.cast_pow]
    exact pow_le_pow_right₀ hq₁ hir
  have hu : 0 ≤ (q : ℝ) ^ r * (1 + θ) / Fintype.card (G q i r) := by positivity
  exact (heavy_union R hpos hsum hu B H le_rfl hH).trans
    (heavy_cost hq hn hm hm' hr hg hgq (card_blocks_real (G q i r) hab).le
      (Smooth.pr_nonneg B) hB hθ1 hu le_rfl)

end JSS
