module

public import FiniteMath.FiniteLaw.JSSExtremizerForm
public import FiniteMath.FiniteLaw.JSSExtremizerPartitions

@[expose] public section

/-!
# Independent groups of coordinate copies

Grouping repeated source coordinates evaluates a copy graph exactly as a
product of collision moments. A split among at least two source coordinates
has a positive gap depending only on total codimension and the law.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {F P A : Type} [Fintype F] [Fintype P] [Fintype A]
variable [DecidableEq F]

def sourceCount (s : P → F) (j : F) : ℕ := Fintype.card {i : P // s i = j}

theorem sourceCount_sum (s : P → F) : (∑ j, sourceCount s j) = Fintype.card P := by
  simpa only [sourceCount, sum_const, card_univ, smul_eq_mul, mul_one] using
    (Fintype.sum_fiberwise' s (fun _ : F => (1 : ℕ)))

omit [Fintype F] in
theorem sourceCount_pos (s : P → F) (i : P) : 0 < sourceCount s (s i) :=
  Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩

theorem copy_mass (μ : A → ℝ) (s : P → F) :
    (∑ x : F → A, JSS.maskMass μ x * ∏ i, μ (x (s i))) =
      ∏ j, collision μ (sourceCount s j) := by
  have he (x : F → A) : (∏ i, μ (x (s i))) = ∏ j, μ (x j) ^ sourceCount s j := by
    rw [← Fintype.prod_fiberwise' s (fun j => μ (x j))]
    simp only [prod_const, card_univ, sourceCount]
  simp_rw [he, JSS.maskMass, ← prod_mul_distrib, ← pow_succ']
  exact (Fintype.prod_sum (κ := fun _ : F => A)
    (fun j z => μ z ^ (sourceCount s j + 1))).symm

theorem collision_nonneg (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (d : ℕ) :
    0 ≤ collision μ d := sum_nonneg (fun x _ => pow_nonneg (hμ x) _)

theorem collision_zero (μ : A → ℝ) (hs : ∑ x, μ x = 1) : collision μ 0 = 1 := by
  simpa [collision] using hs

omit [Fintype F] in
theorem collision_product_le (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) (t : Finset F) (d : F → ℕ) :
    (∏ i ∈ t, collision μ (d i)) ≤ collision μ (∑ i ∈ t, d i) := by
  induction t using Finset.induction_on with
  | empty => simp [collision_zero μ hs]
  | @insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (mul_le_mul_of_nonneg_left ih (collision_nonneg μ hμ _)).trans
      (collision_mul_le μ hμ hs _ _)

theorem copy_mass_split_gap (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) {d : ℕ} (hd : Fintype.card P = d)
    {η : ℝ}
    (hgap : ∀ a : Fin (d + 1), 0 < a.val → a.val < d →
      collision μ a.val * collision μ (d - a.val) ≤ collision μ d - η)
    (s : P → F) (i l : P) (hil : s i ≠ s l) :
    (∑ x : F → A, JSS.maskMass μ x * ∏ j, μ (x (s j))) ≤ collision μ d - η := by
  let a := s i
  let t : Finset F := univ.erase a
  have hsum : sourceCount s a + ∑ j ∈ t, sourceCount s j = d := by
    exact (add_sum_erase univ (sourceCount s) (mem_univ a)).trans ((sourceCount_sum s).trans hd)
  have ha : 0 < sourceCount s a := sourceCount_pos s i
  have hb : 0 < ∑ j ∈ t, sourceCount s j := by
    have hmem : s l ∈ t := mem_erase.mpr ⟨hil.symm, mem_univ _⟩
    exact (sourceCount_pos s l).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have had : sourceCount s a < d := by omega
  rw [copy_mass, ← mul_prod_erase univ (fun j => collision μ (sourceCount s j)) (mem_univ a)]
  have hrest := collision_product_le μ hμ hs t (sourceCount s)
  have he : (∑ j ∈ t, sourceCount s j) = d - sourceCount s a := by omega
  rw [he] at hrest
  exact (mul_le_mul_of_nonneg_left hrest (collision_nonneg μ hμ _)).trans
    (hgap ⟨sourceCount s a, by omega⟩ ha had)

end JSS.Extremizer
