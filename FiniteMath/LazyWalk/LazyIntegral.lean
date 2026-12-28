module

public import FiniteMath.LazyWalk.LazyFourier

@[expose] public section

/-!
# From the parity estimate to integer walks

Reduce the integer coordinates modulo an even integer larger than every
possible doubled lazy sum. The two selected blocks cost only the mass of
their all-zero steps when restoring the lazy law.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

variable {I E F R A : Type} [Fintype I] [Fintype E] [Fintype F] [Fintype R]
variable [AddCommGroup A] {k r l : ℕ} {p : ℝ}

def residue (m : ℕ) : (Fin k → ℤ) →+ (Fin k → ZMod m) where
  toFun x i := (x i : ZMod m)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- No wraparound is needed except on the doubled sums tested by inversion. -/
theorem detects_doubled (a : I → Fin k → ℤ) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧
      ∀ y, residue m ((2 : ℕ) • stepSum a y) = 0 ↔ stepSum a y = 0 := by
  let f := fun (y : I → Step) (j : Fin k) => (2 * stepSum a y j).natAbs
  let B := ∑ y, ∑ j, f y j
  let m := 2 * (B + 1)
  refine ⟨m, by unfold m; omega, ⟨B + 1, by unfold m; omega⟩, ?_⟩
  intro y
  constructor
  · intro hy
    funext j
    have hj : f y j < m := by
      have h₁ := single_le_sum (s := univ) (f := f y) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h₂ := single_le_sum (s := univ) (f := fun u => ∑ i, f u i)
        (fun _ _ => Nat.zero_le _) (mem_univ y)
      exact (h₁.trans h₂).trans_lt (show B < m by unfold m; omega)
    have hcast : ((2 * stepSum a y j : ℤ) : ZMod m) = 0 := by
      have h := congrFun hy j
      simpa only [residue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, two_smul,
        Pi.zero_apply, two_mul] using h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    by_contra hn
    have hne : 2 * stepSum a y j ≠ 0 := mul_ne_zero (by norm_num) hn
    have hb := Int.natAbs_le_of_dvd_ne_zero hd hne
    exact (not_le_of_gt hj) (by simpa only [Int.natAbs_natCast] using hb)
  · intro hy
    rw [hy, smul_zero, map_zero]

private lemma restored_term (p : ℝ) (a : I → A) (e : E ⊕ F ⊕ R ≃ I) (y : R → Step) :
    let x := assemble e ((fun _ => none), (fun _ => none), y)
    (∏ i, weight p (x i)) * (if stepSum a x = 0 then 1 else 0) =
      (1 - 2*p) ^ (Fintype.card E + Fintype.card F) *
        ((∏ i, weight p (y i)) * if stepSum (right e a) y = 0 then 1 else 0) := by
  intro x
  have hs : stepSum a x = stepSum (right e a) y := by
    rw [stepSum, ← e.sum_comp (fun i => jump (x i) • a i)]
    simp [x, Fintype.sum_sum_type, jump, stepSum, right]
  rw [hs, ← e.prod_comp (fun i => weight p (x i))]
  simp [x, Fintype.prod_sum_type, weight, pow_add, mul_assoc]

lemma restore_mass (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → A) (e : E ⊕ F ⊕ R ≃ I) :
    (1 - 2*p) ^ (Fintype.card E + Fintype.card F) * returnMass p (right e a) ≤
      returnMass p a := by
  let f := fun x : I → Step => (∏ i, weight p (x i)) *
    if stepSum a x = 0 then 1 else 0
  let h := fun y : R → Step => assemble e ((fun _ => none), (fun _ => none), y)
  have hi : Function.Injective h :=
    fun _ _ he => congrArg (fun x => x.2.2) ((assemble e).injective he)
  have hf (x : I → Step) : 0 ≤ f x :=
    mul_nonneg (prod_nonneg fun _ _ => weight_nonneg hp hle _) (by split <;> norm_num)
  calc
    _ = ∑ y, f (h y) := by
      rw [returnMass, mul_sum]
      exact sum_congr rfl fun y _ => (restored_term p a e y).symm
    _ = ∑ x ∈ univ.image h, f x := (sum_image hi.injOn).symm
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x

/-- The integral bound retains the actual size r of the chosen second
block. The first block must be independent modulo two. The second
need only represent the remaining parity vectors. -/
theorem integer_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → Fin k → ℤ)
    (e : Fin k ⊕ Fin r ⊕ Fin l ≃ I)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (d : Fin l → Fin r → Bit)
    (hd : ∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i)
    (s : Fin k → ℤ) :
    bitCount a s / 2 ^ Fintype.card I ≤
      returnMass p a / (2 ^ k * (1 - 2*p) ^ (k+r)) := by
  obtain ⟨m, hm, _, hm'⟩ := detects_doubled (right e a)
  have : NeZero m := ⟨hm.ne'⟩
  have h := quotient_bound hp hle a s (residue 2) (residue m) e hE d hd hm'
  have hi : Fintype.card I = k + (r + l) := by
    rw [← Fintype.card_congr e]
    simp
  have h₀ : 0 < 1 - 2*p := by linarith
  have hrestore := restore_mass hp hle a e
  simp only [Fintype.card_fin] at hrestore
  simp only [Fintype.card_fun, Bit, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h
  calc
    _ ≤ (2 ^ r * (2 ^ l * returnMass p (right e a))) / 2 ^ Fintype.card I :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = ((1 - 2*p) ^ (k+r) * returnMass p (right e a)) /
        (2 ^ k * (1 - 2*p) ^ (k+r)) := by
      rw [hi, pow_add, pow_add]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hrestore (by positivity)

end LazyWalk
