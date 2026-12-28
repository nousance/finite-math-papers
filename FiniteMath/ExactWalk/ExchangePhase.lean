module

public import FiniteMath.ExactWalk.ExchangeRank

@[expose] public section

/-!
# Conditioning on parity and inverting on the retained block

After conditioning, the phase of the first basis depends only on the
sum in the coordinates of the second basis. A bound by lazy kernels on
any retained block therefore gives a comparison with a smaller return.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical BigOperators

variable {I E F R A H V : Type}
variable [Fintype I] [Fintype E] [Fintype F] [Fintype R]
variable [AddCommGroup V] [Module Bit V]

/-- The first block contributes at most one phase to a given parity fiber. -/
theorem parity_pivot (e : E ⊕ F ⊕ R ≃ I) (c : I → V)
    (hE : LinearIndependent Bit (left e c)) (d : R → F → Bit)
    (hd : ∀ i, bitSum (middle e c) (d i) = right e c i)
    (s : V) (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ g : (F → Bit) → ℂ, (∀ t, ‖g t‖ ≤ 1) ∧
      paritySum c s z = ∑ y : F → Bit, ∑ x : R → Bit,
        phase (middle e z) y * (phase (right e z) x * g (y + bitSum d x)) := by
  let L := Fintype.linearCombination Bit (middle e c)
  let g (t : F → Bit) : ℂ := ∑ w : E → Bit,
    if bitSum (left e c) w + L t = s then phase (left e z) w else 0
  have hg (t : F → Bit) : ‖g t‖ ≤ 1 := by
    unfold g
    by_cases h : ∃ w, bitSum (left e c) w + L t = s
    · obtain ⟨w, hw⟩ := h
      rw [Fintype.sum_eq_single w, ite_eq_left hw,
        phase_norm (z := left e z) (fun _ => hz _)]
      intro w' hw'
      exact ite_eq_right (fun h' => hw' (bitSum_injective hE (add_right_cancel (h'.trans hw.symm))))
    · simp [not_exists.mp h]
  have he (y : F → Bit) (x : R → Bit) :
      L (y + bitSum d x) = bitSum (middle e c) y + bitSum (right e c) x := by
    rw [map_add, bitSum, map_sum]
    simp_rw [map_nsmul, show ∀ u, L u = bitSum (middle e c) u from
      fun u => (bitSum_linear _ _).symm, hd]
    rfl
  refine ⟨g, hg, ?_⟩
  rw [paritySum, ← (assemble e).sum_comp (fun x => if bitSum c x = s then phase z x else 0)]
  simp only [Fintype.sum_prod_type, split_bitSum, split_phase]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [g, he, mul_sum]
  apply sum_congr rfl
  intro w _
  split <;> ring

variable [AddCommGroup A] [AddCommGroup H] [Fintype H] {p : ℝ}

omit [Fintype E] [Module Bit V] in
/-- A pointwise kernel estimate valid for every unit phase can be integrated
on any finite quotient detecting the doubled lazy sums of the retained block. -/
theorem retained_quotient (a : I → A) (s : A) (par : A →+ V) (π : A →+ H)
    (e : E ⊕ F ⊕ R ≃ I) (U : Finset F)
    (hπ : ∀ y, π ((2 : ℕ) • stepSum (retained e U a) y) = 0 ↔
      stepSum (retained e U a) y = 0)
    (hphase : ∀ z : I → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖paritySum (par ∘ a) (par s) z‖ ≤
        ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) *
        ((∏ i ∈ U, kernel p (middle e z i)) * ∏ j, kernel p (right e z j))) :
    bitCount a s ≤ ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) *
      returnMass p (retained e U a) := by
  refine (bitCount_le_expected_phase a s par π).trans ?_
  rw [Complex.re_expect, ← expected_kernel p _ π hπ, mul_expect]
  apply expect_le_expect
  intro χ _
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, χ.norm_apply, one_mul]
  refine (hphase (fun i => χ (π (a i))) (fun _ => χ.norm_apply _)).trans_eq ?_
  rw [retained_prod e U a (fun x => kernel p (χ (π x)))]

variable {k r n : ℕ}

/-- Adding columns to the lazy walk can only decrease its return mass.
Use one finite quotient for both walks by extending the shorter walk
with zero steps. -/
theorem return_append_le (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (a : F → Fin k → ℤ) (b : R → Fin k → ℤ) :
    returnMass p (Sum.elim a b) ≤ returnMass p b := by
  obtain ⟨m, hm, _, h₁⟩ := detects_doubled (Sum.elim a b)
  have : NeZero m := ⟨hm.ne'⟩
  have h₂ (y : R → Step) : residue m ((2 : ℕ) • stepSum b y) = 0 ↔ stepSum b y = 0 := by
    simpa [stepSum, Fintype.sum_sum_type, jump] using h₁ (Sum.elim (fun _ => none) y)
  rw [← expected_kernel p _ _ h₁, ← expected_kernel p _ _ h₂]
  apply expect_le_expect
  intro χ _
  rw [Fintype.prod_sum_type]
  apply mul_le_of_le_one_left (prod_nonneg fun _ _ => kernel_nonneg hp hle _)
  apply prod_le_one₀ (fun _ _ => kernel_nonneg hp hle _)
  intro i _
  have hr := (Complex.abs_re_le_norm (χ (residue m (a i)))).trans_eq (χ.norm_apply _)
  have ht : 0 ≤ 1 - (χ (residue m (a i))).re ^ 2 := by
    nlinarith only [sq_le_sq.mpr (show |(χ (residue m (a i))).re| ≤ |(1 : ℝ)| by simpa using hr)]
  exact sub_le_self _ (mul_nonneg (by positivity) ht)

/-- Normalize the fair-bit mass, retaining the selected middle columns. -/
theorem retained_count
    (a : I → Fin k → ℤ) (e : Split I k r n) (U : Finset (Fin r)) (s : Fin k → ℤ)
    (hphase : ∀ z : I → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖paritySum (residue 2 ∘ a) (residue 2 s) z‖ ≤
        ((Fintype.card (Fin r → Bit) : ℝ) * (Fintype.card (Fin n → Bit) : ℝ)) *
        ((∏ i ∈ U, kernel p (middle e z i)) * ∏ j, kernel p (right e z j))) :
    (2:ℝ)^k * (bitCount a s / 2 ^ Fintype.card I) ≤ returnMass p (retained e U a) := by
  obtain ⟨m, hm, _, hm'⟩ := detects_doubled (retained e U a)
  have : NeZero m := ⟨hm.ne'⟩
  have hb := retained_quotient (p := p) a s (residue 2) (residue m) e U hm'
    (by simpa only [Fintype.card_fun, Bit, ZMod.card] using hphase)
  simp only [Fintype.card_fun, Bit, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hb
  have hi : Fintype.card I = k + (r + n) := by
    rw [← Fintype.card_congr e]
    simp
  calc
    _ ≤ (2:ℝ)^k * (2^r * 2^n * returnMass p (retained e U a) / 2 ^ Fintype.card I) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (by positivity)
    _ = returnMass p (retained e U a) := by
      rw [hi, pow_add, pow_add]
      field_simp

end LazyWalk.Exact
