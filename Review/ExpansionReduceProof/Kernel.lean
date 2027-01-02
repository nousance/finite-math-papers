module

public import Review.ExpansionReduceProof.Rates
public import Review.ExpansionReduceProof.Expose
public import Review.ExpansionInput.Solution
public import Review.ExpansionTermsProof.ReductionKernels
public import Review.ExpansionTermsProof.ReductionRows

@[expose] public section

/-! # The kernel estimate (K) for a sequence of laws -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d N M : ℕ}

/-- The symbols of the statement of (K). -/
def sym : Fin 3 ≃ Option Bool where
  toFun := ![none, some true, some false]
  invFun := fun b => match b with
    | none => 0
    | some true => 1
    | some false => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by rcases b with _ | _ | _ <;> rfl

theorem sym_value (a : Fin 3) : FiniteMath.Review.ExpansionInput.value (sym a) = letter a := by
  fin_cases a <;> rfl

theorem sym_entry (ρ δ : ℝ) (a : Fin 3) :
    FiniteMath.Review.ExpansionInput.entry ρ δ (sym a) = entry ρ δ a := by
  fin_cases a <;> rfl

theorem sym_linear (v : Fin n → ℝ) (y : Fin n → Fin 3) :
    FiniteMath.Review.ExpansionInput.linear v (fun i => sym (y i)) = ∑ i, v i * letter (y i) := by
  unfold FiniteMath.Review.ExpansionInput.linear
  exact sum_congr rfl fun i _ => by rw [sym_value, mul_comm]

theorem sym_atom (ρ δ : ℝ) (v : Fin n → ℝ) (z : ℝ) :
    FiniteMath.Review.ExpansionInput.freshAtom ρ δ v z = rowAtom ρ δ v z := by
  unfold FiniteMath.Review.ExpansionInput.freshAtom rowAtom
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => sym) _ _ fun y => ?_).symm
  change _ = (∏ i, FiniteMath.Review.ExpansionInput.entry ρ δ (sym (y i))) *
    if FiniteMath.Review.ExpansionInput.linear v (fun i => sym (y i)) = z then 1 else 0
  rw [sym_linear, mul_ite, mul_one, mul_zero]
  exact ite_iff Iff.rfl fun _ => Finset.prod_congr rfl fun i _ => (sym_entry ρ δ _).symm

theorem sym_incompressible (α ν : ℝ) (v : Fin n → ℝ) :
    FiniteMath.Review.ExpansionInput.incompressible α ν v ↔
      norm₂ v = 1 ∧ ¬ Compressible α ν v := by
  unfold FiniteMath.Review.ExpansionInput.incompressible Compressible
  refine and_congr (by rw [norm₂, Real.sqrt_eq_one]) ?_
  push Not
  exact Iff.rfl

/-- An incompressible unit vector in the right kernel with a large atom. -/
def Bad (ρ δ α ν η : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ A *ᵥ v = 0 ∧ ∃ z, (1/2 + η) ^ n < rowAtom ρ δ v z

theorem bad_eq (ρ δ α ν η : ℝ) :
    pr ρ δ {x : Draw m n | Bad ρ δ α ν η (real x)} =
      FiniteMath.Review.ExpansionInput.exceptionProbability ρ δ α ν η m n := by
  unfold FiniteMath.Review.ExpansionInput.exceptionProbability
  let e : Draw m n ≃ (Fin m → Fin n → Option Bool) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => sym
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h1 : ∏ i, ∏ j, FiniteMath.Review.ExpansionInput.entry ρ δ (e x i j) =
      ∏ i, ∏ j, entry ρ δ (x i j) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => sym_entry ρ δ _
  rw [h1, mul_ite, mul_one, mul_zero]
  refine ite_iff ?_ fun _ => rfl
  change Bad ρ δ α ν η (real x) ↔ FiniteMath.Review.ExpansionInput.exceptional ρ δ α ν η (e x)
  unfold Bad FiniteMath.Review.ExpansionInput.exceptional
  refine exists_congr fun v => ?_
  rw [sym_incompressible, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [show FiniteMath.Review.ExpansionInput.linear v (e x i) = ∑ j, v j * letter (x i j) from
      sym_linear v (x i)]
    refine iff_of_eq (congrArg (· = (0 : ℝ)) ?_)
    change ∑ j, letter (x i j) * v j = _
    exact sum_congr rfl fun j _ => mul_comm (letter (x i j)) (v j)
  · exact exists_congr fun z => by rw [sym_atom]

variable {ρ δ : ℕ → ℝ}

theorem bounds (h : Regime ρ δ) :
    ∃ T, ∀ w : ℝ, 0 < w → ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n ∧ ρ n ≤ w ∧ (n : ℝ) * δ n ^ 2 ≤ T := by
  obtain ⟨T, hT⟩ := h.bias
  refine ⟨T, fun w hw => ?_⟩
  filter_upwards [h.zero.eventually (ge_mem_nhds hw)] with n hn
  exact ⟨(h.law n).1, hn, hT n⟩

/-- The estimate (K). -/
theorem kernel (h : Regime ρ δ) {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hη : 0 < η) (J : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ N M : ℕ, N ≤ n → n ≤ N + J → M ≤ N → N ≤ M + J →
      pr (ρ n) (δ n) {x : Draw M N | Bad (ρ n) (δ n) α ν η (real x)} ≤ ξ ^ N := by
  obtain ⟨w, hw, -, hK⟩ := FiniteMath.Review.ExpansionInput.kernel_atoms hα hα' hν hν' hη
  obtain ⟨T, hT⟩ := h.bias
  obtain ⟨N₀, -, hN₀⟩ := hK (max T 0) (le_max_right _ _) J ξ hξ
  filter_upwards [h.zero.eventually (ge_mem_nhds hw), eventually_ge_atTop (N₀ + J)] with n hn1 hn2
    N M h1 h2 h3 h4
  rw [bad_eq]
  refine hN₀ N M (by omega) h3 (by omega) _ _ (h.law n).1 hn1 (h.law n).2.2 ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) ((hT n).trans (le_max_left _ _))
  exact_mod_cast h1

/-! ## Lemmas 3 to 5 for a sequence of laws -/

/-- The conditions of Lemma 3 hold for all large `n`. -/
theorem large (h : Regime ρ δ) (d : ℕ) {p : ℝ} (hp : (1/2) ^ d < p) : ∀ᶠ n : ℕ in atTop,
    1/2 ≤ spread (ρ n) (δ n) ∧ (1/2) ^ (d + 1) < atom (ρ n) (δ n) ^ d ∧ atom (ρ n) (δ n) ^ d ≤ p := by
  obtain ⟨w, hw, hlaw⟩ := near_law d hp
  obtain ⟨T, hT⟩ := bounds h
  filter_upwards [hT w hw, FiniteMath.Boundary.Expansion.eventually_bias_le T hw] with n h1 h2
  exact (hlaw _ _ h1.1 h1.2.1 (h2 _ h1.2.2)).2

theorem atom_rate (h : Regime ρ δ) {p : ℝ} (hp : 1/2 < p) : ∀ᶠ n : ℕ in atTop, atom (ρ n) (δ n) ≤ p := by
  filter_upwards [large h 1 (p := p) (by rwa [pow_one])] with n hn
  simpa using hn.2.2

theorem delta_zero (h : Regime ρ δ) : Tendsto δ atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := h.bias
  refine Metric.tendsto_nhds.mpr fun w hw => ?_
  filter_upwards [FiniteMath.Boundary.Expansion.eventually_bias_le T (half_pos hw)] with n hn
  rw [Real.dist_eq, sub_zero]
  linarith [hn _ (hT n)]

/-- Lemma 5. -/
theorem prescribed_seq (h : Regime ρ δ) {c : ℝ} (hc : 1/2 < c) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m i : ℕ, n ≤ m + J → m + i ≤ n →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        pr (ρ n) (δ n) {x : Draw m n | ¬ LinearIndependent ℝ (Sum.elim (real x).row g)} ≤ c ^ n := by
  obtain ⟨T, hT⟩ := bounds h
  obtain ⟨w, hw, hP⟩ := prescribed T hc
  filter_upwards [hP J, hT w hw] with n h1 h2
  exact h1 _ _ h2.1 h2.2.1 h2.2.2

end FiniteMath.Verification.ExpansionReduceSteps
end
