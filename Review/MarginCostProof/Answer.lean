module

public import Review.MarginCostProof.Integral
public import Review.MarginCostProof.Inversion
public import Review.MarginCostProof.Local
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The probability of the line sums -/

noncomputable section
namespace MarginCost.Answer
open Finset MeasureTheory Filter
open scoped Real Topology Classical

def prob {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) : ℝ :=
  ∑ Y : Fin M → Fin n → Bool,
    if (∀ i, #{j | Y i j = true} = r i) ∧ ∀ j, #{i | Y i j = true} = t j then
      ∏ i, ∏ j, if Y i j then p else 1 - p else 0

def B (p : ℝ) (M n : ℕ) : ℝ :=
  (2 * π * (p * (1 - p)) * M) ^ (-(n : ℝ) / 2) * (2 * π * (p * (1 - p)) * n) ^ (-(M : ℝ) / 2)

lemma ones {ι : Type*} [Fintype ι] (x : ι → Bool) : #{j | x j = true} = ∑ j, (x j).toNat := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun j _ => by cases x j <;> simp

lemma prob_eq_restricted {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) :
    prob p r t = restricted (fun _ c => ∏ i, (if c i then p else 1 - p)) r t := by
  unfold prob restricted
  rw [← (Equiv.piComm (fun (_ : Fin n) (_ : Fin M) => Bool)).sum_comp]
  apply sum_congr rfl
  intro Z _
  simp only [ones, Equiv.piComm_apply]
  exact if_congr Iff.rfl Finset.prod_comm rfl

lemma B_eq (p : ℝ) (M n : ℕ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : B p M n = norma p M n := by
  have v : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  have pi0 := Real.pi_pos
  have one : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → x ^ (-(k : ℝ) / 2) = (Real.sqrt x)⁻¹ ^ k := by
    intro x k hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1; ring
  unfold B norma width
  rw [one _ _ (by positivity), one _ _ (by positivity)]

theorem phase_integral {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∫ y : Fin M → T, (Psi p y + 2 * (M : ℝ) ^ (-10 : ℤ)) ^ n ≤ B p M n * Real.exp (ε * n) := by
  obtain ⟨M₀, h⟩ := integral_extra hη hε
  refine ⟨M₀, fun M n h1 h2 p p1 p2 => ?_⟩
  rw [B_eq p M n (by linarith) (by linarith), mul_comm (norma p M n)]
  have := h M n h1 h2 p p1 p2
  have z : (M : ℝ) ^ (-10 : ℤ) = ((M : ℝ) ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [z]
  exact this

theorem cost_upper {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (r : Fin M → ℕ) (t : Fin n → ℕ), prob p r t ≤ B p M n * Real.exp (ε * n) := by
  obtain ⟨M₀, h⟩ := integral_rate hη hε
  refine ⟨M₀, fun M n h1 h2 p p1 p2 r t => ?_⟩
  rw [prob_eq_restricted, B_eq p M n (by linarith) (by linarith), mul_comm (norma p M n)]
  exact (bits_le p r t).trans (h M n h1 h2 p p1 p2)

/-- All tables with the same line sums have the same weight. -/
lemma prob_count {M n a : ℕ} (p : ℝ) (t : Fin n → ℕ) :
    prob p (fun _ : Fin M => a) t = count M a t * ∏ j, (p ^ t j * (1 - p) ^ (M - t j)) := by
  unfold prob count
  rw [sum_mul]
  apply sum_congr rfl
  intro Y _
  simp only [ones]
  have l : ((∀ i, ∑ j, (Y i j).toNat = a) ∧ ∀ j, ∑ i, (Y i j).toNat = t j) ↔
      HasSums Y (fun _ => a) t := Iff.rfl
  refine (if_congr l rfl rfl).trans ?_
  by_cases h : HasSums Y (fun _ => a) t
  · rw [ite_eq_left h, ite_eq_left h, one_mul, Finset.prod_comm]
    apply prod_congr rfl
    intro j _
    rw [← h.2 j]
    have c : M - ∑ i, (Y i j).toNat = ∑ i, (!Y i j).toNat := by
      have : ∑ i, (Y i j).toNat + ∑ i, (!Y i j).toNat = M := by
        rw [← sum_add_distrib]
        calc _ = ∑ _i : Fin M, 1 := sum_congr rfl fun i _ => by cases Y i j <;> rfl
          _ = M := by simp
      omega
    rw [c, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases Y i j <;> simp
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

theorem exact_lower {M n a : ℕ} (ha : 0 < a) (han : a < n) (t : Fin n → ℕ)
    (ht : ∀ j, t j ≤ M) (hs : ∑ j, t j = a * M) {p : ℝ} (hp : p = a / n) :
    (n.choose a * p ^ a * (1 - p) ^ (n - a)) ^ M *
        ∏ j, ((M.choose (t j) : ℝ) * p ^ t j * (1 - p) ^ (M - t j)) ≤
      prob p (fun _ : Fin M => a) t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast ha.trans han
  have q : 1 - p = (n - a : ℕ) / n := by
    rw [hp, Nat.cast_sub han.le]; field_simp
  have c : (n.choose a * p ^ a * (1 - p) ^ (n - a) : ℝ) = central n a := by
    rw [q, hp]; rfl
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have q0 : 0 ≤ 1 - p := by rw [q]; positivity
  rw [c, prob_count p t]
  calc _ = (central n a ^ M * ∏ j, (M.choose (t j) : ℝ)) * ∏ j, (p ^ t j * (1 - p) ^ (M - t j)) := by
        rw [mul_assoc, ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right (count_lower ha han M t ht hs)
        exact prod_nonneg fun _ _ => by positivity

theorem cost_lower {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a : ℕ, (a : ℝ) = p * n → ∀ t : Fin n → ℕ, ∑ j, t j = a * M →
        (∀ j, |(t j : ℝ) - p * M| ≤ δ * Real.sqrt M) →
          B p M n * Real.exp (-(ε * n)) ≤ prob p (fun _ : Fin M => a) t := by
  obtain ⟨δ, d0, M₀, h0⟩ := local_rate hη (half_pos hε)
  obtain ⟨N₀, h1⟩ := central_rate hη (half_pos hε)
  refine ⟨δ, d0, max (max M₀ N₀) 1, ?_⟩
  intro M n hM hn p p1 p2 a ha t hs ht
  have m0 : 0 < M := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mn : (M : ℝ) ≤ n := by exact_mod_cast hn
  have pn : p = a / n := by rw [ha]; field_simp
  have pp : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have a0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [ha]; positivity
    exact_mod_cast this
  have an : a < n := by
    have : (a : ℝ) < n := by rw [ha]; nlinarith
    exact_mod_cast this
  have Wm := width_pos hη p1 p2 m0
  have Wn := width_pos hη p1 p2 (by omega : 0 < n)
  have L := fun j => h0 M (t j) (by omega) p p1 p2 (ht j)
  have C := h1 n a (by omega) (by rw [ha]; gcongr) (by rw [ha]; gcongr)
  rw [← pn] at C
  have q : 1 - p = (n - a : ℕ) / n := by
    rw [pn, Nat.cast_sub an.le]; field_simp
  have c : (n.choose a * p ^ a * (1 - p) ^ (n - a) : ℝ) = central n a := by
    rw [q, pn]; rfl
  refine le_trans ?_ (exact_lower a0 an t (fun j => (L j).1) hs pn)
  rw [c, B_eq p M n pp.le (by linarith)]
  calc norma p M n * Real.exp (-(ε * n))
      ≤ norma p M n * (Real.exp (-(ε / 2)) ^ M * Real.exp (-(ε / 2)) ^ n) := by
        have := norma_nonneg p M n
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        gcongr
        have : ε * M ≤ ε * n := by gcongr
        linarith
    _ = (Real.exp (-(ε / 2)) * (width p n)⁻¹) ^ M * (Real.exp (-(ε / 2)) * (width p M)⁻¹) ^ n := by
        unfold norma; rw [mul_pow, mul_pow]; ring
    _ ≤ central n a ^ M * ∏ j, ((M.choose (t j) : ℝ) * p ^ t j * (1 - p) ^ (M - t j)) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) C M) _ (by positivity)
          (pow_nonneg (by unfold central; positivity) _)
        calc _ = ∏ _j : Fin n, (Real.exp (-(ε / 2)) * (width p M)⁻¹) := by simp
          _ ≤ _ := by
              apply prod_le_prod₀ fun _ _ => by positivity
              intro j _
              rw [mul_assoc]
              exact (L j).2

theorem regular_cost {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * M →
        B p M n * Real.exp (-(ε * n)) ≤ prob p (fun _ : Fin M => a) (fun _ : Fin n => c) ∧
        prob p (fun _ : Fin M => a) (fun _ : Fin n => c) ≤ B p M n * Real.exp (ε * n) := by
  obtain ⟨M₀, h0⟩ := cost_upper hη hε
  obtain ⟨δ, d0, M₁, h1⟩ := cost_lower hη hε
  refine ⟨max M₀ M₁, fun M n hM hn p p1 p2 a c ha hc => ⟨?_, ?_⟩⟩
  · apply h1 M n (by omega) hn p p1 p2 a ha
    · have : ((n * c : ℕ) : ℝ) = (a * M : ℕ) := by push_cast; rw [ha, hc]; ring
      simpa using (by exact_mod_cast this : n * c = a * M)
    · intro j
      rw [hc]; simp; positivity
  · exact h0 M n (by omega) hn p p1 p2 _ _

end MarginCost.Answer
