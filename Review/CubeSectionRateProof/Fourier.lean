module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
/-! # Subset sums of integer vectors with many disjoint bases -/

noncomputable section
namespace CubeRate
open Finset
open scoped Classical

variable {N s : ℕ} [NeZero N] {ι : Type*} [Fintype ι]

/-- The character of `t` at the vector `a`. -/
def chi (t a : Fin s → ZMod N) : ℂ := ZMod.stdAddChar (∑ j, t j * a j)

lemma chi_add (t a b : Fin s → ZMod N) : chi t (a + b) = chi t a * chi t b := by
  simp [chi, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

lemma chi_zero (t : Fin s → ZMod N) : chi t 0 = 1 := by simp [chi]

lemma chi_sum {κ : Type*} (t : Fin s → ZMod N) (S : Finset κ) (f : κ → Fin s → ZMod N) :
    chi t (∑ i ∈ S, f i) = ∏ i ∈ S, chi t (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha, chi_add, ih]

lemma chi_nsmul (t a : Fin s → ZMod N) (n : ℕ) : chi t (n • a) = chi t a ^ n := by
  induction n with
  | zero => simp [chi_zero]
  | succ n ih => rw [succ_nsmul, chi_add, ih, pow_succ]

lemma chi_norm (t a : Fin s → ZMod N) : ‖chi t a‖ = 1 := by
  simp [chi]

lemma chi_neg_mul (t a : Fin s → ZMod N) : chi t (-a) * chi t a = 1 := by
  rw [← chi_add]; simp [chi_zero]

lemma chi_orth (a : Fin s → ZMod N) :
    ∑ t : Fin s → ZMod N, chi t a = if a = 0 then (N:ℂ)^s else 0 := by
  have h1 : ∀ t : Fin s → ZMod N, chi t a = ∏ j, ZMod.stdAddChar (t j * a j) := by
    intro t
    unfold chi
    generalize (univ : Finset (Fin s)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert b S hb ih => rw [sum_insert hb, prod_insert hb, AddChar.map_add_eq_mul, ih]
  simp_rw [h1]
  have h2 := (Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset (ZMod N)))
    (fun j x => (ZMod.stdAddChar (x * a j) : ℂ))).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  split_ifs with h
  · subst h; simp [ZMod.card]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (by rw [ite_eq_right (by simpa using hj)]; simp)

/-- Half the norm of `1 + χ`. -/
def hf (t a : Fin s → ZMod N) : ℝ := ‖1 + chi t a‖ / 2

lemma hf_nonneg (t a : Fin s → ZMod N) : 0 ≤ hf t a := by unfold hf; positivity

lemma hf_le (t a : Fin s → ZMod N) : hf t a ≤ 1 := by
  have := norm_add_le (1:ℂ) (chi t a)
  rw [chi_norm, norm_one] at this
  unfold hf; linarith

/-- Even powers expand into characters. -/
lemma hf_pow (t a : Fin s → ZMod N) (m : ℕ) :
    ((hf t a ^ (2*m) : ℝ) : ℂ) =
      ∑ i ∈ range (2*m+1), ((2*m).choose i : ℂ) / 2^(2*m) * chi t (((i:ℤ) - m) • a) := by
  have h0 : ((‖1 + chi t a‖^2 : ℝ) : ℂ) = chi t (-a) * (1 + chi t a)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    have hc : (starRingEnd ℂ) (chi t a) = chi t (-a) := by
      have h := chi_neg_mul t a
      have h' : (starRingEnd ℂ) (chi t a) * chi t a = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, chi_norm]; simp
      have hne : chi t a ≠ 0 := by
        intro h0; rw [h0] at h; simp at h
      exact mul_right_cancel₀ hne (h'.trans h.symm)
    rw [map_add, map_one, hc]
    linear_combination (-1 : ℂ) * (1 + chi t a) * (chi_neg_mul t a)
  have h1 : ((hf t a ^ (2*m) : ℝ) : ℂ) = chi t (-a)^m * (1 + chi t a)^(2*m) / 2^(2*m) := by
    unfold hf
    rw [div_pow, pow_mul, Complex.ofReal_div, Complex.ofReal_pow, h0, mul_pow, ← pow_mul]
    push_cast
    ring
  rw [h1, add_comm (1:ℂ), add_pow, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h2 : chi t (((i:ℤ) - m) • a) = chi t (-a)^m * chi t a ^ i := by
    rw [← chi_nsmul, ← chi_nsmul, ← chi_add]
    congr 1
    simp [sub_smul]
    abel
  rw [h2]
  simp
  ring

/-- A power mean over all characters, for one basis. -/
lemma basis_mean (m : ℕ) (v : Fin s → Fin s → ZMod N)
    (hv : ∀ c : Fin s → ℤ, (∀ j, |c j| ≤ m) → ∑ j, c j • v j = 0 → c = 0) :
    ∑ t : Fin s → ZMod N, ∏ j, hf t (v j) ^ (2*m) =
      (N:ℝ)^s * (((2*m).choose m : ℝ) / 2^(2*m))^s := by
  have h : ((∑ t : Fin s → ZMod N, ∏ j, hf t (v j) ^ (2*m) : ℝ) : ℂ) =
      (((N:ℝ)^s * (((2*m).choose m : ℝ) / 2^(2*m))^s : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_prod, hf_pow]
    simp_rw [Finset.prod_univ_sum]
    rw [sum_comm]
    have h2 : ∀ κ ∈ Fintype.piFinset (fun _ : Fin s => range (2*m+1)),
        ∑ t : Fin s → ZMod N, ∏ j, ((2*m).choose (κ j) : ℂ) / 2^(2*m) * chi t (((κ j:ℤ) - m) • v j)
        = if κ = fun _ => m then (∏ _j : Fin s, ((2*m).choose m : ℂ) / 2^(2*m)) * (N:ℂ)^s else 0 := by
      intro κ hκ
      simp_rw [prod_mul_distrib, ← chi_sum, ← mul_sum, chi_orth]
      split_ifs with h3 h4 h4
      · subst h4; rfl
      · exfalso
        apply h4
        have h5 := hv (fun j => (κ j : ℤ) - m) (fun j => by
          have := mem_range.mp (Fintype.mem_piFinset.mp hκ j)
          rw [abs_le]; constructor <;> omega) h3
        funext j
        have := congrFun h5 j
        simp at this
        omega
      · exfalso
        apply h3
        subst h4
        simp
      · simp
    rw [sum_congr rfl h2, sum_ite_eq', ite_eq_left]
    · push_cast
      simp
      ring
    · exact Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (by omega)
  exact_mod_cast h

/-- The number of subsets with a given sum, modulo `N`. -/
lemma hits_le (v : ι → Fin s → ZMod N) (u : Fin s → ZMod N) {m : ℕ} (hm : 0 < m)
    (B : Fin (2*m) → Fin s → ι) (hB : Function.Injective (fun p : Fin (2*m) × Fin s => B p.1 p.2))
    (hv : ∀ b, ∀ c : Fin s → ℤ, (∀ j, |c j| ≤ m) → ∑ j, c j • v (B b j) = 0 → c = 0) :
    (#((univ : Finset (Finset ι)).filter fun x => ∑ i ∈ x, v i = u) : ℝ) ≤
      (((2*m).choose m : ℝ) / 2^(2*m))^s * 2^(Fintype.card ι) := by
  have hN : (0:ℝ) < (N:ℝ)^s := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) s
  have key : ((N:ℂ)^s * #((univ : Finset (Finset ι)).filter fun x => ∑ i ∈ x, v i = u)) =
      ∑ t : Fin s → ZMod N, chi t (-u) * ∏ i, (1 + chi t (v i)) := by
    have h1 : ∀ t : Fin s → ZMod N, chi t (-u) * ∏ i, (1 + chi t (v i)) =
        ∑ x : Finset ι, chi t (∑ i ∈ x, v i - u) := by
      intro t
      rw [prod_one_add, powerset_univ, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← chi_sum, ← chi_add]
      congr 1; abel
    simp_rw [h1]
    rw [sum_comm]
    simp_rw [chi_orth, sub_eq_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h2 : (N:ℝ)^s * #((univ : Finset (Finset ι)).filter fun x => ∑ i ∈ x, v i = u) ≤
      ∑ t : Fin s → ZMod N, 2^(Fintype.card ι) * ∏ i, hf t (v i) := by
    have h3 : (N:ℝ)^s * #((univ : Finset (Finset ι)).filter fun x => ∑ i ∈ x, v i = u) =
        ‖(N:ℂ)^s * #((univ : Finset (Finset ι)).filter fun x => ∑ i ∈ x, v i = u)‖ := by
      simp
    rw [h3, key]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => le_of_eq ?_)
    rw [norm_mul, chi_norm, one_mul, norm_prod]
    unfold hf
    rw [prod_div_distrib, prod_const, card_univ]
    field_simp
  have hM : (0:ℝ) < ((2*m : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*m)
  have h4 : ∀ t : Fin s → ZMod N, ∏ i, hf t (v i) ≤
      ∑ b : Fin (2*m), (1/((2*m:ℕ):ℝ)) * ∏ j, hf t (v (B b j)) ^ (2*m) := by
    intro t
    have h5 : ∏ i, hf t (v i) ≤ ∏ b : Fin (2*m), ∏ j, hf t (v (B b j)) := by
      rw [← Fintype.prod_prod_type' (fun b j => hf t (v (B b j)))]
      rw [← prod_image (s := univ) (g := fun p : Fin (2*m) × Fin s => B p.1 p.2)
        (f := fun i => hf t (v i)) (fun a _ b _ h => hB h)]
      exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun i _ => hf_nonneg _ _)
        (fun i _ _ => hf_le _ _)
    refine h5.trans ?_
    have h6 := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin (2*m) => 1/((2*m:ℕ):ℝ))
      (fun b => ∏ j, hf t (v (B b j)) ^ (2*m)) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun b _ => prod_nonneg fun j _ => pow_nonneg (hf_nonneg _ _) _)
    refine le_trans (le_of_eq (prod_congr rfl fun b _ => ?_)) h6
    rw [prod_pow, one_div, Real.pow_rpow_inv_natCast (prod_nonneg fun j _ => hf_nonneg _ _)
      (by omega)]
  have h7 : ∑ t : Fin s → ZMod N, 2^(Fintype.card ι) * ∏ i, hf t (v i) ≤
      2^(Fintype.card ι) * ((N:ℝ)^s * (((2*m).choose m : ℝ) / 2^(2*m))^s) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun t _ => h4 t).trans (le_of_eq ?_)) (by positivity)
    rw [sum_comm]
    simp_rw [← mul_sum, basis_mean m _ (hv _)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h8 := h2.trans h7
  have h9 : (N:ℝ)^s * #((univ : Finset (Finset ι)).filter fun x => ∑ i ∈ x, v i = u) ≤
      (N:ℝ)^s * ((((2*m).choose m : ℝ) / 2^(2*m))^s * 2^(Fintype.card ι)) := by
    refine h8.trans (le_of_eq (by ring))
  exact le_of_mul_le_mul_left h9 hN

end CubeRate
