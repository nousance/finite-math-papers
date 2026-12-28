module

public import Review.CorankFastProof.Collect
public import Review.CorankFastProof.Delete

@[expose] public section

/-! # Unrolling the deletions -/

noncomputable section
namespace CorankFast
open Finset Sparse Matrix SignRank
open scoped BigOperators Classical

variable {u v : ℕ} (K : Type*) [Field K]

/-- Deficiency at least `k` without any list from the collection in the kernel. -/
def spare (u v N k : ℕ) : ℝ := prob fun A : Square N => k ≤ N - (bits K A).rank ∧
  ∀ d, 1 ≤ d → d ≤ k → ∀ w ∈ lists N k u v d, ¬ ∀ j, Kills A (w j)

theorem recurrence_lists (N k : ℕ) (hkN : k ≤ N) :
    tail K N k ≤ spare K u v N k + ∑ d ∈ Icc 1 k,
      #(lists N k u v d) * (tail K (N-d) (k-d) / 2^forcedBits (N-d) d) := by
  let S := (Icc 1 k).sigma fun d => lists N k u v d
  let E (a : Σ d, Fin d → Vec N) (A : Square N) :=
    (∀ j, Kills A (a.2 j)) ∧ k ≤ N - (bits K A).rank
  have h := pr_sum (P := fun A : Square N => k ≤ N - (bits K A).rank)
    (Q := fun A : Square N => k ≤ N - (bits K A).rank ∧
      ∀ d, 1 ≤ d → d ≤ k → ∀ w ∈ lists N k u v d, ¬ ∀ j, Kills A (w j)) (E := E) S (by
    intro A hA
    by_cases hn : ∀ d, 1 ≤ d → d ≤ k → ∀ w ∈ lists N k u v d, ¬ ∀ j, Kills A (w j)
    · exact Or.inl ⟨hA, hn⟩
    · push Not at hn
      obtain ⟨d, h1, h2, w, hw, hk⟩ := hn
      exact Or.inr ⟨⟨d, w⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hw⟩, hk, hA⟩)
  rw [← GraphLaw.prob_eq_pr, ← GraphLaw.prob_eq_pr] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [sum_sigma]
  apply sum_le_sum
  intro d hd
  obtain ⟨h1, h2⟩ := mem_Icc.mp hd
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro w hw
  rw [← GraphLaw.prob_eq_pr]
  have hli := (mem_filter.mp hw).2.1
  clear hw h
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (h2.trans hkN)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact delete K d w hli

lemma powers (k : ℕ) : 1 + ∑ d ∈ Icc 1 k, (2:ℝ)^(k-d) = 2^k := by
  have h : ∑ d ∈ Icc 1 k, (2:ℝ)^(k-d) = ∑ i ∈ range k, (2:ℝ)^i := by
    refine sum_nbij' (fun d => k-d) (fun i => k-i) (fun d hd => ?_) (fun d hd => ?_)
      (fun d hd => ?_) (fun d hd => ?_) (fun _ _ => rfl) <;>
      simp only [mem_Icc, mem_range] at hd ⊢ <;> omega
  rw [h, geom_sum_eq (by norm_num)]
  norm_num

theorem unroll (hu : 16 ≤ u) (hv : u ≤ 2^v) (hv0 : 4 ≤ v)
    (hspare : ∀ N k, 1 ≤ k → 2^64*u^2*v + k ≤ N → 2^55*u*k ≤ N →
      spare K u v N k ≤ (2:ℝ)^(-(1-4/(u:ℝ))*N*k)) (k : ℕ) :
    ∀ N, 2^64*u^2*v + k ≤ N → 2^55*u*k ≤ N →
      tail K N k ≤ 2^k * (2:ℝ)^(-(1-4/(u:ℝ))*((N:ℝ)-k)*k) := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hθ : 4/(u:ℝ) ≤ 1/4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hθ0 : 0 ≤ 4/(u:ℝ) := by positivity
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N h1 h2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [tail_zero]
  set E : ℝ := (2:ℝ)^(-(1-4/(u:ℝ))*((N:ℝ)-k)*k) with hE
  have hE0 : 0 < E := by positivity
  have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : spare K u v N k ≤ E := by
    refine (hspare N k hk h1 h2).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : 0 ≤ (1-4/(u:ℝ))*k*k := by
      have : 0 ≤ 1-4/(u:ℝ) := by linarith
      positivity
    nlinarith
  refine (recurrence_lists K (u := u) (v := v) N k (by omega)).trans ?_
  rw [← powers k, add_mul, one_mul, sum_mul]
  refine add_le_add h0 (sum_le_sum fun d hd => ?_)
  obtain ⟨hd1, hdk⟩ := mem_Icc.mp hd
  have hdN : d ≤ N := by omega
  have hi := ih (k-d) (by omega) (N-d) (by omega) (by
    have : 2^55*u*(k-d) + d ≤ 2^55*u*k := by
      have h3 : 2^55*u*(k-d) + 2^55*u*d = 2^55*u*k := by rw [← mul_add, Nat.sub_add_cancel hdk]
      have h4 : d ≤ 2^55*u*d := Nat.le_mul_of_pos_left d (by omega)
      omega
    omega)
  have hc := lists_card (N := N) hu hv hv0 hd1 hdk h2
  have hf := forcedBits_eq (N-d) d
  rw [Nat.sub_add_cancel hdN] at hf
  calc (#(lists N k u v d) : ℝ) * (tail K (N-d) (k-d) / 2^forcedBits (N-d) d) ≤
      (2:ℝ)^((N:ℝ)*d/u) * (2^(k-d) * (2:ℝ)^(-(1-4/(u:ℝ))*(((N-d : ℕ):ℝ)-((k-d : ℕ):ℝ))*((k-d : ℕ):ℝ)) /
        2^forcedBits (N-d) d) := by
        apply mul_le_mul hc (div_le_div_of_nonneg_right hi (by positivity))
          (div_nonneg (tail_nonneg K _ _) (by positivity)) (by positivity)
    _ = 2^(k-d) * (2:ℝ)^((N:ℝ)*d/u + -(1-4/(u:ℝ))*(((N-d : ℕ):ℝ)-((k-d : ℕ):ℝ))*((k-d : ℕ):ℝ) -
        forcedBits (N-d) d) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast]; ring
    _ ≤ 2^(k-d) * E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_sub hdN, Nat.cast_sub hdk]
        have hdR : (0:ℝ) ≤ d := Nat.cast_nonneg d
        have hdk' : (d:ℝ) ≤ k := by exact_mod_cast hdk
        have h3 : 2^55*(u:ℝ)*k ≤ N := by exact_mod_cast h2
        have h4 : (k:ℝ) ≤ 1/u*N := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
          nlinarith [mul_nonneg (show (0:ℝ) ≤ u by linarith) hkR]
        have e1 : (N:ℝ)*d/u = 1/u*N*d := by ring
        have e2 : 4/(u:ℝ) = 4*(1/u) := by ring
        have hq : 0 ≤ 1/(u:ℝ) := by positivity
        rw [e2] at hθ
        rw [e1, e2]
        clear hE hE0 h0 hi hc ih hspare hθ0 e1 e2 E
        generalize 1/(u:ℝ) = q at *
        have h5 := mul_le_mul_of_nonneg_right h4 hdR
        have h6 := mul_le_mul_of_nonneg_right hdk' hdR
        have h7 : 0 ≤ (1-4*q)*k*d := mul_nonneg (mul_nonneg (by linarith) hkR) hdR
        nlinarith

/-- The final form for the range of few missing dimensions. -/
theorem tail_small (hu : 16 ≤ u) (hv : u ≤ 2^v) (hv0 : 4 ≤ v)
    (hspare : ∀ N k, 1 ≤ k → 2^64*u^2*v + k ≤ N → 2^55*u*k ≤ N →
      spare K u v N k ≤ (2:ℝ)^(-(1-4/(u:ℝ))*N*k)) {N k : ℕ}
    (h1 : 2^64*u^2*v + k ≤ N) (h2 : 2^55*u*k ≤ N) :
    tail K N k ≤ (2:ℝ)^(-(1-5/(u:ℝ))*N*k) := by
  refine (unroll K hu hv hv0 hspare k N h1 h2).trans ?_
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : 2^55*(u:ℝ)*k ≤ N := by exact_mod_cast h2
  have h4 : 2*u ≤ N := by
    have : u ≤ u^2*v := (Nat.le_self_pow two_ne_zero u).trans (Nat.le_mul_of_pos_right _ (by omega))
    have : 2^64*(u^2*v) = 2^64*u^2*v := by ring
    omega
  have h5 : 2*(u:ℝ) ≤ N := by exact_mod_cast h4
  have h6 : (k:ℝ) + 1 ≤ 1/u*N := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ u by linarith) hkR]
  have e2 : 4/(u:ℝ) = 4*(1/u) := by ring
  have e3 : 5/(u:ℝ) = 5*(1/u) := by ring
  have hq : 0 ≤ 1/(u:ℝ) := by positivity
  rw [e2, e3]
  generalize 1/(u:ℝ) = q at *
  have h7 := mul_le_mul_of_nonneg_right h6 hkR
  have h8 : 0 ≤ q*k*k := by positivity
  nlinarith

end CorankFast
