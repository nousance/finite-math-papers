module

public import Review.MarginPairsProof.Words
public import Review.MarginPairsProof.Total

@[expose] public section

/-! # The enumeration theorem in logarithmic form, for equal row sums -/

noncomputable section
namespace MarginPairs
open Finset Filter
open scoped Real Topology

lemma ratio_log {x y δ : ℝ} (hy : 0 < y) (hδ : δ ≤ 1 / 2) (h : |x / y - 1| ≤ δ) :
    0 < x ∧ |Real.log x - Real.log y| ≤ 2 * δ := by
  have d0 := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have r0 : 0 < x / y := by linarith
  have x0 : 0 < x := (div_pos_iff_of_pos_right hy).1 r0
  refine ⟨x0, ?_⟩
  rw [← Real.log_div x0.ne' hy.ne']
  have u := Real.log_le_sub_one_of_pos r0
  have l := Real.one_sub_inv_le_log_of_pos r0
  have i : (x / y)⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ r0]
    nlinarith
  rw [abs_le]; constructor <;> linarith

lemma log_ratio {x y ε δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 < δ) (he : ε ≤ min (δ / 2) (1 / 2))
    (h : |Real.log x - Real.log y| ≤ ε) : |x / y - 1| ≤ δ := by
  have e0 := (abs_nonneg _).trans h
  have e1 : ε ≤ δ / 2 := he.trans (min_le_left _ _)
  have e2 : ε ≤ 1 / 2 := he.trans (min_le_right _ _)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [← Real.log_div hx.ne' hy.ne'] at h1 h2
  have r0 : 0 < x / y := by positivity
  have a1 := Real.log_le_sub_one_of_pos r0
  have a2 := Real.one_sub_inv_le_log_of_pos r0
  have b : (x / y)⁻¹ ≥ 1 - ε := by linarith
  have b' : x / y * (1 - ε) ≤ 1 := by
    calc _ ≤ x / y * (x / y)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ r0.ne'
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

set_option maxHeartbeats 800000 in
theorem enum_log (cgm : DenseEnumeration) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η) (hδ : 0 < δ)
    (S : ℕ) : ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → lam * m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (a : ℕ) (t : Fin n → ℕ), (a : ℝ) = p * n → ∑ j, t j = m * a →
        (∀ j, |(t j : ℝ) - p * m| ≤ S) →
          0 < tables (fun _ : Fin m => a) t ∧
          |Real.log (tables (fun _ : Fin m => a) t) - (-Real.log ((m * n).choose (m * a)) +
            m * Real.log (n.choose a) + ∑ j, Real.log (m.choose (t j)) - 1 / 2)| ≤ δ := by
  obtain ⟨θ, hθ, H⟩ := cgm lam η hl hη
  obtain ⟨n₁, h1⟩ := H S (min (δ / 4) (1 / 2)) (by positivity)
  obtain ⟨n₂, h2⟩ := exists_nat_ge ((1 + S / η + S ^ 2 / (η * (1 / 2)) / δ) / lam)
  refine ⟨max n₁ (max n₂ 1), ?_⟩
  intro m n hn hm hm' p p1 p2 a t ha ht dt
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have big : (1 : ℝ) + S / η + S ^ 2 / (η * (1 / 2)) / δ ≤ m := by
    rw [div_le_iff₀ hl] at h2
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    nlinarith
  have b1 : (0 : ℝ) ≤ S / η := by positivity
  have b2 : (0 : ℝ) ≤ S ^ 2 / (η * (1 / 2)) / δ := by positivity
  have m1 : (1 : ℝ) ≤ m := by linarith
  have m0 : (0 : ℝ) < m := by linarith
  have Sm : (S : ℝ) ≤ η * m := by
    have : (S : ℝ) / η ≤ m := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have tm : ∀ j, t j ≤ m := by
    intro j
    have : (t j : ℝ) ≤ m := by
      have := (abs_le.1 (dt j)).2
      have : η * m ≤ (1 - p) * m := by gcongr; linarith
      linarith
    exact_mod_cast this
  have hs : ∑ _i : Fin m, a = m * a := by simp
  have R := h1 m n (by omega) hm hm' p p1 p2 (fun _ => a) t (by simp; rw [ha]; ring) (by rw [ht, hs])
    (fun i => by
      rw [ha, sub_self, abs_zero]; positivity)
    (fun j => (dt j).trans (by
      have : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 + θ) := Real.one_le_rpow m1 (by positivity)
      nlinarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]))
  have c1 : (0 : ℝ) < (m * n).choose (m * a) := by
    exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_left m an)
  have c2 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have c3 : ∀ j, (0 : ℝ) < m.choose (t j) := fun j => by exact_mod_cast Nat.choose_pos (tm j)
  have c4 : 0 < ∏ j, (m.choose (t j) : ℝ) := prod_pos fun j _ => c3 j
  have v := MarginCost.variance_lower hη p1 p2
  have v0 : 0 < p * (1 - p) := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (∑ j, ((t j : ℝ) - p * m) ^ 2) / (p * (1 - p) * m * n) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Q1 : Q ≤ δ := by
    rw [hQ, div_le_iff₀ (by positivity)]
    have s1 : ∑ j, ((t j : ℝ) - p * m) ^ 2 ≤ n * (S : ℝ) ^ 2 := by
      calc _ ≤ ∑ _j : Fin n, (S : ℝ) ^ 2 := sum_le_sum fun j _ => sq_le_sq' (abs_le.1 (dt j)).1 (abs_le.1 (dt j)).2
        _ = _ := by simp
    have s2 : (S : ℝ) ^ 2 / (η * (1 / 2)) / δ ≤ m := by linarith
    rw [div_div, div_le_iff₀ (by positivity)] at s2
    calc _ ≤ n * (S : ℝ) ^ 2 := s1
      _ ≤ n * (m * (η * (1 / 2) * δ)) := by gcongr
      _ ≤ n * (m * (p * (1 - p) * δ)) := by gcongr
      _ = _ := by ring
  have pe : predicted p (fun _ : Fin m => a) t = ((m * n).choose (m * a) : ℝ)⁻¹ * (n.choose a : ℝ) ^ m *
      (∏ j, (m.choose (t j) : ℝ)) * Real.exp (-(1 / 2) * (1 - Q)) := by
    unfold predicted
    rw [← hQ, hs]
    simp [ha]
  rw [pe] at R
  have pp : 0 < ((m * n).choose (m * a) : ℝ)⁻¹ * (n.choose a : ℝ) ^ m *
      (∏ j, (m.choose (t j) : ℝ)) * Real.exp (-(1 / 2) * (1 - Q)) := by positivity
  obtain ⟨r1, r2⟩ := ratio_log pp (min_le_right _ _) R
  refine ⟨by exact_mod_cast r1, ?_⟩
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_exp,
    Real.log_prod fun j _ => (c3 j).ne'] at r2
  have m4 : min (δ / 4) (1 / 2 : ℝ) ≤ δ / 4 := min_le_left _ _
  obtain ⟨r3, r4⟩ := abs_le.1 r2
  rw [abs_le]
  constructor <;> linarith

end MarginPairs
