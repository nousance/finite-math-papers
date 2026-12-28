module

public import Review.MarginCostProof.Local
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-! # One column after a few rows have been prescribed

The quotient of the two binomial coefficients of a column, with an error of order 1/m². -/

noncomputable section
namespace MarginPairs
open Finset Filter
open scoped Real

/-- The deviation of the number of ones in a column from its mean. -/
def dev {s : ℕ} (p : ℝ) (x : Fin s → Bool) : ℝ := ∑ i, (((x i).toNat : ℝ) - p)

lemma dev_abs {s : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : Fin s → Bool) : |dev p x| ≤ s := by
  calc _ ≤ ∑ i : Fin s, |((x i).toNat : ℝ) - p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin s, 1 := by
        apply sum_le_sum; intro i _
        cases x i <;> simp [abs_le] <;> constructor <;> linarith
    _ = s := by simp

lemma log_one_add_near {z : ℝ} (h : |z| ≤ 1 / 2) : |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have z0 : 0 < 1 + z := by linarith
  have u := Real.log_le_sub_one_of_pos z0
  have l := Real.one_sub_inv_le_log_of_pos z0
  have e : 1 - (1 + z)⁻¹ = z - z ^ 2 * (1 + z)⁻¹ := by field_simp; ring
  have i : (1 + z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ z0 (by norm_num)]; linarith
  have : z ^ 2 * (1 + z)⁻¹ ≤ z ^ 2 * 2 := by gcongr
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

/-- One factor of the quotient, at height N, for a deviation d of the column sum. -/
lemma factor_near {η p d : ℝ} (hη : 0 < η) (hp : η ≤ p) {S N : ℕ} (hd : |d| ≤ S)
    (hN : 2 * S ≤ η * N) (hN0 : 0 < N) {m : ℕ} (hNm : N ≤ m) (hm : m ≤ N + S) (h2 : m ≤ 2 * N) :
    0 < p + d / N ∧
    |Real.log (p + d / N) - Real.log p - d / (p * m)| ≤ (8 * S ^ 2 / η ^ 2 + 2 * S ^ 2 / η) / (m : ℝ) ^ 2 := by
  have p0 : 0 < p := by linarith
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN0
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have S0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have z1 : |d / (p * N)| ≤ S / (η * N) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < p * N)]; gcongr
  have z2 : (S : ℝ) / (η * N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have L := log_one_add_near (z1.trans z2)
  have pos : 0 < 1 + d / (p * N) := by have := (abs_le.1 (z1.trans z2)).1; linarith
  have e : p + d / N = p * (1 + d / (p * N)) := by field_simp
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e, Real.log_mul p0.ne' pos.ne']
  have b1 : 2 * (d / (p * N)) ^ 2 ≤ 8 * S ^ 2 / η ^ 2 / (m : ℝ) ^ 2 := by
    have : (d / (p * N)) ^ 2 ≤ (S / (η * N)) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 z1).1]) (abs_le.1 z1).2
    have h3 : (S / (η * N) : ℝ) ≤ S / (η * (m / 2)) := by
      have : (m : ℝ) / 2 ≤ N := by
        have : (m : ℝ) ≤ 2 * N := by exact_mod_cast h2
        linarith
      gcongr
    have h4 : (S / (η * N) : ℝ) ^ 2 ≤ (S / (η * (m / 2))) ^ 2 := by gcongr
    calc _ ≤ 2 * (S / (η * (m / 2)) : ℝ) ^ 2 := by linarith
      _ = _ := by field_simp; ring
  have b2 : |d / (p * N) - d / (p * m)| ≤ 2 * S ^ 2 / η / (m : ℝ) ^ 2 := by
    have nm : (N : ℝ) ≤ m := by exact_mod_cast hNm
    have ms : (m : ℝ) ≤ N + S := by exact_mod_cast hm
    have h2' : (m : ℝ) / 2 ≤ N := by
      have : (m : ℝ) ≤ 2 * N := by exact_mod_cast h2
      linarith
    have e2 : d / (p * N) - d / (p * m) = d * ((m - N) / (p * (N * m))) := by field_simp
    have g0 : 0 ≤ (m - N : ℝ) := by linarith
    have g1 : (m - N : ℝ) ≤ S := by linarith
    rw [e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m - N : ℝ) / (p * (N * m)))]
    calc |d| * ((m - N : ℝ) / (p * (N * m))) ≤ S * (S / (η * (m / 2 * m))) := by gcongr
      _ = _ := by field_simp
  have : Real.log p + Real.log (1 + d / (p * N)) - Real.log p - d / (p * m) =
      (Real.log (1 + d / (p * N)) - d / (p * N)) + (d / (p * N) - d / (p * m)) := by ring
  rw [this, add_div]
  exact (abs_add_le _ _).trans (add_le_add (L.trans b1) b2)

/-- The log of the quotient of the two binomial coefficients of a column, compared with
independent bits and the quadratic correction. -/
def gap {s : ℕ} (p : ℝ) (m : ℕ) (x : Fin s → Bool) : ℝ :=
  (∑ i, (((x i).toNat : ℝ) * Real.log p + (1 - (x i).toNat) * Real.log (1 - p))) +
    (∑ i, (((x i).toNat : ℝ) - p) ^ 2 - dev p x ^ 2) / (2 * (p * (1 - p)) * m)

theorem column_near {η : ℝ} (hη : 0 < η) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m₀ : ℕ, ∀ m c : ℕ, m₀ ≤ m → ∀ p, η ≤ p → p ≤ 1 - η → (c : ℝ) = p * m →
      ∀ x : Fin s → Bool, s ≤ m ∧ ∑ i, (x i).toNat ≤ c ∧ c - ∑ i, (x i).toNat ≤ m - s ∧
        |Real.log ((m - s).choose (c - ∑ i, (x i).toNat)) - Real.log (m.choose c) - gap p m x| ≤
          C / (m : ℝ) ^ 2 := by
  induction s with
  | zero =>
    refine ⟨0, le_rfl, 0, fun m c _ p p1 p2 hc x => ?_⟩
    have : c ≤ m := by
      have : (c : ℝ) ≤ m := by rw [hc]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact_mod_cast this
    simp [gap, dev, this]
  | succ s ih =>
    obtain ⟨C, C0, m₀, h⟩ := ih
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 * s + 1) / η)
    refine ⟨C + (8 * s ^ 2 / η ^ 2 + 2 * s ^ 2 / η), by positivity, max m₀ (N₁ + 2 * s + 2), ?_⟩
    intro m c hm p p1 p2 hc x
    have p0 : 0 < p := by linarith
    have q0 : 0 < 1 - p := by linarith
    obtain ⟨sm, a1, a2, a3⟩ := h m c (by omega) p p1 p2 hc (fun i => x i.castSucc)
    set y : Fin s → Bool := fun i => x i.castSucc with hy
    obtain ⟨N, hN⟩ : ∃ N, m = N + s + 1 := ⟨m - s - 1, by omega⟩
    have big : 2 * (s : ℝ) + 1 ≤ η * (N + 1 : ℕ) := by
      rw [div_le_iff₀ hη] at hN₁
      have : (N₁ : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : N₁ ≤ N + 1)
      nlinarith
    set t := c - ∑ i, (y i).toNat with ht
    have tr : (t : ℝ) = p * (N + 1 : ℕ) - dev p y := by
      rw [ht, Nat.cast_sub a1, hc]
      unfold dev
      rw [sum_sub_distrib, hN]; push_cast
      simp; ring
    have dy := dev_abs p0.le (by linarith) y
    have Nr : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    obtain ⟨dy1, dy2⟩ := abs_le.1 dy
    have t1 : 1 ≤ t := by
      have : (1 : ℝ) ≤ t := by
        rw [tr]
        have : η * (N + 1 : ℕ) ≤ p * (N + 1 : ℕ) := by gcongr
        linarith
      exact_mod_cast this
    have t2 : t + 1 ≤ N + 1 := by
      have : (t : ℝ) + 1 ≤ (N + 1 : ℕ) := by
        rw [tr]
        have : η * (N + 1 : ℕ) ≤ (1 - p) * (N + 1 : ℕ) := by gcongr; linarith
        linarith
      exact_mod_cast this
    have es : m - s = N + 1 := by omega
    have es' : m - (s + 1) = N := by omega
    have hsum : ∑ i, (x i).toNat = ∑ i, (y i).toNat + (x (Fin.last s)).toNat := Fin.sum_univ_castSucc _
    have ct : c - ∑ i, (x i).toNat = t - (x (Fin.last s)).toNat := by omega
    have b1 := Bool.toNat_le (x (Fin.last s))
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [ct, es']
    rw [es] at a3
    have dgap : gap p m x - gap p m y = ((x (Fin.last s)).toNat * Real.log p +
        (1 - (x (Fin.last s)).toNat) * Real.log (1 - p)) -
          dev p y * ((x (Fin.last s)).toNat - p) / (p * (1 - p) * m) := by
      have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      unfold gap dev
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => (((x i).toNat : ℝ) - p) ^ 2),
        Fin.sum_univ_castSucc (f := fun i => (((x i).toNat : ℝ) - p))]
      simp only [hy]
      generalize ∑ i : Fin s, (((x i.castSucc).toNat : ℝ) * Real.log p + _) = A
      generalize ∑ i : Fin s, (((x i.castSucc).toNat : ℝ) - p) = B
      generalize ∑ i : Fin s, (((x i.castSucc).toNat : ℝ) - p) ^ 2 = D
      field_simp
      ring
    have posN : (0 : ℝ) < (N + 1).choose t := by exact_mod_cast Nat.choose_pos (by omega)
    have key : |Real.log (N.choose (t - (x (Fin.last s)).toNat)) - Real.log ((N + 1).choose t) -
        (gap p m x - gap p m y)| ≤ (8 * s ^ 2 / η ^ 2 + 2 * s ^ 2 / η) / (m : ℝ) ^ 2 := by
      rw [dgap]
      have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      cases x (Fin.last s)
      · obtain ⟨f1, f2⟩ := factor_near (p := 1 - p) (d := dev p y) hη (by linarith) (S := s) (N := N + 1)
          dy (by linarith) (by omega) (m := m) (by omega) (by omega) (by omega)
        have e : (N.choose t : ℝ) = (N + 1).choose t * (1 - p + dev p y / (N + 1 : ℕ)) := by
          rw [← MarginCost.choose_split_zero N t (by omega)]
          congr 1
          rw [tr]; field_simp; ring
        simp only [Bool.toNat_false, Nat.sub_zero, Nat.cast_zero]
        rw [e, Real.log_mul posN.ne' f1.ne']
        refine le_trans (le_of_eq ?_) f2
        congr 1
        field_simp
        ring
      · obtain ⟨f1, f2⟩ := factor_near (p := p) (d := -dev p y) hη p1 (S := s) (N := N + 1)
          (by rwa [abs_neg]) (by linarith) (by omega) (m := m) (by omega) (by omega) (by omega)
        have e : (N.choose (t - 1) : ℝ) = (N + 1).choose t * (p + -dev p y / (N + 1 : ℕ)) := by
          rw [← MarginCost.choose_split_one N t t1]
          congr 1
          rw [tr]; field_simp; ring
        simp only [Bool.toNat_true, Nat.cast_one]
        rw [e, Real.log_mul posN.ne' f1.ne']
        refine le_trans (le_of_eq ?_) f2
        congr 1
        field_simp
        ring
    have : Real.log (N.choose (t - (x (Fin.last s)).toNat)) - Real.log (m.choose c) - gap p m x =
      (Real.log ((N + 1).choose t) - Real.log (m.choose c) - gap p m y) +
      (Real.log (N.choose (t - (x (Fin.last s)).toNat)) - Real.log ((N + 1).choose t) -
        (gap p m x - gap p m y)) := by ring
    rw [this, add_div]
    exact (abs_add_le _ _).trans (add_le_add a3 key)

end MarginPairs
