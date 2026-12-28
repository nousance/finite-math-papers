module

public import Review.MarginPairsProof.Enum

@[expose] public section

/-! # The probability of a few prescribed rows -/

noncomputable section
namespace MarginPairs
open Finset MarginLowRank.Answer
open scoped Real Classical

lemma real_ones {n a : ℕ} {x : Fin n → Bool} (hx : #{j | x j = true} = a) :
    ∑ j, ((x j).toNat : ℝ) = a := by
  rw [← hx, ones]; push_cast; rfl

lemma sq_bits {n a : ℕ} (p : ℝ) {x : Fin n → Bool} (hx : #{j | x j = true} = a) :
    ∑ j, (((x j).toNat : ℝ) - p) ^ 2 = a * (1 - 2 * p) + n * p ^ 2 := by
  have : ∀ j, (((x j).toNat : ℝ) - p) ^ 2 = (x j).toNat * (1 - 2 * p) + p ^ 2 := by
    intro j; cases x j <;> simp; ring
  simp only [this]
  rw [sum_add_distrib, ← sum_mul, real_ones hx]; simp

/-- The exponent of the estimate @few. -/
def tilt {s n : ℕ} (p : ℝ) (m : ℕ) (x : Fin s → Fin n → Bool) : ℝ :=
  1 / (2 * m) * (n * s - (p * (1 - p))⁻¹ * ∑ j, dev p (fun i => x i j) ^ 2)

lemma gap_sum {s m n a : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (hm : 0 < m) (ha : (a : ℝ) = p * n)
    (x : Fin s → Fin n → Bool) (hx : ∀ i, #{j | x i j = true} = a) :
    ∑ j, gap p m (fun i => x i j) = s * (a * Real.log p + ((n : ℝ) - a) * Real.log (1 - p)) +
      tilt p m x := by
  have q0 : 0 < 1 - p := by linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold gap tilt
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_comm]
  have e1 : ∀ i, ∑ j, (((x i j).toNat : ℝ) * Real.log p + (1 - (x i j).toNat) * Real.log (1 - p)) =
      a * Real.log p + ((n : ℝ) - a) * Real.log (1 - p) := by
    intro i
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, real_ones (hx i)]; simp
  have e2 : ∑ j, ∑ i, (((x i j).toNat : ℝ) - p) ^ 2 = s * (n * (p * (1 - p))) := by
    rw [sum_comm, sum_congr rfl fun i _ => sq_bits p (hx i)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ha]; ring
  rw [sum_congr rfl fun i _ => e1 i, e2]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma tables_reg {m n a c : ℕ} : #{X : Fin m → Fin n → Bool | Regular a c X} =
    tables (fun _ : Fin m => a) (fun _ : Fin n => c) := by
  unfold tables
  congr 1
  ext X
  rw [mem_filter, mem_filter]
  exact Iff.rfl

set_option maxHeartbeats 1000000 in
/-- The estimate @few in logarithmic form. -/
theorem few_log (cgm : DenseEnumeration) (s : ℕ) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin s ↪ Fin m) (x : Fin s → Fin n → Bool), (∀ i, #{j | x i j = true} = a) →
          0 < (n.choose a : ℝ) ∧ 0 < pr m n a c (fun X => ∀ i, X (ρ i) = x i) ∧
          |Real.log ((n.choose a : ℝ) ^ s * pr m n a c (fun X => ∀ i, X (ρ i) = x i)) -
            tilt p m x| ≤ δ := by
  obtain ⟨l', hl'⟩ : ∃ l, l = min (lam / 2) 1 := ⟨_, rfl⟩
  have l0 : 0 < l' := by rw [hl']; positivity
  have l1 : l' ≤ lam / 2 := by rw [hl']; exact min_le_left _ _
  have l2 : l' ≤ 1 := by rw [hl']; exact min_le_right _ _
  obtain ⟨n₁, h1⟩ := enum_log cgm l0 hη (show 0 < δ / 4 by positivity) s
  obtain ⟨n₂, h2⟩ := total_near hl hη (show 0 < δ / 4 by positivity) s
  obtain ⟨C, C0, m₃, h3⟩ := column_near hη s
  obtain ⟨n₄, h4⟩ := exists_nat_ge ((m₃ + 2 * s + 1 + C / lam / (δ / 4)) / lam)
  refine ⟨max n₁ (max n₂ (max n₄ 1)), ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc ρ x hx
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have big : (m₃ : ℝ) + 2 * s + 1 + C / lam / (δ / 4) ≤ m := by
    rw [div_le_iff₀ hl] at h4
    have : (n₄ : ℝ) ≤ n := by exact_mod_cast (by omega : n₄ ≤ n)
    nlinarith
  have b0 : 0 ≤ C / lam / (δ / 4) := by positivity
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have m30 : (0 : ℝ) ≤ m₃ := Nat.cast_nonneg m₃
  have big1 : m₃ + 2 * s + 1 ≤ m := by
    have : ((m₃ + 2 * s + 1 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  have m0 : (0 : ℝ) < m := by linarith
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have col := fun j => h3 m c (by omega) p p1 p2 hc (fun i => x i j)
  set u : Fin n → ℕ := fun j => ∑ i, (x i j).toNat with hu
  have ncma : n * c = m * a := by
    have : ((n * c : ℕ) : ℝ) = (m * a : ℕ) := by push_cast; rw [ha, hc]; ring
    exact_mod_cast this
  have su : ∑ j, u j = s * a := by
    rw [hu, sum_comm, sum_congr rfl fun i _ => (ones (x i)).symm.trans (hx i)]; simp
  have E1 := h1 m n (by omega) (by nlinarith) (by nlinarith) p p1 p2 a (fun _ => c) ha
    (by simp [ncma]) (fun j => by simp [hc])
  have mM : ((m - s : ℕ) : ℝ) = m - s := by rw [Nat.cast_sub (by omega)]
  have half : (m : ℝ) / 2 ≤ m - s := by linarith
  have dv : ∀ j, ((c - u j : ℕ) : ℝ) - p * (m - s : ℕ) = -dev p (fun i => x i j) := by
    intro j
    rw [Nat.cast_sub (col j).2.1, mM, hc]
    unfold dev; rw [sum_sub_distrib]; push_cast; simp; ring
  have E2 := h1 (m - s) n (by omega) (by rw [mM]; nlinarith) (by rw [mM]; nlinarith) p p1 p2 a
    (fun j => c - u j) ha
    (by
      have : ∑ j, (c - u j) + ∑ j, u j = n * c := by
        rw [← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (col j).2.1]; simp
      rw [Nat.sub_mul]; omega)
    (fun j => by rw [dv, abs_neg]; exact dev_abs p0.le (by linarith) _)
  have E3 := h2 m n (by omega) hm p p1 p2 a ha
  have pe : pr m n a c (fun X => ∀ i, X (ρ i) = x i) =
      (tables (fun _ : Fin (m - s) => a) (fun j => c - u j) : ℝ) /
        tables (fun _ : Fin m => a) (fun _ : Fin n => c) := by
    rw [← tables_reg, ← prescribed_count ρ x hx fun j => (col j).2.1]
    unfold pr
    congr!
  have t1 : (0 : ℝ) < tables (fun _ : Fin (m - s) => a) (fun j => c - u j) := by exact_mod_cast E2.1
  have t2 : (0 : ℝ) < tables (fun _ : Fin m => a) (fun _ : Fin n => c) := by exact_mod_cast E1.1
  refine ⟨b0, by rw [pe]; positivity, ?_⟩
  rw [pe, Real.log_mul (by positivity) (by positivity), Real.log_div t1.ne' t2.ne', Real.log_pow]
  have cols : |∑ j, (Real.log ((m - s).choose (c - u j)) - Real.log (m.choose c)) -
      ∑ j, gap p m (fun i => x i j)| ≤ δ / 4 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => (col j).2.2.2).trans ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have b1 : C / lam / (δ / 4) ≤ m := by linarith
    rw [div_div, div_le_iff₀ (by positivity)] at b1
    have : (n : ℝ) ≤ m / lam := by rw [le_div_iff₀ hl]; linarith
    calc (n : ℝ) * (C / m ^ 2) ≤ m / lam * (C / m ^ 2) := by gcongr
      _ = C / (lam * m) := by field_simp
      _ ≤ δ / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [gap_sum p0 (by linarith) (by omega) ha x hx, sum_sub_distrib] at cols
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at cols E1
  obtain ⟨a1, a2⟩ := abs_le.1 cols
  obtain ⟨b1, b2⟩ := abs_le.1 E1.2
  obtain ⟨c1, c2⟩ := abs_le.1 E2.2
  obtain ⟨d1, d2⟩ := abs_le.1 E3
  rw [mM] at c1 c2
  have : ((m : ℝ) - s) * Real.log (n.choose a) = m * Real.log (n.choose a) - s * Real.log (n.choose a) := by
    ring
  rw [this] at c1 c2
  rw [abs_le]
  constructor <;> linarith

end MarginPairs
