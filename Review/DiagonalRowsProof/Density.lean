module

public import Review.MarginMatchProof.OneMatch

@[expose] public section

/-! # The rows of a table with a few prescribed rows are close to independent uniform rows

h rows U are prescribed, t further rows are read. Their density relative to independent uniform rows is bounded and tends to one
in mean square, so the mean of a test with bounded second moment changes by o(1). -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {h t m n a c : ℕ}

/-- The regular tables with the rows U at the places ρ. -/
def comp (a c : ℕ) (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool) : Finset (Fin m → Fin n → Bool) :=
  univ.filter fun X => Regular a c X ∧ ∀ i, X (ρ i) = U i

/-- The mean over the completions of U. -/
def avU (a c : ℕ) (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool) (f : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ X ∈ comp a c ρ U, f X) / #(comp a c ρ U)

/-- The mean over t independent uniform rows of weight a. -/
def avP (t n a : ℕ) (f : (Fin t → Fin n → Bool) → ℝ) : ℝ := (∑ z ∈ lists t n a, f z) / (n.choose a : ℝ) ^ t

/-- The exponent of the relative density. -/
def expo (p : ℝ) (m : ℕ) (U : Fin h → Fin n → Bool) (z : Fin t → Fin n → Bool) : ℝ :=
  -(1 / (2 * m * (p * (1 - p)))) * (∑ q : Fin t × Fin t with q.1 ≠ q.2, lap p (z q.1) (z q.2) + 2 * ∑ q : Fin h × Fin t, lap p (U q.1) (z q.2))

lemma dev_append (p : ℝ) (U : Fin h → Fin n → Bool) (z : Fin t → Fin n → Bool) (j : Fin n) :
    dev p (fun i => Fin.append U z i j) = dev p (fun i => U i j) + dev p (fun i => z i j) := by
  unfold dev; rw [Fin.sum_univ_add]; simp

lemma sq_dev (p : ℝ) (z : Fin t → Fin n → Bool) : ∑ j, dev p (fun i => z i j) ^ 2 = ∑ q : Fin t × Fin t, lap p (z q.1) (z q.2) := by
  unfold dev lap bit
  simp only [sq, sum_mul_sum]
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma cross_dev (p : ℝ) (U : Fin h → Fin n → Bool) (z : Fin t → Fin n → Bool) :
    ∑ j, dev p (fun i => U i j) * dev p (fun i => z i j) = ∑ q : Fin h × Fin t, lap p (U q.1) (z q.2) := by
  unfold dev lap bit
  simp only [sum_mul_sum]
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma tilt_append {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (hm : 0 < m) (ha : (a : ℝ) = p * n) (U : Fin h → Fin n → Bool)
    {z : Fin t → Fin n → Bool} (hz : z ∈ lists t n a) :
    tilt p m (Fin.append U z) = tilt p m U + expo p m U z := by
  have q0 : 0 < 1 - p := by linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hz := Fintype.mem_piFinset.1 hz
  have dg : ∑ q : Fin t × Fin t, lap p (z q.1) (z q.2) =
      t * (n * (p * (1 - p))) + ∑ q : Fin t × Fin t with q.1 ≠ q.2, lap p (z q.1) (z q.2) := by
    rw [← sum_filter_add_sum_filter_not univ (fun q : Fin t × Fin t => q.1 = q.2)]
    congr 1
    have : ∑ q : Fin t × Fin t with q.1 = q.2, lap p (z q.1) (z q.2) = ∑ i, lap p (z i) (z i) := by
      refine sum_bij' (fun q _ => q.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
      · intro q _; exact mem_univ _
      · intro i _; exact mem_filter.2 ⟨mem_univ _, rfl⟩
      · intro q hq; exact Prod.ext rfl (mem_filter.1 hq).2
      · intro i _; rfl
      · intro q hq; rw [(mem_filter.1 hq).2]
    rw [this, sum_congr rfl fun i _ => lap_self ha (hz i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold tilt expo
  simp only [dev_append, add_sq, sum_add_distrib]
  rw [sq_dev p z, dg]
  have : ∑ j, 2 * dev p (fun i => U i j) * dev p (fun i => z i j) = 2 * ∑ q : Fin h × Fin t, lap p (U q.1) (z q.2) := by
    rw [← cross_dev, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]
  push_cast
  field_simp
  ring

/-- The exponent is bounded above. -/
lemma expo_le {p η L : ℝ} (hη : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (hL : 0 < L) (hn : 0 < n) (lm : L * n ≤ m)
    (ha : (a : ℝ) = p * n) (U : Fin h → Fin n → Bool) {z : Fin t → Fin n → Bool} (hz : z ∈ lists t n a) :
    expo p m U z ≤ (t + h ^ 2 / η ^ 2) / (2 * L) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) lm
  have pp : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have v : η ^ 2 ≤ p * (1 - p) := by nlinarith
  have e := tilt_append (m := m) pp (by linarith) (by exact_mod_cast m0) ha U hz
  have e : expo p m U z = tilt p m (Fin.append U z) - tilt p m U := by linarith
  rw [e]
  unfold tilt
  have s1 : 0 ≤ (p * (1 - p))⁻¹ * ∑ j, dev p (fun i => Fin.append U z i j) ^ 2 := by positivity
  have s2 : (p * (1 - p))⁻¹ * ∑ j, dev p (fun i => U i j) ^ 2 ≤ h ^ 2 / η ^ 2 * n := by
    have : ∑ j, dev p (fun i => U i j) ^ 2 ≤ n * h ^ 2 := by
      refine (sum_le_card_nsmul _ _ ((h : ℝ) ^ 2) fun j _ => ?_).trans (by simp)
      exact sq_le_sq' (by linarith [(abs_le.1 (dev_abs pp.le (by linarith) fun i => U i j)).1])
        (abs_le.1 (dev_abs pp.le (by linarith) fun i => U i j)).2
    calc _ ≤ (η ^ 2)⁻¹ * (n * h ^ 2) := by gcongr
      _ = _ := by field_simp
  rw [← mul_sub]
  have num : (n * ((h + t : ℕ) : ℝ) - (p * (1 - p))⁻¹ * ∑ j, dev p (fun i => Fin.append U z i j) ^ 2) -
      (n * h - (p * (1 - p))⁻¹ * ∑ j, dev p (fun i => U i j) ^ 2) ≤ n * (t + h ^ 2 / η ^ 2) := by
    push_cast; linarith
  calc _ ≤ 1 / (2 * m) * (n * (t + h ^ 2 / η ^ 2)) := by gcongr
    _ = (n / m) * ((t + h ^ 2 / η ^ 2) / 2) := by ring
    _ ≤ (1 / L) * ((t + h ^ 2 / η ^ 2) / 2) := by
        have : (n : ℝ) / m ≤ 1 / L := by rw [div_le_div_iff₀ m0 hL]; linarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by field_simp

/-- The exponent is small in mean square. -/
lemma expo_sq {p η L : ℝ} (hη : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (hL : 0 < L) (hn : 2 ≤ n) (lm : L * n ≤ m)
    (hb : 0 < n.choose a) (ha : (a : ℝ) = p * n) (U : Fin h → Fin n → Bool) (hU : ∀ i, U i ∈ words n a) :
    ∑ z ∈ lists t n a, expo p m U z ^ 2 ≤ (t ^ 4 + 4 * h ^ 2 * t ^ 2) / (L ^ 2 * η ^ 4) / n * (n.choose a : ℝ) ^ t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) lm
  have pp : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast hb
  have v : η ^ 2 ≤ p * (1 - p) := by nlinarith
  have A : ∑ z ∈ lists t n a, (∑ q : Fin t × Fin t with q.1 ≠ q.2, lap p (z q.1) (z q.2)) ^ 2 ≤
      t ^ 4 * (2 * n * (n.choose a : ℝ) ^ t) := by
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin t × Fin t), I = univ.filter (fun q => q.1 ≠ q.2) := ⟨_, rfl⟩
    have cI : (#I : ℝ) ≤ t ^ 2 := by
      have := card_le_univ I
      rw [Fintype.card_prod, Fintype.card_fin, ← sq] at this
      exact_mod_cast this
    rw [← hI]
    calc _ ≤ ∑ z ∈ lists t n a, #I * ∑ q ∈ I, lap p (z q.1) (z q.2) ^ 2 := sum_le_sum fun z _ => sq_sum_le_card_mul_sum_sq
      _ = #I * ∑ q ∈ I, ∑ z ∈ lists t n a, lap p (z q.1) (z q.2) ^ 2 := by rw [← mul_sum, sum_comm]
      _ ≤ #I * ∑ q ∈ I, 2 * n * (n.choose a : ℝ) ^ t := by
          gcongr with q hq
          rw [hI] at hq
          exact lap_second hb pp.le (by linarith) ha hn (mem_filter.1 hq).2
      _ = (#I : ℝ) ^ 2 * (2 * n * (n.choose a : ℝ) ^ t) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (t ^ 2 : ℝ) ^ 2 * (2 * n * (n.choose a : ℝ) ^ t) := by gcongr
      _ = _ := by ring
  have fixed : ∀ q : Fin h × Fin t, ∑ z ∈ lists t n a, lap p (U q.1) (z q.2) ^ 2 ≤ 2 * n * (n.choose a : ℝ) ^ t := by
    intro q
    have sp := lists_split (n := n) (a := a) q.2 fun z => lap p (U q.1) (z q.2) ^ 2
    rw [← sum_mul] at sp
    simp only [Function.update_self] at sp
    have : ∑ x ∈ words n a, lap p (U q.1) x ^ 2 ≤ 2 * n.choose a * n := by
      have := second hn pp.le (by linarith) ha (fun j => bit p (U q.1 j)) (bit_sum ha (hU _))
      refine le_trans (le_of_eq ?_) (this.trans ?_)
      · exact sum_congr rfl fun x _ => by rw [lap_comm]; rfl
      · gcongr; exact sum_sq_bit pp.le (by linarith) _
    rw [sum_const, card_lists, nsmul_eq_mul] at sp
    push_cast at sp
    refine le_of_mul_le_mul_right ?_ b0
    rw [sp]
    calc _ ≤ (n.choose a : ℝ) ^ t * (2 * n.choose a * n) := by gcongr
      _ = _ := by ring
  have B : ∑ z ∈ lists t n a, (∑ q : Fin h × Fin t, lap p (U q.1) (z q.2)) ^ 2 ≤ (h * t) ^ 2 * (2 * n * (n.choose a : ℝ) ^ t) := by
    have cI : (#(univ : Finset (Fin h × Fin t)) : ℝ) = h * t := by simp
    calc _ ≤ ∑ z ∈ lists t n a, #(univ : Finset (Fin h × Fin t)) * ∑ q : Fin h × Fin t, lap p (U q.1) (z q.2) ^ 2 :=
          sum_le_sum fun z _ => sq_sum_le_card_mul_sum_sq
      _ = #(univ : Finset (Fin h × Fin t)) * ∑ q : Fin h × Fin t, ∑ z ∈ lists t n a, lap p (U q.1) (z q.2) ^ 2 := by rw [← mul_sum, sum_comm]
      _ ≤ #(univ : Finset (Fin h × Fin t)) * ∑ q : Fin h × Fin t, 2 * n * (n.choose a : ℝ) ^ t := by gcongr with q _; exact fixed q
      _ = _ := by rw [sum_const, nsmul_eq_mul, cI]; ring
  have g1 : (1 / (2 * m * (p * (1 - p)))) ^ 2 ≤ 1 / (4 * (L ^ 2 * η ^ 4) * n ^ 2) := by
    rw [div_pow, one_pow]
    apply div_le_div_of_nonneg_left one_pos.le (by positivity)
    calc 4 * (L ^ 2 * η ^ 4) * n ^ 2 = (2 * (L * n) * η ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ z ∈ lists t n a, (1 / (2 * m * (p * (1 - p)))) ^ 2 *
        (2 * (∑ q : Fin t × Fin t with q.1 ≠ q.2, lap p (z q.1) (z q.2)) ^ 2 + 8 * (∑ q : Fin h × Fin t, lap p (U q.1) (z q.2)) ^ 2) := by
        refine sum_le_sum fun z _ => ?_
        unfold expo
        rw [mul_pow, neg_sq]
        gcongr
        nlinarith [sq_nonneg (∑ q : Fin t × Fin t with q.1 ≠ q.2, lap p (z q.1) (z q.2) - 2 * ∑ q : Fin h × Fin t, lap p (U q.1) (z q.2))]
    _ = (1 / (2 * m * (p * (1 - p)))) ^ 2 * (2 * ∑ z ∈ lists t n a, (∑ q : Fin t × Fin t with q.1 ≠ q.2, lap p (z q.1) (z q.2)) ^ 2 +
          8 * ∑ z ∈ lists t n a, (∑ q : Fin h × Fin t, lap p (U q.1) (z q.2)) ^ 2) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 1 / (4 * (L ^ 2 * η ^ 4) * n ^ 2) * (2 * (t ^ 4 * (2 * n * (n.choose a : ℝ) ^ t)) + 8 * ((h * t) ^ 2 * (2 * n * (n.choose a : ℝ) ^ t))) := by
        gcongr
    _ = _ := by field_simp; ring

/-- The places of the prescribed and the further rows. -/
def join (ρ : Fin h ↪ Fin m) (κ : Fin t ↪ Fin m) (d : ∀ i j, ρ i ≠ κ j) : Fin (h + t) ↪ Fin m :=
  ⟨Fin.append ρ κ, by
    intro x y
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) y
    · simp only [Fin.append_left]; intro e; rw [ρ.injective e]
    · simp only [Fin.append_left, Fin.append_right]; intro e; exact absurd e (d _ _)
    · simp only [Fin.append_left, Fin.append_right]; intro e; exact absurd e.symm (d _ _)
    · simp only [Fin.append_right]; intro e; rw [κ.injective e]⟩

lemma join_iff (ρ : Fin h ↪ Fin m) (κ : Fin t ↪ Fin m) (d : ∀ i j, ρ i ≠ κ j) (U : Fin h → Fin n → Bool) (z : Fin t → Fin n → Bool)
    (X : Fin m → Fin n → Bool) : (∀ i, X (join ρ κ d i) = Fin.append U z i) ↔ (∀ i, X (ρ i) = U i) ∧ ∀ i, X (κ i) = z i := by
  constructor
  · intro H
    exact ⟨fun i => by simpa [join] using H (Fin.castAdd t i), fun i => by simpa [join] using H (Fin.natAdd h i)⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [join] using h1 i
    · simpa [join] using h2 i

end DiagonalRows
