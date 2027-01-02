module

public import Review.DiagonalRowsProof.Change
public import Review.DiagonalRowsProof.Sums

@[expose] public section

/-! # The displays in the proof: the relative density and the two sums over triples -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

section density
variable {h t m n a c : ℕ}

lemma expo_eq {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (hm : 0 < m) (ha : (a : ℝ) = p * n) (U : Fin h → Fin n → Bool)
    {z : Fin t → Fin n → Bool} (hz : z ∈ lists t n a) :
    expo p m U z = (t * n - (p * (1 - p))⁻¹ * (∑ l, (∑ i, bit p (z i l)) ^ 2 + 2 * ∑ l, (∑ i, bit p (z i l)) * ∑ i, bit p (U i l))) / (2 * m) := by
  have e := tilt_append (m := m) p0 p1 hm ha U hz
  have e : expo p m U z = tilt p m (Fin.append U z) - tilt p m U := by linarith
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [e]
  unfold tilt
  simp only [dev_append, add_sq, sum_add_distrib]
  have : ∑ j, 2 * dev p (fun i => U i j) * dev p (fun i => z i j) = 2 * ∑ l, (∑ i, bit p (z i l)) * ∑ i, bit p (U i l) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by unfold dev bit; ring
  rw [this]
  have : ∑ j, dev p (fun i => z i j) ^ 2 = ∑ l, (∑ i, bit p (z i l)) ^ 2 := rfl
  rw [this]
  push_cast
  field_simp
  ring

/-- The relative density: its formula, a bound, and its distance from one in mean square. -/
theorem rel_all (cgm : DenseEnumeration) (h t : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool), (∀ i, U i ∈ words n a) → ∀ κ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ κ j) →
          (∀ z ∈ lists t n a, |rel a c ρ κ U z / Real.exp (expo p m U z) - 1| ≤ ε ∧
            rel a c ρ κ U z ≤ Real.exp ((t + h ^ 2 / η ^ 2) / (2 * lam) + 1)) ∧
          avP t n a (fun z => (rel a c ρ κ U z - 1) ^ 2) ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = (t + h ^ 2 / η ^ 2) / (2 * lam) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (t ^ 4 + 4 * h ^ 2 * t ^ 2) / (lam ^ 2 * η ^ 4) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * C + 2) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨g, hg⟩ : ∃ g, g = ε / (4 * E) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = min (min (ε / 2) (1 / 2)) (Real.sqrt g) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact lt_min (lt_min (by positivity) (by norm_num)) (Real.sqrt_pos.2 g0)
  have e1 : e ≤ 1 := by rw [he]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have e2 : e ^ 2 ≤ g := by
    have : e ≤ Real.sqrt g := by rw [he]; exact min_le_right _ _
    calc e ^ 2 ≤ Real.sqrt g ^ 2 := by gcongr
      _ = g := Real.sq_sqrt g0.le
  obtain ⟨n₁, h1⟩ := rel_log cgm h t hl hη e0
  obtain ⟨n₂, h2⟩ := exists_nat_ge (A / g)
  refine ⟨max n₁ (max n₂ 2), fun m n hn hm hmn p p1 p2 a c ha hc ρ U hU κ hκ => ?_⟩
  obtain ⟨b0, P, Q⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have bt : (0 : ℝ) < (n.choose a : ℝ) ^ t := by have : (0 : ℝ) < n.choose a := by exact_mod_cast b0
                                                 positivity
  have up : ∀ z ∈ lists t n a, expo p m U z ≤ C := fun z hz => hC ▸ expo_le hη p1 p2 hl (by omega) hm ha U hz
  constructor
  · intro z hz
    obtain ⟨r0, r1⟩ := Q κ hκ z hz
    constructor
    · exact log_ratio r0 (Real.exp_pos _) hε le_rfl (by rw [Real.log_exp]; exact r1.trans (he ▸ min_le_left _ _))
    · rw [← hC, ← Real.log_le_iff_le_exp r0]
      linarith [(abs_le.1 r1).2, up z hz]
  · have An : A / n ≤ g := by
      rw [div_le_iff₀ g0] at h2
      have : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
      rw [div_le_iff₀ n0]; nlinarith
    unfold avP
    rw [div_le_iff₀ bt]
    calc _ ≤ ∑ z ∈ lists t n a, E * (2 * expo p m U z ^ 2 + 2 * e ^ 2) := by
          refine sum_le_sum fun z hz => ?_
          rw [hE]
          exact exp_near (Q κ hκ z hz).1 (Q κ hκ z hz).2 e1 C0 (up z hz)
      _ = E * (2 * ∑ z ∈ lists t n a, expo p m U z ^ 2 + 2 * e ^ 2 * (n.choose a : ℝ) ^ t) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_lists, nsmul_eq_mul]; push_cast; ring
      _ ≤ E * (2 * (g * (n.choose a : ℝ) ^ t) + 2 * g * (n.choose a : ℝ) ^ t) := by
          gcongr
          refine (expo_sq hη p1 p2 hl (by omega) hm b0 ha U hU).trans ?_
          rw [← hA]; gcongr
      _ = _ := by rw [hg]; field_simp; ring

end density

/-! ## Sums over triples -/

lemma halves {κ : Type} [Fintype κ] [LinearOrder κ] (f : κ → κ → ℝ) (c : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) :
    ∑ i, ∑ j with i < j, f i j = (∑ i, ∑ j, f i j) / 2 := by
  have e : ∀ i, ∑ j, f i j = ∑ j with i < j, f i j + ∑ j with j < i, f i j := by
    intro i
    simp only [sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [z]
    · simp [h, h.not_gt]
  have s : ∑ i, ∑ j with j < i, f i j = ∑ i, ∑ j with i < j, f i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [c]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, s]; ring

variable {κ : Type} [Fintype κ] [LinearOrder κ] {n : ℕ}

/-- The sum of T_ijk. -/
theorem sum_T (x : κ → Fin n → ℝ) {N : ℝ} (hN : ∀ k, gr x k k = N) :
    ∑ i, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, (gr x i k - gr x j k) ^ 2 =
      (Fintype.card κ - 1) * ∑ i, ∑ k, gr x i k ^ 2 - Fintype.card κ ^ 2 * N ^ 2 - ∑ k, (∑ i, gr x i k) ^ 2 + 2 * N * ∑ l, (∑ k, x k l) ^ 2 := by
  have step : ∀ i j, ∑ k with k ≠ i ∧ k ≠ j, (gr x i k - gr x j k) ^ 2 = ∑ k, (gr x i k - gr x j k) ^ 2 - 2 * (N - gr x i j) ^ 2 := by
    intro i j
    rw [leave univ (mem_univ i) (mem_univ j)]
    · have sym : gr x j i = gr x i j := sum_congr rfl fun _ _ => mul_comm _ _
      rw [hN i, hN j, sym]; ring
    · rintro rfl k; simp
  rw [halves (fun i j => ∑ k with k ≠ i ∧ k ≠ j, (gr x i k - gr x j k) ^ 2)]
  · simp only [step, sum_sub_distrib]
    have A : ∑ i, ∑ j, ∑ k, (gr x i k - gr x j k) ^ 2 =
        2 * Fintype.card κ * ∑ i, ∑ k, gr x i k ^ 2 - 2 * ∑ k, (∑ i, gr x i k) ^ 2 := by
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      rw [sum_congr rfl fun k _ => pairs univ fun i => gr x i k, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm, card_univ]
    have e : ∑ i, ∑ j, gr x i j = ∑ l, (∑ k, x k l) ^ 2 := by
      unfold gr
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      exact sum_congr rfl fun l _ => by rw [sq, sum_mul_sum]
    have E : ∑ i, ∑ j, 2 * (N - gr x i j) ^ 2 =
        2 * Fintype.card κ ^ 2 * N ^ 2 - 4 * N * ∑ l, (∑ k, x k l) ^ 2 + 2 * ∑ i, ∑ k, gr x i k ^ 2 := by
      have : ∀ i j, 2 * (N - gr x i j) ^ 2 = 2 * N ^ 2 - 4 * N * gr x i j + 2 * gr x i j ^ 2 := fun i j => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, e, sum_const, nsmul_eq_mul, card_univ]
      ring
    rw [A, E]; ring
  · intro i j
    refine sum_congr (by ext k; simp [and_comm]) fun k _ => by ring
  · intro i; simp

/-- The sum of D_ijk. -/
theorem sum_D (x : κ → Fin n → ℝ) {p : ℝ} (hs : ∀ k l, x k l ^ 2 = p * (1 - p) + (1 - 2 * p) * x k l)
    (hd : ∀ i j l, (x i l - x j l) ^ 2 * (x i l ^ 2 + x j l ^ 2) = (x i l - x j l) ^ 2 * (1 - 2 * (p * (1 - p)))) :
    ∑ i, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, ∑ l, (x i l - x j l) ^ 2 * x k l ^ 2 =
      ∑ l, (p * Fintype.card κ + ∑ k, x k l) * ((1 - p) * Fintype.card κ - ∑ k, x k l) *
        (Fintype.card κ * (p * (1 - p)) + (1 - 2 * p) * ∑ k, x k l - (1 - 2 * (p * (1 - p)))) := by
  have col : ∀ l, ∑ k, x k l ^ 2 = Fintype.card κ * (p * (1 - p)) + (1 - 2 * p) * ∑ k, x k l := by
    intro l; simp only [hs]; rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum, card_univ]
  have step : ∀ i j, ∑ k with k ≠ i ∧ k ≠ j, ∑ l, (x i l - x j l) ^ 2 * x k l ^ 2 =
      ∑ l, (x i l - x j l) ^ 2 * (∑ k, x k l ^ 2 - (1 - 2 * (p * (1 - p)))) := by
    intro i j
    rw [leave univ (mem_univ i) (mem_univ j)]
    · rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sub, ← hd, ← mul_sum]; ring
    · rintro rfl k; simp
  rw [halves (fun i j => ∑ k with k ≠ i ∧ k ≠ j, ∑ l, (x i l - x j l) ^ 2 * x k l ^ 2)]
  · simp only [step]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm, sum_div]
    refine sum_congr rfl fun l _ => ?_
    have := pairs univ fun i => x i l
    rw [card_univ, col] at this
    simp only [← sum_mul]
    rw [this, col]; ring
  · intro i j
    refine sum_congr (by ext k; simp [and_comm]) fun k _ => sum_congr rfl fun l _ => by ring
  · intro i; simp

end DiagonalRows
