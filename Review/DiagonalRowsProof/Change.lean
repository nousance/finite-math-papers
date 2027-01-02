module

public import Review.DiagonalRowsProof.Density

@[expose] public section

/-! # Tests with bounded second moment change by o(1) -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {h t m n a c : ℕ}

/-- The relative density of the rows z. -/
def rel (a c : ℕ) (ρ : Fin h ↪ Fin m) (κ : Fin t ↪ Fin m) (U : Fin h → Fin n → Bool) (z : Fin t → Fin n → Bool) : ℝ :=
  (n.choose a : ℝ) ^ t * #((comp a c ρ U).filter fun X => (fun i => X (κ i)) = z) / #(comp a c ρ U)

/-- The mean of a test is its mean under the product law with the density. -/
lemma avU_rel (ρ : Fin h ↪ Fin m) (κ : Fin t ↪ Fin m) (U : Fin h → Fin n → Bool) (hb : 0 < n.choose a) (f : (Fin t → Fin n → Bool) → ℝ) :
    avU a c ρ U (fun X => f fun i => X (κ i)) = avP t n a fun z => rel a c ρ κ U z * f z := by
  have b0 : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold avU avP rel
  have : ∑ X ∈ comp a c ρ U, f (fun i => X (κ i)) =
      ∑ z ∈ lists t n a, (#((comp a c ρ U).filter fun X => (fun i => X (κ i)) = z) : ℝ) * f z := by
    rw [← sum_fiberwise_of_maps_to (s := comp a c ρ U) (t := lists t n a) (g := fun X i => X (κ i))]
    · refine sum_congr rfl fun z _ => ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2]
    · intro X hX
      exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2.1.1 _⟩
  rw [this, sum_div, sum_div]
  refine sum_congr rfl fun z _ => ?_
  field_simp

lemma exp_near {x θ e C : ℝ} (hx : 0 < x) (h1 : |Real.log x - θ| ≤ e) (e1 : e ≤ 1) (hC : 0 ≤ C) (h2 : θ ≤ C) :
    (x - 1) ^ 2 ≤ Real.exp (2 * C + 2) * (2 * θ ^ 2 + 2 * e ^ 2) := by
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log x := ⟨_, rfl⟩
  have xe : x = Real.exp l := by rw [hl, Real.exp_log hx]
  rw [← hl] at h1
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have lC : l ≤ C + 1 := by linarith
  have key : |x - 1| ≤ |l| * Real.exp (C + 1) := by
    rw [xe, abs_le]
    have g1 := Real.add_one_le_exp l
    have g2 : Real.exp l - 1 ≤ l * Real.exp l := by
      have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-l)) (Real.exp_pos l).le
      rw [← Real.exp_add] at this
      simp at this
      nlinarith
    have g3 : 1 ≤ Real.exp (C + 1) := Real.one_le_exp (by linarith)
    have g4 := abs_nonneg l
    constructor
    · nlinarith [neg_abs_le l]
    · refine g2.trans ((mul_le_mul_of_nonneg_right (le_abs_self l) (Real.exp_pos l).le).trans ?_)
      gcongr
  have : (x - 1) ^ 2 ≤ (|l| * Real.exp (C + 1)) ^ 2 := by rw [← sq_abs (x - 1)]; gcongr
  refine this.trans ?_
  rw [mul_pow, sq_abs, ← Real.exp_nat_mul, mul_comm, show ((2 : ℕ) : ℝ) * (C + 1) = 2 * C + 2 by push_cast; ring]
  gcongr
  nlinarith [sq_nonneg (l - 2 * θ), sq_nonneg (l - θ - e), sq_nonneg (l - θ + e), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]

/-- The relative density is close to the exponential of the exponent. -/
theorem rel_log (cgm : DenseEnumeration) (h t : ℕ) {lam η δ : ℝ} (hl : 0 < lam) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool), (∀ i, U i ∈ words n a) →
          0 < n.choose a ∧ 0 < #(comp a c ρ U) ∧ ∀ κ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ κ j) → ∀ z ∈ lists t n a,
            0 < rel a c ρ κ U z ∧ |Real.log (rel a c ρ κ U z) - expo p m U z| ≤ δ := by
  obtain ⟨n₁, h1⟩ := few_log cgm h hl hη (show 0 < δ / 2 by positivity)
  obtain ⟨n₂, h2⟩ := few_log cgm (h + t) hl hη (show 0 < δ / 2 by positivity)
  refine ⟨max n₁ (max n₂ 1), fun m n hn hm hmn p p1 p2 a c ha hc ρ U hU => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have p0 : 0 < p := by linarith
  obtain ⟨b0, P1, L1⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U fun i => (mem_filter.1 (hU i)).2
  have pc : pr m n a c (fun X => ∀ i, X (ρ i) = U i) = (#(comp a c ρ U) : ℝ) / #{Y : Fin m → Fin n → Bool | Regular a c Y} := by
    unfold pr comp; congr!
  have T0 : (0 : ℝ) < #{Y : Fin m → Fin n → Bool | Regular a c Y} := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun e => ?_
    rw [pc, ← e, div_zero] at P1; exact lt_irrefl _ P1
  have C0 : (0 : ℝ) < #(comp a c ρ U) := by
    rw [pc] at P1; exact (div_pos_iff_of_pos_right T0).1 P1
  refine ⟨by exact_mod_cast b0, by exact_mod_cast C0, fun κ hκ z hz => ?_⟩
  have hz' := Fintype.mem_piFinset.1 hz
  obtain ⟨-, P2, L2⟩ := h2 m n (by omega) hm hmn p p1 p2 a c ha hc (join ρ κ hκ) (Fin.append U z) (by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact (mem_filter.1 (hU i)).2
    · rw [Fin.append_right]; exact (mem_filter.1 (hz' i)).2)
  have pz : pr m n a c (fun X => ∀ i, X (join ρ κ hκ i) = Fin.append U z i) =
      (#((comp a c ρ U).filter fun X => (fun i => X (κ i)) = z) : ℝ) / #{Y : Fin m → Fin n → Bool | Regular a c Y} := by
    unfold pr comp
    congr 3
    ext X
    simp only [mem_filter, mem_univ, true_and, join_iff, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun q => funext q, fun q i => congrFun q i⟩
  have Z0 : (0 : ℝ) < #((comp a c ρ U).filter fun X => (fun i => X (κ i)) = z) := by
    rw [pz] at P2; exact (div_pos_iff_of_pos_right T0).1 P2
  have R0 : 0 < rel a c ρ κ U z := by unfold rel; positivity
  refine ⟨R0, ?_⟩
  have e : (n.choose a : ℝ) ^ (h + t) * pr m n a c (fun X => ∀ i, X (join ρ κ hκ i) = Fin.append U z i) =
      rel a c ρ κ U z * ((n.choose a : ℝ) ^ h * pr m n a c (fun X => ∀ i, X (ρ i) = U i)) := by
    rw [pz, pc, rel, pow_add]; field_simp
  rw [e, Real.log_mul R0.ne' (by positivity), tilt_append p0 (by linarith) (by exact_mod_cast m0) ha U hz] at L2
  rw [abs_le] at *
  constructor <;> linarith [L1.1, L1.2, L2.1, L2.2]

/-- The comparison of the two means. -/
theorem change (cgm : DenseEnumeration) (h t : ℕ) {lam η K ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool), (∀ i, U i ∈ words n a) →
          0 < #(comp a c ρ U) ∧ ∀ κ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ κ j) → ∀ f : (Fin t → Fin n → Bool) → ℝ,
            avP t n a (fun z => f z ^ 2) ≤ K → |avU a c ρ U (fun X => f fun i => X (κ i)) - avP t n a f| ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = (t + h ^ 2 / η ^ 2) / (2 * lam) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (t ^ 4 + 4 * h ^ 2 * t ^ 2) / (lam ^ 2 * η ^ 4) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * C + 2) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨K', hK'⟩ : ∃ K', K' = |K| + 1 := ⟨_, rfl⟩
  have K0 : 0 < K' := by rw [hK']; positivity
  -- the error allowed for the logarithm
  obtain ⟨g, hg⟩ : ∃ g, g = ε ^ 2 / (4 * E * K') := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = min 1 (Real.sqrt g) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact lt_min one_pos (Real.sqrt_pos.2 g0)
  have e1 : e ≤ 1 := by rw [he]; exact min_le_left _ _
  have e2 : e ^ 2 ≤ g := by
    have : e ≤ Real.sqrt g := by rw [he]; exact min_le_right _ _
    calc e ^ 2 ≤ Real.sqrt g ^ 2 := by gcongr
      _ = g := Real.sq_sqrt g0.le
  obtain ⟨n₁, h1⟩ := rel_log cgm h t hl hη e0
  obtain ⟨n₂, h2⟩ := exists_nat_ge (A / g)
  refine ⟨max n₁ (max n₂ 2), fun m n hn hm hmn p p1 p2 a c ha hc ρ U hU => ?_⟩
  obtain ⟨b0, P, Q⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  refine ⟨P, fun κ hκ f hf => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have bt : (0 : ℝ) < (n.choose a : ℝ) ^ t := by have : (0 : ℝ) < n.choose a := by exact_mod_cast b0
                                                 positivity
  have An : A / n ≤ g := by
    rw [div_le_iff₀ g0] at h2
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    rw [div_le_iff₀ n0]; nlinarith
  -- the density in mean square
  have D : ∑ z ∈ lists t n a, (rel a c ρ κ U z - 1) ^ 2 ≤ ε ^ 2 / K' * (n.choose a : ℝ) ^ t := by
    calc _ ≤ ∑ z ∈ lists t n a, E * (2 * expo p m U z ^ 2 + 2 * e ^ 2) := by
          refine sum_le_sum fun z hz => ?_
          rw [hE]
          exact exp_near (Q κ hκ z hz).1 (Q κ hκ z hz).2 e1 C0 (hC ▸ expo_le hη p1 p2 hl (by omega) hm ha U hz)
      _ = E * (2 * ∑ z ∈ lists t n a, expo p m U z ^ 2 + 2 * e ^ 2 * (n.choose a : ℝ) ^ t) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_lists, nsmul_eq_mul]; push_cast; ring
      _ ≤ E * (2 * (g * (n.choose a : ℝ) ^ t) + 2 * g * (n.choose a : ℝ) ^ t) := by
          gcongr
          refine (expo_sq hη p1 p2 hl (by omega) hm b0 ha U hU).trans ?_
          rw [← hA]; gcongr
      _ = _ := by rw [hg]; field_simp; ring
  have F : ∑ z ∈ lists t n a, f z ^ 2 ≤ K' * (n.choose a : ℝ) ^ t := by
    unfold avP at hf
    rw [div_le_iff₀ bt] at hf
    refine hf.trans ?_
    gcongr
    rw [hK']; linarith [le_abs_self K]
  rw [avU_rel ρ κ U b0]
  unfold avP
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos bt, div_le_iff₀ bt]
  have CS := sum_mul_sq_le_sq_mul_sq (lists t n a) (fun z => rel a c ρ κ U z - 1) f
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc _ = (∑ z ∈ lists t n a, (rel a c ρ κ U z - 1) * f z) ^ 2 := by
        congr 1; exact sum_congr rfl fun z _ => by ring
    _ ≤ _ := CS
    _ ≤ (ε ^ 2 / K' * (n.choose a : ℝ) ^ t) * (K' * (n.choose a : ℝ) ^ t) := by gcongr
    _ = _ := by field_simp

end DiagonalRows
