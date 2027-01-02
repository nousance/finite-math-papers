module

public import Review.DiagonalFourthProof.Triples
public import Review.DiagonalFourthProof.Tail
public import Review.DiagonalSingularProof.Singular

@[expose] public section

/-! # The tail for one placement of the rows -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset DiagonalMoment
open DiagonalIdentities (Regular w g F)
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e : ℕ}

/-- W as an operator, outside a small set of tables. -/
lemma operator (hmn : m ≤ n) (hn : 1 ≤ n) {u : ℝ} (u0 : 0 ≤ u) :
    ∃ N : Finset (Fin m → Fin n → Bool), (#N : ℝ) ≤ 2 * Real.exp (-u) * #(tables m n d e) ∧
      ∀ H ∈ tables m n d e, H ∉ N → ∀ x : Fin n → ℝ, ∑ i, (∑ l, w ((d : ℝ) / n) H i l * x l) ^ 2 ≤ 640 * (n + u) * ∑ l, x l ^ 2 := by
  set y := Real.sqrt (8 * (2 * (m + n) + u)) with hy
  have y2 : y ^ 2 = 8 * (2 * (m + n) + u) := Real.sq_sqrt (by positivity)
  obtain ⟨N, h1, h2⟩ := DiagonalSingular.uniform m n d e 1 (y := y) (Real.sqrt_nonneg _)
  refine ⟨N, h1.trans ?_, ?_⟩
  · have l5 : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have : (5 : ℝ) ^ (m * 1 + 1 * n) ≤ Real.exp (2 * (m + n)) := by
      calc _ ≤ Real.exp 2 ^ (m * 1 + 1 * n) := pow_le_pow_left₀ (by norm_num) l5 _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [y2, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc _ ≤ 2 * Real.exp (2 * (m + n)) * Real.exp (-(8 * (2 * (m + n) + u)) / 8) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · intro H hH hN x
    set b : Fin m → ℝ := fun i => ∑ l, w ((d : ℝ) / n) H i l * x l with hb
    set β := Real.sqrt (∑ i, b i ^ 2) with hβ
    set ξ := Real.sqrt (∑ l, x l ^ 2) with hξ
    have β2 : β ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have ξ2 : ξ ^ 2 = ∑ l, x l ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    change ∑ i, b i ^ 2 ≤ _
    have m0 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases (Real.sqrt_nonneg _ : 0 ≤ β).eq_or_lt with c | β0
    · have c : β = 0 := c.symm
      rw [← β2, c]; have : 0 ≤ ∑ l, x l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      norm_num; positivity
    have ξ0 : 0 < ξ := by
      rcases (Real.sqrt_nonneg _ : 0 ≤ ξ).eq_or_lt with c | c
      · exfalso
        have c : ξ = 0 := c.symm
        rw [c] at ξ2
        have z : ∀ l, x l = 0 := fun l => by
          have := (sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (x l)).1 (by rw [← ξ2]; norm_num) l (mem_univ _)
          simpa using this
        have : ∑ i, b i ^ 2 = 0 := sum_eq_zero fun i _ => by simp [hb, z]
        rw [← β2] at this; nlinarith
      · exact c
    let U : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ => b i / β
    let V : EuclideanSpace ℝ (Fin 1 × Fin n) := WithLp.toLp 2 fun p => x p.2 / ξ
    have nU : ‖U‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      apply le_of_sq_le_sq _ (by positivity)
      rw [one_mul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      apply le_of_eq
      calc _ = ∑ i, (∑ k : Fin 1, U i k * z k) ^ 2 := rfl
        _ = _ := by
            simp only [Fin.sum_univ_one, mul_pow, ← sum_mul, U, Matrix.of_apply, div_pow, ← sum_div]
            rw [← β2, div_self (by positivity), one_mul]
    have nV : ‖V‖ ≤ 1 := by
      have : ‖V‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        change ∑ p : Fin 1 × Fin n, (x p.2 / ξ) ^ 2 = 1
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_one, div_pow, ← sum_div]
        rw [← ξ2, div_self (by positivity)]
      nlinarith [norm_nonneg V]
    have h := h2 H hH hN U nU V nV
    have val : DiagonalSingular.pairing (w ((d : ℝ) / n) H) U V = β / ξ := by
      unfold DiagonalSingular.pairing
      change ∑ i, ∑ l, (∑ _k : Fin 1, b i / β * (x l / ξ)) * w ((d : ℝ) / n) H i l = _
      simp only [Fin.sum_univ_one]
      have : ∀ i, ∑ l, b i / β * (x l / ξ) * w ((d : ℝ) / n) H i l = b i ^ 2 * (1 / (β * ξ)) := by
        intro i
        rw [show b i ^ 2 * (1 / (β * ξ)) = b i / β / ξ * ∑ l, w ((d : ℝ) / n) H i l * x l by change _ = b i / β / ξ * b i; field_simp, mul_sum]
        exact sum_congr rfl fun l _ => by ring
      rw [sum_congr rfl fun i _ => this i, ← sum_mul, ← β2]; field_simp
    rw [val, abs_of_pos (by positivity), div_le_iff₀ ξ0] at h
    rw [← β2, ← ξ2]
    calc β ^ 2 ≤ (4 * y * ξ) ^ 2 := pow_le_pow_left₀ β0.le h 2
      _ = 16 * y ^ 2 * ξ ^ 2 := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [y2]; nlinarith

/-- Y as a sum of squares. -/
def Ysq (δ : ℝ) (H : Fin m → Fin n → Bool) : ℝ := ∑ i, ∑ j, g δ H i j ^ 2

theorem one_placement (hw : HansonWright) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e r q : ℕ) (ρ : (Fin r ⊕ Fin r) ⊕ Fin q ≃ Fin m) (u : ℝ),
    m ≤ n → 1 ≤ r → 1 ≤ u →
    (#((tables m n d e).filter fun H => C * (Real.sqrt (m * Ysq ((d : ℝ) / n) H * u) + m * n * Real.sqrt u + (u + m) * (n + u)) < |tri (F ((d : ℝ) / n) H) ρ|) : ℝ) ≤
      6 * Real.exp (-u) * #(tables m n d e) := by
  obtain ⟨C, C0, bt⟩ := block_tail hw
  refine ⟨640 * C, by positivity, ?_⟩
  intro m n d e r q ρ u hmn hr hu
  have u0 : 0 ≤ u := by linarith
  have card : 2 * r + q = m := by
    have := Fintype.card_congr ρ
    simp only [Fintype.card_sum, Fintype.card_fin] at this; omega
  have m1 : 1 ≤ m := by omega
  have n1 : 1 ≤ n := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have rm : (r : ℝ) ≤ m := by exact_mod_cast (show r ≤ m by omega)
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  set δ : ℝ := (d : ℝ) / n with hδ
  rcases (tables m n d e).eq_empty_or_nonempty with emp | ⟨H1, hH1⟩
  · simp [emp]
  have hr1 : Regular d e H1 := by simpa [tables] using hH1
  have dn : d ≤ n := by
    rw [← hr1.1 ⟨0, m1⟩]; exact (card_le_univ _).trans (by simp)
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 := (div_le_one n0).2 (by exact_mod_cast dn)
  have w1 : ∀ (H : Fin m → Fin n → Bool) i l, |w δ H i l| ≤ 1 := by
    intro H i l; unfold w; rw [abs_le]; split_ifs <;> constructor <;> linarith
  -- the bounds that depend on the class only
  let Φ : (Fin m → Fin n → Bool) → ℝ := fun H => ∑ l, ∑ l', gram (rest δ ρ H) l l' ^ 2
  let p : (Fin m → Fin n → Bool) → ℝ := fun H => ‖(Matrix.of (rest δ ρ H) : Matrix (Fin q) (Fin n) ℝ)‖ ^ 2
  have op : ∀ H (x : Fin n → ℝ), ∑ i, (∑ l, rest δ ρ H i l * x l) ^ 2 ≤ p H * ∑ l, x l ^ 2 := by
    intro H x
    have := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (Matrix.of (rest δ ρ H)) x) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at this
    exact this
  have gm : ∀ (H : Fin m → Fin n → Bool) (l l' : Fin n), |gram (rest δ ρ H) l l'| ≤ m := by
    intro H l l'
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : Fin q, (1 : ℝ) := by
          apply sum_le_sum; intro k _
          rw [abs_mul]; exact mul_le_one₀ (w1 _ _ _) (abs_nonneg _) (w1 _ _ _)
      _ ≤ m := by simp; exact_mod_cast (show q ≤ m by omega)
  have rk : ∀ (H K : Fin m → Fin n → Bool), keep ρ K = keep ρ H → rest δ ρ K = rest δ ρ H := by
    intro H K h; funext c l
    unfold rest w
    rw [show K (ρ (.inr c)) l = H (ρ (.inr c)) l from congr_fun (congr_fun (congrArg Prod.fst h) c) l]
  have R0 : (0 : ℝ) < r * n := by positivity
  let Q : (Fin r → Finset (Fin n)) → (Fin r → Finset (Fin n)) → (Fin m → Fin n → Bool) → Prop := fun I A H =>
    C * (Real.sqrt (Fintype.card (Fin r) * Φ H * u) + Real.sqrt ((m : ℝ) ^ 2 * (r * n) * u) + (u + Fintype.card (Fin r)) * p H) <
      |quad (rest δ ρ H) I A|
  have T := by_class (d := d) (e := e) ρ (fun _ => 0) Q (by
      intro H K h A
      have d1 : dif' ρ K = dif' ρ H := funext fun a => dif_keep ρ h a
      simp only [Q, Φ, p, d1, rk H K h]) (ε := 4 * Real.exp (-u)) (by
      intro H hH
      have := bt (Fin q) (Fin n) (Fin r) (rest δ ρ H) (dif' ρ H) (fun a => #(sel ρ H a)) (halves ρ hH) m (Φ H) (p H) (r * n) u m0
        (gm H) le_rfl (sq_nonneg _) (op H) R0 (by
          calc _ ≤ ∑ _a : Fin r, (n : ℝ) := by
                apply sum_le_sum; intro a _
                have h1 := halves ρ hH a
                have h2 : #(dif' ρ H a) ≤ n := (card_le_univ _).trans (by simp)
                exact_mod_cast (show 2 * #(sel ρ H a) ≤ n by omega)
            _ = _ := by simp) hu
      convert this)
  obtain ⟨N, N1, N2⟩ := operator (d := d) (e := e) hmn n1 u0
  have sub : (tables m n d e).filter (fun H => 640 * C * (Real.sqrt (m * Ysq δ H * u) + m * n * Real.sqrt u + (u + m) * (n + u)) < |tri (F δ H) ρ|) ⊆
      (tables m n d e).filter (fun H => Q (dif' ρ H) (sel ρ H) H) ∪ N := by
    intro H hH
    obtain ⟨h1, h2⟩ := mem_filter.1 hH
    rw [mem_union, mem_filter]
    by_cases hN : H ∈ N
    · exact Or.inr hN
    left
    refine ⟨h1, ?_⟩
    rw [tri_quad] at h2
    refine lt_of_le_of_lt ?_ h2
    have pb : p H ≤ 640 * (n + u) := by
      have nn : ‖(Matrix.of (rest δ ρ H) : Matrix (Fin q) (Fin n) ℝ)‖ ≤ Real.sqrt (640 * (n + u)) := by
        rw [Matrix.l2_opNorm_def]
        apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
        intro x
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine le_trans ?_ (N2 H h1 hN x)
        rw [← Equiv.sum_comp ρ, Fintype.sum_sum_type]
        have : 0 ≤ ∑ a, (∑ l, w δ H (ρ (.inl a)) l * x l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left this)
        rfl
      calc _ ≤ Real.sqrt (640 * (n + u)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nn 2
        _ = _ := Real.sq_sqrt (by positivity)
    have Φb : Φ H ≤ Ysq δ H := by
      have e1 : Φ H = ∑ c : Fin q, ∑ c' : Fin q, g δ H (ρ (.inr c)) (ρ (.inr c')) ^ 2 := by
        have l1 : ∀ l l', gram (rest δ ρ H) l l' ^ 2 = ∑ c : Fin q, ∑ c' : Fin q,
            (rest δ ρ H c l * rest δ ρ H c' l) * (rest δ ρ H c l' * rest δ ρ H c' l') := by
          intro l l'; unfold gram; rw [pow_two, sum_mul_sum]
          exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by ring
        have l2 : ∀ c c' : Fin q, g δ H (ρ (.inr c)) (ρ (.inr c')) ^ 2 = ∑ l, ∑ l',
            (rest δ ρ H c l * rest δ ρ H c' l) * (rest δ ρ H c l' * rest δ ρ H c' l') := by
          intro c c'; unfold g rest; rw [pow_two, sum_mul_sum]
        simp only [Φ, l1, l2]
        rw [sum_congr rfl fun l _ => sum_comm, sum_comm]
        apply sum_congr rfl; intro c _
        rw [sum_congr rfl fun l _ => sum_comm, sum_comm]
      rw [e1]
      unfold Ysq
      rw [← Equiv.sum_comp ρ, Fintype.sum_sum_type]
      refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
      apply sum_le_sum; intro c _
      rw [← Equiv.sum_comp ρ fun j => g δ H (ρ (.inr c)) j ^ 2, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    have Φ0 : 0 ≤ Φ H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [Fintype.card_fin]
    have a1 : Real.sqrt (r * Φ H * u) ≤ Real.sqrt (m * Ysq δ H * u) := by apply Real.sqrt_le_sqrt; gcongr
    have a2 : Real.sqrt ((m : ℝ) ^ 2 * (r * n) * u) ≤ m * n * Real.sqrt u := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt u0]
      apply mul_le_mul_of_nonneg_right _ u0
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    have a3 : (u + r) * p H ≤ 640 * ((u + m) * (n + u)) := by
      calc _ ≤ (u + m) * (640 * (n + u)) := mul_le_mul (by linarith) pb (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have b1 := Real.sqrt_nonneg (m * Ysq δ H * u)
    have b2 : 0 ≤ m * n * Real.sqrt u := by positivity
    rw [show 640 * C * (Real.sqrt (m * Ysq δ H * u) + m * n * Real.sqrt u + (u + m) * (n + u)) =
      C * (640 * (Real.sqrt (m * Ysq δ H * u) + m * n * Real.sqrt u + (u + m) * (n + u))) by ring]
    apply mul_le_mul_of_nonneg_left _ C0.le
    linarith
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans (card_union_le _ _))
  push_cast at this
  linarith

end DiagonalFourth
