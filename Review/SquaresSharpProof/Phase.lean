module

public import Review.SquaresAtomsProof.Split

@[expose] public section

/-! # One column under given row phases -/

noncomputable section
namespace SquaresSh
open Finset SquaresAt
open scoped Classical

variable {n q : ℕ}

/-- The phase of row i at the frequency z. -/
def th (y : Fin n → ZMod (n + 1)) (v : Fin n → ZMod q) (z : ZMod q) (i : Fin n) : ℝ := (y i).valMinAbs / (n + 1 : ℕ) + (z * v i).valMinAbs / q

/-- The sum of squared distances. -/
def Sq (y : Fin n → ZMod (n + 1)) (v : Fin n → ZMod q) (z : ZMod q) (u : ZMod (n + 1)) : ℝ := ∑ i, nd (th y v z i + u.valMinAbs / (n + 1 : ℕ)) ^ 2

lemma Sq_nonneg (y : Fin n → ZMod (n + 1)) (v : Fin n → ZMod q) (z : ZMod q) (u : ZMod (n + 1)) : 0 ≤ Sq y v z u := sum_nonneg fun _ _ => sq_nonneg _

/-- The integrand of one column. -/
def fc [NeZero q] (κ : ℝ) (y : Fin n → ZMod (n + 1)) (v : Fin n → ZMod q) : ℝ :=
  1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), Real.exp (-(32 * κ * Sq y v z u)))

lemma dist_cross [NeZero q] (z z' x x' : ZMod q) (a b : ℝ) (α β : ℝ) :
    dist ((z - z') * (x - x')) ^ 2 ≤ 4 * (nd (a + (z * x).valMinAbs / q + α) ^ 2 + nd (a + (z' * x).valMinAbs / q + β) ^ 2 +
      nd (b + (z * x').valMinAbs / q + α) ^ 2 + nd (b + (z' * x').valMinAbs / q + β) ^ 2) := by
  have e : dist ((z - z') * (x - x')) = nd ((((z * x).valMinAbs - (z' * x).valMinAbs - (z * x').valMinAbs + (z' * x').valMinAbs : ℤ) : ℝ) / q) := by
    rw [nd_dist]; congr 1; push_cast; ring
  obtain ⟨p1, h1⟩ : ∃ p, p = a + ((z * x).valMinAbs : ℝ) / q + α := ⟨_, rfl⟩
  obtain ⟨p2, h2⟩ : ∃ p, p = a + ((z' * x).valMinAbs : ℝ) / q + β := ⟨_, rfl⟩
  obtain ⟨p3, h3⟩ : ∃ p, p = b + ((z * x').valMinAbs : ℝ) / q + α := ⟨_, rfl⟩
  obtain ⟨p4, h4⟩ : ∃ p, p = b + ((z' * x').valMinAbs : ℝ) / q + β := ⟨_, rfl⟩
  have e2 : (((z * x).valMinAbs - (z' * x).valMinAbs - (z * x').valMinAbs + (z' * x').valMinAbs : ℤ) : ℝ) / q = (p1 + -p2) + (-p3 + p4) := by
    rw [h1, h2, h3, h4]; push_cast; ring
  rw [e, e2, ← h1, ← h2, ← h3, ← h4]
  have t : nd ((p1 + -p2) + (-p3 + p4)) ≤ nd p1 + nd p2 + nd p3 + nd p4 := by
    have a1 := nd_add (p1 + -p2) (-p3 + p4)
    have a2 := nd_add p1 (-p2)
    have a3 := nd_add (-p3) p4
    rw [nd_neg] at a2 a3
    linarith
  have t0 := nd_nonneg ((p1 + -p2) + (-p3 + p4))
  calc _ ≤ (nd p1 + nd p2 + nd p3 + nd p4) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (nd p1 - nd p2), sq_nonneg (nd p1 - nd p3), sq_nonneg (nd p1 - nd p4), sq_nonneg (nd p2 - nd p3), sq_nonneg (nd p2 - nd p4), sq_nonneg (nd p3 - nd p4)]

/-- The three factors of one column. -/
theorem fc_le [NeZero q] (n0 : 0 < n) {κ : ℝ} (hκ : 0 < κ) (y : Fin n → ZMod (n + 1)) (v : Fin n → ZMod q) :
    ∃ zs us, fc κ y v ≤ 1 / (n + 1 : ℕ) * (4 * (1 + 2 * (n + 1 : ℕ) / Real.sqrt (8 * κ * n))) * T κ v * Real.exp (-(8 * κ * Sq y v zs us)) := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  obtain ⟨⟨zs, us⟩, hs⟩ := Finite.exists_min fun r : ZMod q × ZMod (n + 1) => Sq y v r.1 r.2
  have hz : ∀ z, ∃ u, ∀ u', Sq y v z u ≤ Sq y v z u' := fun z => Finite.exists_min fun u => Sq y v z u
  choose uz huz using hz
  refine ⟨zs, us, ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (1 + 2 * ((n + 1 : ℕ) : ℝ) / Real.sqrt (8 * κ * n)) := ⟨_, rfl⟩
  rw [← hK]
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(8 * κ * Sq y v zs us)) := ⟨_, rfl⟩
  rw [← hE]
  have first : ∀ z, ∑ u : ZMod (n + 1), Real.exp (-(8 * κ * Sq y v z u)) ≤ K := by
    intro z
    have sec : ∀ u, Real.exp (-(8 * κ * Sq y v z u)) ≤ (1 / n) * ∑ i, Real.exp (-(8 * κ * n * nd (th y v z i + (u : ZMod (n + 1)).valMinAbs / (n + 1 : ℕ)) ^ 2)) := by
      intro u
      refine le_trans (le_of_eq ?_) (exp_mean n0 _)
      congr 1; unfold Sq
      rw [sum_neg_distrib, ← mul_sum]
      generalize ∑ i, nd (th y v z i + (u.valMinAbs : ℝ) / (n + 1 : ℕ)) ^ 2 = S0
      field_simp
    calc _ ≤ ∑ u : ZMod (n + 1), (1 / n : ℝ) * ∑ i, Real.exp (-(8 * κ * n * nd (th y v z i + u.valMinAbs / (n + 1 : ℕ)) ^ 2)) := sum_le_sum fun u _ => sec u
      _ = (1 / n : ℝ) * ∑ i, ∑ u : ZMod (n + 1), Real.exp (-(8 * κ * n * nd (th y v z i + u.valMinAbs / (n + 1 : ℕ)) ^ 2)) := by rw [← mul_sum, sum_comm]
      _ ≤ (1 / n : ℝ) * ∑ _i : Fin n, K := by gcongr with i _; rw [hK]; exact shift_sum (n + 1) (by positivity) _
      _ = _ := by simp; field_simp
  have second : ∀ z, Real.exp (-(16 * κ * Sq y v z (uz z))) ≤ (1 / n) * ∑ b : Fin n, Real.exp (-κ * energy (z - zs) fun i => v i - v b) := by
    intro z
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_mean n0 _)
    rw [← mul_sum]
    have a : ∑ b : Fin n, energy (z - zs) (fun i => v i - v b) ≤ 16 * (n * Sq y v z (uz z)) := by
      calc _ ≤ ∑ b : Fin n, ∑ i, 4 * (nd (th y v z i + (uz z).valMinAbs / (n + 1 : ℕ)) ^ 2 + nd (th y v zs i + us.valMinAbs / (n + 1 : ℕ)) ^ 2 +
              nd (th y v z b + (uz z).valMinAbs / (n + 1 : ℕ)) ^ 2 + nd (th y v zs b + us.valMinAbs / (n + 1 : ℕ)) ^ 2) :=
            sum_le_sum fun b _ => sum_le_sum fun i _ => dist_cross z zs (v i) (v b) _ _ _ _
        _ = 8 * (n * (Sq y v z (uz z) + Sq y v zs us)) := by
            unfold Sq
            simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by have h := hs (z, uz z); dsimp only at h; nlinarith [mul_le_mul_of_nonneg_left h nr.le]
    have h2 : (1 / n : ℝ) * (κ * ∑ b : Fin n, energy (z - zs) (fun i => v i - v b)) ≤ (1 / n) * (κ * (16 * (n * Sq y v z (uz z)))) := by gcongr
    have h3 : (1 / n : ℝ) * (κ * (16 * (n * Sq y v z (uz z)))) = 16 * κ * Sq y v z (uz z) := by field_simp
    linarith
  have each : ∀ z u, Real.exp (-(32 * κ * Sq y v z u)) ≤ Real.exp (-(8 * κ * Sq y v z u)) * (Real.exp (-(16 * κ * Sq y v z (uz z))) * E) := by
    intro z u
    rw [hE, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (huz z u) hκ.le
    have h2 := mul_le_mul_of_nonneg_left (hs (z, u)) hκ.le
    dsimp only at h2
    linarith
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have T1 : 1 / q * ∑ z : ZMod q, (1 / n : ℝ) * ∑ b : Fin n, Real.exp (-κ * energy (z - zs) fun i => v i - v b) ≤ T κ v := by
    calc _ = (1 / n : ℝ) * ∑ b : Fin n, term κ v b := by
          unfold term
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          refine (Equiv.sum_comp (Equiv.subRight zs) fun z => 1 / (q : ℝ) * (1 / n * Real.exp (-κ * energy z fun i => v i - v b))).trans ?_
          exact sum_congr rfl fun z _ => by ring
      _ ≤ (1 / n : ℝ) * ∑ _b : Fin n, T κ v := by gcongr with b _; exact term_le _ _ _
      _ = _ := by simp; field_simp
  calc fc κ y v ≤ 1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * ∑ u : ZMod (n + 1), Real.exp (-(8 * κ * Sq y v z u)) * (Real.exp (-(16 * κ * Sq y v z (uz z))) * E)) := by
        unfold fc; gcongr with z _ u _; exact each z u
    _ ≤ 1 / q * ∑ z : ZMod q, (1 / (n + 1 : ℕ) * (K * (((1 / n) * ∑ b : Fin n, Real.exp (-κ * energy (z - zs) fun i => v i - v b)) * E))) := by
        gcongr with z _
        rw [← sum_mul]
        gcongr
        · exact first z
        · exact second z
    _ = 1 / (n + 1 : ℕ) * K * (1 / q * ∑ z : ZMod q, (1 / n : ℝ) * ∑ b : Fin n, Real.exp (-κ * energy (z - zs) fun i => v i - v b)) * E := by
        simp only [mul_sum, sum_mul]; exact sum_congr rfl fun z _ => sum_congr rfl fun b _ => by ring
    _ ≤ _ := by gcongr

/-- Sums over all arrays with a pivot coordinate. -/
lemma pivot {N : ℕ} [NeZero N] (b : Fin n) (g : ZMod N → Fin n → ZMod N → ℝ) (g0 : ∀ s i r, 0 ≤ g s i r) {K : ℝ} (h1 : ∀ s, g s b s ≤ 1) (h2 : ∀ s i, ∑ r, g s i r ≤ K) :
    ∑ y : Fin n → ZMod N, ∏ i, g (y b) i (y i) ≤ N * K ^ (n - 1) := by
  let G : ZMod N → Fin n → ZMod N → ℝ := fun s i r => if i = b then (if r = s then g s i r else 0) else g s i r
  have e : ∀ y : Fin n → ZMod N, ∏ i, g (y b) i (y i) ≤ ∑ s, ∏ i, G s i (y i) := by
    intro y
    have G0 : ∀ s i r, 0 ≤ G s i r := fun s i r => by simp only [G]; split_ifs <;> first | exact g0 _ _ _ | exact le_rfl
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun s => ∏ i, G s i (y i)) (fun s _ => prod_nonneg fun i _ => G0 _ _ _) (mem_univ (y b)))
    refine prod_congr rfl fun i _ => ?_
    simp only [G]
    split_ifs with h1 h2
    · rfl
    · exact absurd (congrArg y h1) h2
    · rfl
  have K0 : ∀ i : Fin n, 0 ≤ K := fun i => (sum_nonneg fun r _ => g0 0 i r).trans (h2 0 i)
  calc _ ≤ ∑ y : Fin n → ZMod N, ∑ s, ∏ i, G s i (y i) := sum_le_sum fun y _ => e y
    _ = ∑ s, ∏ i, ∑ r, G s i r := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod N))) (fun i r => G s i r)).symm
        rw [Fintype.piFinset_univ] at h
        exact h
    _ ≤ ∑ _s : ZMod N, ∏ i : Fin n, if i = b then 1 else K := by
        refine sum_le_sum fun s _ => prod_le_prod₀ (fun i _ => sum_nonneg fun r _ => by simp only [G]; split_ifs <;> first | exact g0 _ _ _ | exact le_rfl) fun i _ => ?_
        by_cases hi : i = b
        · simp only [G, ite_eq_left hi]
          rw [sum_ite_eq' univ s, ite_eq_left (mem_univ _), hi]; exact h1 s
        · simp only [G, ite_eq_right hi]; exact h2 s i
    _ = _ := by
        rw [prod_ite, prod_const_one, one_mul, prod_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        congr 2
        rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- The last factor, summed over the row phases. -/
theorem last_sum [NeZero q] (n0 : 0 < n) {c : ℝ} (hc : 0 < c) (v : Fin n → ZMod q) (zs : (Fin n → ZMod (n + 1)) → ZMod q) (us : (Fin n → ZMod (n + 1)) → ZMod (n + 1)) :
    ∑ y : Fin n → ZMod (n + 1), Real.exp (-(4 * c * Sq y v (zs y) (us y))) ≤ q * (n * ((n + 1 : ℕ) * (4 * (1 + 2 * (n + 1 : ℕ) / Real.sqrt c)) ^ (n - 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  let g : ZMod q → Fin n → ZMod (n + 1) → Fin n → ZMod (n + 1) → ℝ := fun z b s i r =>
    Real.exp (-(c * nd (((z * v i).valMinAbs / q - (z * v b).valMinAbs / q - s.valMinAbs / (n + 1 : ℕ)) + r.valMinAbs / (n + 1 : ℕ)) ^ 2))
  have pt : ∀ y : Fin n → ZMod (n + 1), Real.exp (-(4 * c * Sq y v (zs y) (us y))) ≤ ∑ z : ZMod q, ∑ b : Fin n, ∏ i, g z b (y b) i (y i) := by
    intro y
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w = fun i => th y v (zs y) i + (us y).valMinAbs / (n + 1 : ℕ) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := Finite.exists_min fun i => nd (w i) ^ 2
    have h1 : n * nd (w b) ^ 2 ≤ Sq y v (zs y) (us y) := by
      calc _ = ∑ _i : Fin n, nd (w b) ^ 2 := by simp
        _ ≤ ∑ i, nd (w i) ^ 2 := sum_le_sum fun i _ => hb i
        _ = _ := by rw [hw]; rfl
    have h2 : ∑ i, nd (w i + -w b) ^ 2 ≤ 4 * Sq y v (zs y) (us y) := by
      calc _ ≤ ∑ i, (2 * nd (w i) ^ 2 + 2 * nd (w b) ^ 2) := by
            refine sum_le_sum fun i _ => ?_
            have a := nd_add (w i) (-w b)
            rw [nd_neg] at a
            have a0 := nd_nonneg (w i + -w b)
            nlinarith [sq_nonneg (nd (w i) - nd (w b))]
        _ = 2 * Sq y v (zs y) (us y) + 2 * (n * nd (w b) ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : ∑ i, nd (w i) ^ 2 = Sq y v (zs y) (us y) := by rw [hw]; rfl
            rw [this]; ring
        _ ≤ _ := by linarith
    have p0 : ∀ z b, 0 ≤ ∏ i, g z b (y b) i (y i) := fun z b => prod_nonneg fun i _ => (Real.exp_pos _).le
    refine le_trans ?_ (single_le_sum (f := fun z => ∑ b : Fin n, ∏ i, g z b (y b) i (y i)) (fun z _ => sum_nonneg fun b _ => p0 z b) (mem_univ (zs y)))
    refine le_trans ?_ (single_le_sum (f := fun b => ∏ i, g (zs y) b (y b) i (y i)) (fun b _ => p0 _ b) (mem_univ b))
    simp only [g]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
    have e : ∀ i, ((zs y * v i).valMinAbs : ℝ) / q - (zs y * v b).valMinAbs / q - (y b).valMinAbs / (n + 1 : ℕ) + (y i).valMinAbs / (n + 1 : ℕ) = w i + -w b := by
      intro i; rw [hw]; unfold th; ring
    simp only [e]
    calc _ ≤ c * (4 * Sq y v (zs y) (us y)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ y : Fin n → ZMod (n + 1), ∑ z : ZMod q, ∑ b : Fin n, ∏ i, g z b (y b) i (y i) := sum_le_sum fun y _ => pt y
    _ = ∑ z : ZMod q, ∑ b : Fin n, ∑ y : Fin n → ZMod (n + 1), ∏ i, g z b (y b) i (y i) := by
        rw [sum_comm]; exact sum_congr rfl fun z _ => sum_comm
    _ ≤ ∑ _z : ZMod q, ∑ _b : Fin n, ((n + 1 : ℕ) * (4 * (1 + 2 * (n + 1 : ℕ) / Real.sqrt c)) ^ (n - 1)) := by
        refine sum_le_sum fun z _ => sum_le_sum fun b _ => pivot b (g z b) (fun _ _ _ => (Real.exp_pos _).le) (fun s => ?_) fun s i => ?_
        · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (sq_nonneg _)))
        · exact shift_sum (n + 1) hc _
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul]

end SquaresSh
