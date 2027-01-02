module

public import Review.BallsStripProof.Combine

@[expose] public section

/-! # The fillings of a few lines -/

noncomputable section
namespace BallsStrip
open Finset
open scoped Classical

variable {A B R K : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype K]

/-- Row segments (indexed by place) and column segments with the weights left by the corner z. -/
def fill (R K : Type) [Fintype R] [Fintype K] (d : ℕ) (z : A → B → Bool) :
    Finset ((K → A → Bool) × (R → B → Bool)) :=
  lined (fun a => d - ∑ b, (z a b).toNat) ×ˢ lined (fun b => d - ∑ a, (z a b).toNat)

def left {K L : Type} [Fintype L] (d : ℕ) (y : K → L → Bool) (j : K) : ℕ := d - ∑ l, (y j l).toNat

/-- The number of ways to fill the rest. -/
def num (d : ℕ) (s : (K → A → Bool) × (R → B → Bool)) : ℕ := #(tab (left d s.2) (left d s.1))

def hist {K L : Type} [Fintype K] [Fintype L] (y : K → L → Bool) (v : ℕ) : ℕ :=
  #{j | ∑ l, (y j l).toNat = v}

lemma sum_le {L : Type} [Fintype L] (x : L → Bool) {m : ℕ} (h : Fintype.card L ≤ m) :
    ∑ l, (x l).toNat ≤ m := by
  refine (sum_le_sum fun l _ => Bool.toNat_le (x l)).trans ?_
  simpa using h

lemma left_range {K L : Type} [Fintype L] {d m : ℕ} (h : Fintype.card L ≤ m) (y : K → L → Bool) (j : K) :
    d - m ≤ left d y j ∧ left d y j ≤ d := by
  have := sum_le (y j) h
  unfold left; omega

lemma left_sum {K L : Type} [Fintype K] [Fintype L] {d m : ℕ} (h : Fintype.card L ≤ m) (hd : m ≤ d)
    (w : L → ℕ) {y y' : K → L → Bool} (hy : y ∈ lined w) (hy' : y' ∈ lined w) :
    ∑ j, left d y j = ∑ j, left d y' j := by
  have key : ∀ y ∈ lined (K := K) w, ∑ j, left d y j + ∑ l, w l = Fintype.card K * d := by
    intro y hy
    have hy : ∀ l, ∑ j, (y j l).toNat = w l := by simpa [lined] using hy
    rw [← sum_congr rfl fun l _ => hy l, sum_comm, ← sum_add_distrib]
    rw [← card_univ (α := K), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j _ => ?_
    have := sum_le (y j) h
    unfold left; omega
  have h1 := key y hy
  have h2 := key y' hy'
  omega

/-- After a permutation the margins of two fillings are close. -/
lemma left_match {K L : Type} [Fintype K] [Fintype L] {d m : ℕ} (h : Fintype.card L ≤ m)
    (y y' : K → L → Bool) : ∃ σ : Equiv.Perm K,
      ∑ j, ((left d y j - left d y' (σ j)) + (left d y' (σ j) - left d y j)) ≤
        m * ∑ v ∈ range (m + 1), (hist y v - hist y' v) := by
  obtain ⟨σ, hσ⟩ := matching (fun j => ∑ l, (y j l).toNat) (fun j => ∑ l, (y' j l).toNat) m
    (fun j => sum_le (y j) h)
  refine ⟨σ, le_trans ?_ (Nat.mul_le_mul_left m hσ)⟩
  rw [card_filter, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 := sum_le (y j) h
  have h2 := sum_le (y' (σ j)) h
  unfold left
  split_ifs with hh
  · omega
  · rw [not_not] at hh; omega

/-- The numbers n, d, m: the lines are not many and the density is not extreme. -/
structure Dense (A B R K : Type) [Fintype A] [Fintype B] [Fintype R] [Fintype K]
    (n d m : ℕ) (g : ℝ) : Prop where
  hA : Fintype.card A ≤ m
  hB : Fintype.card B ≤ m
  hR : Fintype.card A + Fintype.card R = n
  hK : Fintype.card B + Fintype.card K = n
  g0 : 0 < g
  g1 : g ≤ 1
  h0 : 384 * ((m : ℝ) + 1) ≤ g ^ 2 * n
  d1 : g * n + m ≤ d
  d2 : g * n + m + d ≤ n

namespace Dense
variable {n d m : ℕ} {g : ℝ} (H : Dense A B R K n d m g)
include H

lemma n0 : (0 : ℝ) < n := by
  have := H.h0
  have g2 : 0 < g ^ 2 := pow_pos H.g0 2
  by_contra h
  have : g ^ 2 * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos g2.le (not_lt.1 h)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma md : m ≤ d := by
  have := H.d1
  have : 0 < g * n := mul_pos H.g0 H.n0
  exact_mod_cast (by linarith : (m : ℝ) ≤ d)

lemma main (a b : ℕ) (r r' : R → ℕ) (c c' : K → ℕ)
    (h1 : ∀ i, d - m ≤ r i ∧ r i ≤ d) (h2 : ∀ i, d - m ≤ r' i ∧ r' i ≤ d) (h3 : ∑ i, r i = ∑ i, r' i)
    (h4 : ∑ i, ((r i - r' i) + (r' i - r i)) ≤ a)
    (k1 : ∀ i, d - m ≤ c i ∧ c i ≤ d) (k2 : ∀ i, d - m ≤ c' i ∧ c' i ≤ d) (k3 : ∑ i, c i = ∑ i, c' i)
    (k4 : ∑ i, ((c i - c' i) + (c' i - c i)) ≤ b) :
    (1 - 192 * ((m : ℝ) + 1) / (g ^ 2 * n)) ^ (a + b) * (#(tab r c) : ℝ) ≤ #(tab r' c') := by
  have n0 := H.n0
  have g0 := H.g0
  have G0 : 0 < g ^ 2 * n := by positivity
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : (Fintype.card A : ℝ) ≤ m := by exact_mod_cast H.hA
  have hB : (Fintype.card B : ℝ) ≤ m := by exact_mod_cast H.hB
  have hA0 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  have hR : (Fintype.card A : ℝ) + Fintype.card R = n := by exact_mod_cast H.hR
  have hK : (Fintype.card B : ℝ) + Fintype.card K = n := by exact_mod_cast H.hK
  have e : ((d - m : ℕ) : ℝ) = d - m := Nat.cast_sub H.md
  have h0 := H.h0
  have d1 := H.d1
  have d2 := H.d2
  refine both (d - m) d n0 g0 H.g1 (by linarith) (by linarith) ?_ (by linarith) (by linarith) ?_ m0
    (by linarith) (by linarith) ?_ a b r r' c c' h1 h2 h3 h4 k1 k2 k3 k4
  · rw [e]; linarith
  · rw [e]; linarith
  · rw [div_le_one G0]; linarith

lemma small : 192 * ((m : ℝ) + 1) / (g ^ 2 * n) ≤ 1 / 2 := by
  have g0 := H.g0
  have n0 := H.n0
  rw [div_le_iff₀ (by positivity)]; linarith [H.h0]

lemma small0 : 0 ≤ 192 * ((m : ℝ) + 1) / (g ^ 2 * n) := by
  have g0 := H.g0
  have n0 := H.n0
  positivity

/-- Any two fillings. -/
theorem all {z : A → B → Bool} {s s' : (K → A → Bool) × (R → B → Bool)} (hs : s ∈ fill R K d z)
    (hs' : s' ∈ fill R K d z) :
    Real.exp (-(1536 * m ^ 2 / g ^ 2)) * (num d s : ℝ) ≤ num d s' := by
  obtain ⟨a1, a2⟩ := mem_product.1 hs
  obtain ⟨b1, b2⟩ := mem_product.1 hs'
  have far : ∀ {T L : Type} [Fintype T] [Fintype L] (y y' : T → L → Bool), Fintype.card L ≤ m →
      Fintype.card T ≤ n → ∑ j, ((left d y j - left d y' j) + (left d y' j - left d y j)) ≤ n * m := by
    intro T L _ _ y y' h h'
    refine le_trans ?_ (Nat.mul_le_mul_right m h')
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun j _ => ?_
    have := left_range (d := d) h y j
    have := left_range (d := d) h y' j
    omega
  have hR := H.hR
  have hK := H.hK
  have h := H.main (n * m) (n * m) (left d s.2) (left d s'.2) (left d s.1) (left d s'.1)
    (left_range H.hB _) (left_range H.hB _) (left_sum H.hB H.md _ a2 b2) (far _ _ H.hB (by omega))
    (left_range H.hA _) (left_range H.hA _) (left_sum H.hA H.md _ a1 b1) (far _ _ H.hA (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  have g0 := H.g0
  have n0 := H.n0
  set x := 192 * ((m : ℝ) + 1) / (g ^ 2 * n) with hx
  have x0 : 0 ≤ x := H.small0
  have x1 : x ≤ 1 / 2 := H.small
  have e1 : Real.exp (-(2 * x)) ≤ 1 - x := by
    have p : 0 < 1 - x := by linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) p]
    refine le_trans ?_ (Real.add_one_le_exp (2 * x))
    rw [inv_le_iff_one_le_mul₀ p]; nlinarith
  calc Real.exp (-(1536 * m ^ 2 / g ^ 2)) ≤ Real.exp ((n * m + n * m : ℕ) * (-(2 * x))) := by
        refine Real.exp_le_exp.2 ?_
        have : ((n * m + n * m : ℕ) : ℝ) * (-(2 * x)) = -(768 * (m * (m + 1)) / g ^ 2) := by
          rw [hx]; push_cast; field_simp; ring
        rw [this, neg_le_neg_iff]
        have : (m : ℝ) * (m + 1) ≤ 2 * m ^ 2 := by
          have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
          have : (m : ℝ) ≤ m ^ 2 := by exact_mod_cast this
          nlinarith
        rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    _ = Real.exp (-(2 * x)) ^ (n * m + n * m) := by rw [Real.exp_natCast_mul]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le e1 _

lemma hist_close {T L : Type} [Fintype T] [Fintype L] {y y' : T → L → Bool} {q : ℕ → ℝ} {l : ℝ}
    (h : ∀ v ∈ range (m + 1), |(hist y v : ℝ) - q v| ≤ l)
    (h' : ∀ v ∈ range (m + 1), |(hist y' v : ℝ) - q v| ≤ l) :
    ((m * ∑ v ∈ range (m + 1), (hist y v - hist y' v) : ℕ) : ℝ) ≤ m * ((m + 1) * (2 * l)) := by
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have : ((m : ℝ) + 1) * (2 * l) = ∑ _v ∈ range (m + 1), 2 * l := by simp
  rw [this]
  refine sum_le_sum fun v hv => ?_
  have a1 := abs_le.1 (h v hv)
  have a2 := abs_le.1 (h' v hv)
  rcases le_total (hist y v) (hist y' v) with hh | hh
  · rw [Nat.sub_eq_zero_of_le hh]; push_cast; linarith [abs_nonneg ((hist y v : ℝ) - q v), h v hv]
  · rw [Nat.cast_sub hh]; linarith

/-- Two fillings with nearly the same histograms. -/
theorem near {z : A → B → Bool} {s s' : (K → A → Bool) × (R → B → Bool)} (hs : s ∈ fill R K d z)
    (hs' : s' ∈ fill R K d z) {q1 q2 : ℕ → ℝ} {l : ℝ}
    (h1 : ∀ v ∈ range (m + 1), |(hist s.1 v : ℝ) - q1 v| ≤ l)
    (h1' : ∀ v ∈ range (m + 1), |(hist s'.1 v : ℝ) - q1 v| ≤ l)
    (h2 : ∀ v ∈ range (m + 1), |(hist s.2 v : ℝ) - q2 v| ≤ l)
    (h2' : ∀ v ∈ range (m + 1), |(hist s'.2 v : ℝ) - q2 v| ≤ l) :
    (1 - 4 * m * (m + 1) * l * (192 * ((m : ℝ) + 1) / (g ^ 2 * n))) * (num d s : ℝ) ≤ num d s' := by
  obtain ⟨a1, a2⟩ := mem_product.1 hs
  obtain ⟨b1, b2⟩ := mem_product.1 hs'
  obtain ⟨σ, hσ⟩ := left_match (d := d) H.hB s.2 s'.2
  obtain ⟨τ, hτ⟩ := left_match (d := d) H.hA s.1 s'.1
  have c1 := H.hist_close h2 h2'
  have c2 := H.hist_close h1 h1'
  set a := m * ∑ v ∈ range (m + 1), (hist s.2 v - hist s'.2 v)
  set b := m * ∑ v ∈ range (m + 1), (hist s.1 v - hist s'.1 v)
  have h := H.main a b (left d s.2) (fun i => left d s'.2 (σ i)) (left d s.1) (fun j => left d s'.1 (τ j))
    (left_range H.hB _) (fun i => left_range H.hB _ _)
    ((left_sum H.hB H.md _ a2 b2).trans (Equiv.sum_comp σ _).symm) hσ
    (left_range H.hA _) (fun i => left_range H.hA _ _)
    ((left_sum H.hA H.md _ a1 b1).trans (Equiv.sum_comp τ _).symm) hτ
  rw [tab_perm (left d s'.2) _ σ, tab_transpose, tab_transpose _ (fun j => left d s'.1 (τ j)),
    tab_perm (left d s'.1) _ τ] at h
  rw [← tab_transpose, ← tab_transpose (left d s'.2)] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  set x := 192 * ((m : ℝ) + 1) / (g ^ 2 * n) with hx
  have x0 : 0 ≤ x := H.small0
  have x1 : x ≤ 1 / 2 := H.small
  have bern := one_add_mul_le_pow (a := -x) (by linarith) (a + b)
  rw [← sub_eq_add_neg] at bern
  refine le_trans ?_ bern
  push_cast
  have : ((a : ℝ) + b) * x ≤ (4 * m * (m + 1) * l) * x := by gcongr; linarith
  linarith

end Dense

/-! ## Rare histograms -/

/-- A histogram is off by more than l somewhere. -/
def Off {K L : Type} [Fintype K] [Fintype L] (q : ℕ → ℝ) (m : ℕ) (l : ℝ) (y : K → L → Bool) : Prop :=
  ∃ v ∈ range (m + 1), l < |(hist y v : ℝ) - q v|

lemma lined_bad {K L : Type} [Fintype K] [Fintype L] (w : L → ℕ) (hw : ∀ l, w l ≤ Fintype.card K)
    (k0 : 0 < Fintype.card K) (m : ℕ) :
    ∃ q : ℕ → ℝ, ∀ l : ℝ, 0 ≤ l → l ≤ 2 * Fintype.card K →
      (#{y ∈ lined (K := K) w | Off q m l y} : ℝ) ≤
        (m + 1) * (((Fintype.card K : ℝ) + 1) ^ Fintype.card L *
          (2 * Real.exp (-(l ^ 2 / (4 * Fintype.card K))))) * #(lined (K := K) w) := by
  have h := fun v : ℕ => lined_tail (K := K) w hw (fun x => if ∑ l, (x l).toNat = v then 1 else 0)
    (fun x => by positivity) (fun x => by split_ifs <;> norm_num) k0
  choose q hq using h
  refine ⟨q, fun l l0 l1 => ?_⟩
  have e : ∀ (y : K → L → Bool) v, (hist y v : ℝ) = ∑ j, if ∑ l, (y j l).toNat = v then (1 : ℝ) else 0 := by
    intro y v; unfold hist; rw [card_filter]; push_cast; rfl
  have h1 : #{y ∈ lined (K := K) w | Off q m l y} ≤
      ∑ v ∈ range (m + 1), #{y ∈ lined (K := K) w | l < |(hist y v : ℝ) - q v|} := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro y hy
    obtain ⟨hy, v, hv, h⟩ := mem_filter.1 hy
    exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨hy, h⟩⟩
  have h2 : (#{y ∈ lined (K := K) w | Off q m l y} : ℝ) ≤
      ∑ v ∈ range (m + 1), (#{y ∈ lined (K := K) w | l < |(hist y v : ℝ) - q v|} : ℝ) := by exact_mod_cast h1
  refine h2.trans ?_
  calc _ ≤ ∑ _v ∈ range (m + 1), ((Fintype.card K : ℝ) + 1) ^ Fintype.card L *
          (2 * Real.exp (-(l ^ 2 / (4 * Fintype.card K)))) * #(lined (K := K) w) := by
        refine sum_le_sum fun v _ => ?_
        simp only [e]
        exact hq v l l0 l1
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The fillings with an unusual histogram are rare. -/
theorem Dense.bad {n d m : ℕ} {g : ℝ} (H : Dense A B R K n d m g) (z : A → B → Bool) :
    ∃ q1 q2 : ℕ → ℝ, ∀ l : ℝ, 0 ≤ l → l ≤ n →
      (#{s ∈ fill R K d z | ¬ (¬ Off q1 m l s.1 ∧ ¬ Off q2 m l s.2)} : ℝ) ≤
        4 * (m + 1) * ((n : ℝ) + 1) ^ m * Real.exp (-(l ^ 2 / (4 * n))) * #(fill R K d z) := by
  have n0 := H.n0
  have g0 := H.g0
  have gn : 0 < g * n := by positivity
  have hA : (Fintype.card A : ℝ) ≤ m := by exact_mod_cast H.hA
  have hB : (Fintype.card B : ℝ) ≤ m := by exact_mod_cast H.hB
  have hR : (Fintype.card A : ℝ) + Fintype.card R = n := by exact_mod_cast H.hR
  have hK : (Fintype.card B : ℝ) + Fintype.card K = n := by exact_mod_cast H.hK
  have hA0 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  have d1 := H.d1
  have d2 := H.d2
  have dR : (d : ℝ) ≤ Fintype.card R := by linarith
  have dK : (d : ℝ) ≤ Fintype.card K := by linarith
  have dR' : d ≤ Fintype.card R := by exact_mod_cast dR
  have dK' : d ≤ Fintype.card K := by exact_mod_cast dK
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have R0 : (0 : ℝ) < Fintype.card R := by linarith
  have K0 : (0 : ℝ) < Fintype.card K := by linarith
  obtain ⟨q1, h1⟩ := lined_bad (K := K) (fun a => d - ∑ b, (z a b).toNat) (fun a => by omega)
    (by exact_mod_cast K0) m
  obtain ⟨q2, h2⟩ := lined_bad (K := R) (fun b => d - ∑ a, (z a b).toNat) (fun a => by omega)
    (by exact_mod_cast R0) m
  refine ⟨q1, q2, fun l l0 l1 => ?_⟩
  have b1 := h1 l l0 (by linarith)
  have b2 := h2 l l0 (by linarith)
  set F1 := lined (K := K) (fun a => d - ∑ b, (z a b).toNat)
  set F2 := lined (K := R) (fun b => d - ∑ a, (z a b).toNat)
  have hF : fill R K d z = F1 ×ˢ F2 := rfl
  have gen : ∀ (k L : ℕ), (0 : ℝ) < k → k ≤ n → L ≤ m →
      ((m : ℝ) + 1) * (((k : ℝ) + 1) ^ L * (2 * Real.exp (-(l ^ 2 / (4 * k))))) ≤
      (m + 1) * (((n : ℝ) + 1) ^ m * (2 * Real.exp (-(l ^ 2 / (4 * n))))) := by
    intro k L k0 hk hL
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have p1 : ((k : ℝ) + 1) ^ L ≤ ((n : ℝ) + 1) ^ m :=
      (pow_le_pow_left₀ (by positivity) (by linarith) L).trans (pow_le_pow_right₀ (by linarith) hL)
    gcongr
  have c1 := gen (Fintype.card K) (Fintype.card A) K0 (by have := H.hK; omega) H.hA
  have c2 := gen (Fintype.card R) (Fintype.card B) R0 (by have := H.hR; omega) H.hB
  have b1' := b1.trans (mul_le_mul_of_nonneg_right c1 (Nat.cast_nonneg _))
  have b2' := b2.trans (mul_le_mul_of_nonneg_right c2 (Nat.cast_nonneg _))
  have cover : #{s ∈ fill R K d z | ¬ (¬ Off q1 m l s.1 ∧ ¬ Off q2 m l s.2)} ≤
      #{y ∈ F1 | Off q1 m l y} * #F2 +
      #F1 * #{y ∈ F2 | Off q2 m l y} := by
    rw [← card_product, ← card_product]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro s hs
    obtain ⟨hs, hn⟩ := mem_filter.1 hs
    obtain ⟨s1, s2⟩ := mem_product.1 (hF ▸ hs)
    rw [not_and_or] at hn
    rw [not_not, not_not] at hn
    rcases hn with h | h
    · exact mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨s1, h⟩, s2⟩)
    · exact mem_union_right _ (mem_product.2 ⟨s1, mem_filter.2 ⟨s2, h⟩⟩)
  refine (Nat.cast_le.2 cover).trans ?_
  rw [hF, card_product]
  push_cast
  have f1 : (0 : ℝ) ≤ #F1 := Nat.cast_nonneg _
  have f2 : (0 : ℝ) ≤ #F2 := Nat.cast_nonneg _
  have t1 := mul_le_mul_of_nonneg_right b1' f2
  have t2 := mul_le_mul_of_nonneg_left b2' f1
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  ring

end BallsStrip
