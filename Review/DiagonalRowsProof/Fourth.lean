module

public import Review.DiagonalRowsProof.Split
public import Review.DiagonalRowsProof.Sums

@[expose] public section

/-! # The mean of the fourth moment under a bounded number of prescribed rows -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {h m n a c : ℕ} {p : ℝ}

section linear
variable (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool)

lemma avU_congr {f g : (Fin m → Fin n → Bool) → ℝ} (H : ∀ X ∈ comp a c ρ U, f X = g X) : avU a c ρ U f = avU a c ρ U g := by
  unfold avU; rw [sum_congr rfl H]

lemma avU_add (f g : (Fin m → Fin n → Bool) → ℝ) : avU a c ρ U (fun X => f X + g X) = avU a c ρ U f + avU a c ρ U g := by
  unfold avU; rw [sum_add_distrib, add_div]

lemma avU_mul (k : ℝ) (f : (Fin m → Fin n → Bool) → ℝ) : avU a c ρ U (fun X => k * f X) = k * avU a c ρ U f := by
  unfold avU; rw [← mul_sum, mul_div_assoc]

lemma avU_sum {ι : Type} (S : Finset ι) (f : ι → (Fin m → Fin n → Bool) → ℝ) :
    avU a c ρ U (fun X => ∑ i ∈ S, f i X) = ∑ i ∈ S, avU a c ρ U (f i) := by
  unfold avU; rw [sum_comm, sum_div]

lemma avU_const (hc : 0 < #(comp a c ρ U)) (k : ℝ) : avU a c ρ U (fun _ => k) = k := by
  have : (0 : ℝ) < #(comp a c ρ U) := by exact_mod_cast hc
  unfold avU; rw [sum_const, nsmul_eq_mul]; field_simp

lemma avU_mono {f g : (Fin m → Fin n → Bool) → ℝ} (H : ∀ X ∈ comp a c ρ U, f X ≤ g X) : avU a c ρ U f ≤ avU a c ρ U g := by
  unfold avU; gcongr with X hX; exact H X hX

end linear

/-- The places without a prescribed row. -/
def resid (ρ : Fin h ↪ Fin m) : Finset (Fin m) := univ.filter fun k => ∀ q, ρ q ≠ k

lemma resid_split (ρ : Fin h ↪ Fin m) (f : Fin m → ℝ) : ∑ k, f k = ∑ q, f (ρ q) + ∑ k ∈ resid ρ, f k := by
  have : (univ : Finset (Fin m)) \ univ.map ρ = resid ρ := by ext k; simp [resid]
  rw [← sum_sdiff (subset_univ (univ.map ρ)), this, sum_map, add_comm]

lemma card_resid (ρ : Fin h ↪ Fin m) : (#(resid ρ) : ℝ) = m - h := by
  have := resid_split ρ fun _ => 1
  simp at this; linarith

/-- The fourth moment of the residual rows. -/
def YX (p : ℝ) (ρ : Fin h ↪ Fin m) (X : Fin m → Fin n → Bool) : ℝ := ∑ i ∈ resid ρ, ∑ j ∈ resid ρ, lap p (X i) (X j) ^ 2

/-- The fourth moment. -/
def YY (p : ℝ) (X : Fin m → Fin n → Bool) : ℝ := ∑ i, ∑ j, lap p (X i) (X j) ^ 2

/-- The leading part of the mean for M rows. -/
def Phi (M n s : ℝ) : ℝ := n ^ 2 * s ^ 2 * (M + 1) + n * s ^ 2 * (M ^ 2 + M) - (1 - 2 * s) * s * n * M + M ^ 2 * s ^ 2

lemma col_zero (hc : (c : ℝ) = p * m) {X : Fin m → Fin n → Bool} (hX : Regular a c X) (l : Fin n) : ∑ k, bit p (X k l) = 0 := by
  unfold bit
  rw [sum_sub_distrib, real_ones (x := fun k => X k l) (hX.2 l), hc]; simp [mul_comm]

/-- The column sums of the residual rows are fixed. -/
def rs (p : ℝ) (U : Fin h → Fin n → Bool) (l : Fin n) : ℝ := -∑ q, bit p (U q l)

lemma resid_col (hc : (c : ℝ) = p * m) {ρ : Fin h ↪ Fin m} {U : Fin h → Fin n → Bool} {X : Fin m → Fin n → Bool} (hX : X ∈ comp a c ρ U)
    (l : Fin n) : ∑ k ∈ resid ρ, bit p (X k l) = rs p U l := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
  have := resid_split ρ fun k => bit p (X k l)
  rw [col_zero hc h1 l] at this
  simp only [h2] at this
  unfold rs; linarith

/-- The part of the three-row identity that the prescribed rows determine. -/
def fixedPart (p : ℝ) (M : ℝ) (U : Fin h → Fin n → Bool) : ℝ :=
  2 * M ^ 2 * (n * (p * (1 - p))) ^ 2 - 4 * (n * (p * (1 - p))) * ∑ l, rs p U l ^ 2 +
    ∑ l, (M * (p * (1 - p)) + (1 - 2 * p) * rs p U l - (1 - 2 * (p * (1 - p)))) * (2 * M * (M * (p * (1 - p)) + (1 - 2 * p) * rs p U l) - 2 * rs p U l ^ 2)

/-- The three-row identity for the residual rows. -/
lemma residual_identity (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool)
    {X : Fin m → Fin n → Bool} (hX : X ∈ comp a c ρ U) :
    2 * ((#(resid ρ) : ℝ) - 1) * YX p ρ X = ∑ i ∈ resid ρ, ∑ j ∈ resid ρ, ∑ k ∈ resid ρ with k ≠ i ∧ k ≠ j, tdiff p X i j k +
      2 * ∑ k ∈ resid ρ, (∑ q, lap p (U q) (X k)) ^ 2 + fixedPart p #(resid ρ) U := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
  have w : ∀ k, X k ∈ words n a := fun k => mem_filter.2 ⟨mem_univ _, h1.1 k⟩
  have T := triple_sum (fun k l => bit p (X k l)) (resid ρ) (s := p * (1 - p)) (c := 1 - 2 * p) (N := n * (p * (1 - p)))
    (fun k l => by unfold bit; cases X k l <;> simp <;> ring) (fun k _ => lap_self ha (w k))
    (fun i j l => by unfold bit; cases X i l <;> cases X j l <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> push_cast <;> ring)
  simp only [resid_col hc hX] at T
  have g : ∀ i j, gr (fun k l => bit p (X k l)) i j = lap p (X i) (X j) := fun i j => rfl
  simp only [g] at T
  have e : ∀ i j k, (lap p (X i) (X k) - lap p (X j) (X k)) ^ 2 - ∑ l, (bit p (X i l) - bit p (X j l)) ^ 2 * bit p (X k l) ^ 2 = tdiff p X i j k := by
    intro i j k
    unfold tdiff
    congr 1
    simp only [← eps_bit, eps_sq, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simp only [e] at T
  have r : ∀ k, ∑ i ∈ resid ρ, lap p (X i) (X k) = -∑ q, lap p (U q) (X k) := by
    intro k
    have := resid_split ρ fun i => lap p (X i) (X k)
    simp only [h2] at this
    have z : ∑ i, lap p (X i) (X k) = 0 := by
      unfold lap; rw [sum_comm]
      exact sum_eq_zero fun l _ => by rw [← sum_mul, col_zero hc h1, zero_mul]
    linarith
  simp only [r, neg_sq] at T
  rw [T]
  unfold YX fixedPart
  ring

lemma poly_bounds {M n s q : ℝ} (hM : 2 ≤ M) (Mn : M ≤ n) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 4) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    |2 * n ^ 2 * s ^ 2 + 2 * n * s ^ 2 * M - 2 * (1 - 2 * s) * s * n * M + 2 * M * (M - 1) * s ^ 2 * (q - 2)| ≤ 10 * n ^ 2 := by
  have M0 : 0 ≤ M := by linarith
  have n0 : 0 ≤ n := by linarith
  have s2 : s ^ 2 ≤ 1 := by nlinarith
  have c1 : 0 ≤ n ^ 2 * s ^ 2 ∧ n ^ 2 * s ^ 2 ≤ n ^ 2 * 1 := ⟨by positivity, by gcongr⟩
  have c2 : 0 ≤ n * s ^ 2 * M ∧ n * s ^ 2 * M ≤ n * 1 * n := ⟨by positivity, by gcongr⟩
  have t0 : 0 ≤ (1 - 2 * s) * s := mul_nonneg (by linarith) s0
  have t1 : (1 - 2 * s) * s ≤ 1 := by nlinarith
  have c3 : 0 ≤ (1 - 2 * s) * s * n * M ∧ (1 - 2 * s) * s * n * M ≤ 1 * n * n := ⟨by positivity, by gcongr⟩
  have t : 0 ≤ M * (M - 1) * s ^ 2 := mul_nonneg (mul_nonneg M0 (by linarith)) (sq_nonneg s)
  have t' : M * (M - 1) * s ^ 2 ≤ n * n * 1 :=
    mul_le_mul (mul_le_mul Mn (by linarith) (by linarith) n0) s2 (sq_nonneg _) (by positivity)
  have c4 : 0 ≤ M * (M - 1) * s ^ 2 * q := mul_nonneg t q0
  have c5 : M * (M - 1) * s ^ 2 * q ≤ M * (M - 1) * s ^ 2 * 1 := mul_le_mul_of_nonneg_left q1 t
  have e : 2 * M * (M - 1) * s ^ 2 * (q - 2) = 2 * (M * (M - 1) * s ^ 2 * q) - 4 * (M * (M - 1) * s ^ 2) := by ring
  rw [e, abs_le]
  constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4, c5, t, t']

set_option maxHeartbeats 1000000 in
/-- The last step: an estimate for real numbers. -/
lemma close_up {M n s h g ε₁ E T XR ρ2 err : ℝ} (hn : 2 ≤ n) (hM : 2 ≤ M) (Mn : M ≤ n) (g0 : 0 < g) (Mg : g * n ≤ M - 1) (h0 : 0 ≤ h)
    (s0 : 0 ≤ s) (s1 : s ≤ 1 / 4) (e1 : 0 ≤ ε₁)
    (id : 2 * (M - 1) * E = T + 2 * XR + (2 * M ^ 2 * (n * s) ^ 2 - 4 * (n * s) * ρ2 + (n * (2 * M ^ 2 * s * (M * s - (1 - 2 * s))) + err)))
    (hT : |T - M * (M - 1) * (M - 2) * (2 * n * s ^ 2 / (n - 1))| ≤ M * (M - 1) * (M - 2) * ε₁)
    (x0 : 0 ≤ XR) (x1 : XR ≤ h ^ 2 * M * n) (r0 : 0 ≤ ρ2) (r1 : ρ2 ≤ h ^ 2 * n) (he : |err| ≤ 8 * (h + 1) ^ 3 * M * n) :
    |E - Phi M n s| ≤ ε₁ / 2 * n ^ 2 + 15 * (h + 1) ^ 3 / g * n := by
  have M1 : 0 < M - 1 := by linarith
  have n1 : 0 < n - 1 := by linarith
  have n0 : 0 < n := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (M - 2) / (n - 1) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; apply div_nonneg <;> linarith
  have q1 : q ≤ 1 := by rw [hq, div_le_one n1]; linarith
  have res : 2 * (M - 1) * (E - Phi M n s) = (T - M * (M - 1) * (M - 2) * (2 * n * s ^ 2 / (n - 1))) + 2 * XR - 4 * (n * s) * ρ2 + err +
      (2 * n ^ 2 * s ^ 2 + 2 * n * s ^ 2 * M - 2 * (1 - 2 * s) * s * n * M + 2 * M * (M - 1) * s ^ 2 * (q - 2)) := by
    rw [mul_sub, id, hq]; unfold Phi; field_simp; ring
  have big : |2 * (M - 1) * (E - Phi M n s)| ≤ (M - 1) * n ^ 2 * ε₁ + 30 * (h + 1) ^ 3 * n ^ 2 := by
    have b1 : M * (M - 1) * (M - 2) * ε₁ ≤ (M - 1) * n ^ 2 * ε₁ := by
      have : M * (M - 2) ≤ n ^ 2 := by nlinarith
      calc _ = (M - 1) * (M * (M - 2)) * ε₁ := by ring
        _ ≤ _ := by gcongr
    have h2 : h ^ 2 ≤ (h + 1) ^ 3 := by nlinarith [pow_nonneg h0 3]
    have h1 : 1 ≤ (h + 1) ^ 3 := one_le_pow₀ (by linarith)
    have Mnn : M * n ≤ n ^ 2 := by nlinarith
    have b2 : XR ≤ (h + 1) ^ 3 * n ^ 2 := x1.trans (by calc h ^ 2 * M * n = h ^ 2 * (M * n) := by ring
                                                        _ ≤ _ := by gcongr)
    have b3 : 4 * (n * s) * ρ2 ≤ (h + 1) ^ 3 * n ^ 2 := by
      calc 4 * (n * s) * ρ2 ≤ 4 * (n * (1 / 4)) * (h ^ 2 * n) := by gcongr
        _ = h ^ 2 * n ^ 2 := by ring
        _ ≤ _ := by gcongr
    have b3' : 0 ≤ 4 * (n * s) * ρ2 := by positivity
    have b4 : 8 * (h + 1) ^ 3 * M * n ≤ 8 * ((h + 1) ^ 3 * n ^ 2) := by
      calc _ = 8 * ((h + 1) ^ 3 * (M * n)) := by ring
        _ ≤ _ := by gcongr
    have pb := poly_bounds hM Mn s0 s1 q0 q1
    have nn : n ^ 2 ≤ (h + 1) ^ 3 * n ^ 2 := le_mul_of_one_le_left (by positivity) h1
    rw [res]
    rw [abs_le] at hT he pb ⊢
    constructor <;> linarith [hT.1, hT.2, he.1, he.2, pb.1, pb.2]
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * (M - 1))] at big
  have fin : (M - 1) * n ^ 2 * ε₁ + 30 * (h + 1) ^ 3 * n ^ 2 ≤ 2 * (M - 1) * (ε₁ / 2 * n ^ 2 + 15 * (h + 1) ^ 3 / g * n) := by
    have : 30 * (h + 1) ^ 3 * n ^ 2 = 30 * (h + 1) ^ 3 / g * n * (g * n) := by field_simp
    have t := mul_le_mul_of_nonneg_left Mg (by positivity : 0 ≤ 30 * (h + 1) ^ 3 / g * n)
    rw [this]
    calc _ ≤ (M - 1) * n ^ 2 * ε₁ + 30 * (h + 1) ^ 3 / g * n * (M - 1) := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left (big.trans fin) (by linarith)

/-- Three places as an embedding. -/
def emb3 {i j k : Fin m} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Fin 3 ↪ Fin m :=
  ⟨![i, j, k], by intro x y; fin_cases x <;> fin_cases y <;> simp [ij, ik, jk, ij.symm, ik.symm, jk.symm]⟩

/-- Three residual rows, and one residual row against a prescribed row. -/
theorem tests (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool), (∀ i, U i ∈ words n a) →
        0 < #(comp a c ρ U) ∧
        (∀ i ∈ resid ρ, ∀ j ∈ resid ρ, ∀ k ∈ resid ρ, i ≠ j → k ≠ i → k ≠ j →
          |avU a c ρ U (fun X => tdiff p X i j k) - 2 * n * (p * (1 - p)) ^ 2 / (n - 1)| ≤ ε) ∧
        ∀ q, ∀ k ∈ resid ρ, |avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) - n * (p * (1 - p)) ^ 2| ≤ ε * n := by
  obtain ⟨n₁, h1⟩ := change cgm h 3 hl hη (K := 20000) hε
  obtain ⟨n₂, h2⟩ := change cgm h 1 hl hη (K := 2304) (half_pos hε)
  obtain ⟨n₃, h3⟩ := exists_nat_ge (2 / ε)
  refine ⟨max n₁ (max n₂ (max n₃ 2)), fun m n hn hm hmn p p1 p2 a c ha hc ρ U hU => ?_⟩
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have b := Nat.choose_pos an
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast b
  obtain ⟨P, Q3⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  obtain ⟨-, Q1⟩ := h2 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  refine ⟨P, ?_, ?_⟩
  · intro i hi j hj k hk ij ki kj
    have hi := (mem_filter.1 hi).2; have hj := (mem_filter.1 hj).2; have hk := (mem_filter.1 hk).2
    have T := Q3 (emb3 ij ki.symm kj.symm) (by intro q x; fin_cases x; exacts [hi q, hj q, hk q]) (fun z => core p (dif (z 0) (z 1)) (z 2)) (by
      unfold avP; rw [div_le_iff₀ (by positivity), mul_comm]
      exact three_second (by linarith) (by linarith) (by omega) an ha)
    rw [split_average ha ij ki kj ρ U hi hj]
    have e : avP 3 n a (fun z => core p (dif (z 0) (z 1)) (z 2)) = 2 * n * (p * (1 - p)) ^ 2 / (n - 1) := by
      unfold avP; rw [three_mean (by omega) b ha]; field_simp
    rw [e] at T
    exact T
  · intro q k hk
    have hk := (mem_filter.1 hk).2
    have T := Q1 ⟨fun _ => k, fun x y _ => Subsingleton.elim x y⟩ (fun q _ => hk q) (fun z => (∑ l, bit p (U q l) * bit p (z 0 l)) ^ 2 / n) (by
      unfold avP; rw [div_le_iff₀ (by positivity), mul_comm]
      exact one_second (by linarith) (by linarith) (by omega) an ha (U q))
    have e : avP 1 n a (fun z => (∑ l, bit p (U q l) * bit p (z 0 l)) ^ 2 / n) = (p * (1 - p)) ^ 2 * n / (n - 1) := by
      unfold avP; rw [one_mean (by omega) b ha (hU q)]; field_simp
    have e' : avU a c ρ U (fun X => (∑ l, bit p (U q l) * bit p (X k l)) ^ 2 / n) = avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) / n := by
      rw [div_eq_inv_mul, ← avU_mul]; congr 1; funext X; unfold lap; ring
    rw [e] at T
    have T : |avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) / n - (p * (1 - p)) ^ 2 * n / (n - 1)| ≤ ε / 2 := by rw [← e']; exact T
    have n0 : (0 : ℝ) < n := by linarith
    have s1 : (p * (1 - p)) ^ 2 ≤ 1 / 16 := by
      have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have : 0 ≤ p * (1 - p) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have small : (p * (1 - p)) ^ 2 * n / (n - 1) = (p * (1 - p)) ^ 2 + (p * (1 - p)) ^ 2 / (n - 1) := by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have t1 : (p * (1 - p)) ^ 2 / ((n : ℝ) - 1) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hε] at h3
      have : (n₃ : ℝ) ≤ n := by exact_mod_cast (by omega : n₃ ≤ n)
      nlinarith
    have t0 : 0 ≤ (p * (1 - p)) ^ 2 / ((n : ℝ) - 1) := by apply div_nonneg (sq_nonneg _); linarith
    rw [small] at T
    obtain ⟨T1, T2⟩ := abs_le.1 T
    have E : avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) - n * (p * (1 - p)) ^ 2 =
        (avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) / n - (p * (1 - p)) ^ 2) * n := by field_simp
    rw [E, abs_mul, abs_of_pos n0]
    gcongr
    rw [abs_le]; constructor <;> linarith

end DiagonalRows
