module

public import Review.ExpansionTermsProof.ReductionFrames
public import Review.ExpansionProof.Compress

@[expose] public section

/-! # Nets of sparse vectors, the operator norm and tests on many columns -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module FiniteMath.Boundary
open scoped Classical Matrix

variable {N M d m n : ℕ} {ρ δ r : ℝ}

theorem norm₂_eq {ι : Type} [Fintype ι] (x : ι → ℝ) : norm₂ x = Tikhomirov.l2norm x := rfl

theorem norm₂_triangle (x y z : Fin N → ℝ) : norm₂ (x - z) ≤ norm₂ (x - y) + norm₂ (y - z) :=
  Tikhomirov.Compressible.l2norm_triangle x y z

/-- A net for compressible vectors, made of sparse vectors, at any exponential cost. -/
theorem sparse_net {ν η κ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ κ ∧ ∀ N : ℕ, ∃ S : Finset (Fin N → ℝ),
      (S.card : ℝ) ≤ Real.exp (η * N) ∧
      (∀ y ∈ S, ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α₀ * N) ∧
      ∀ α ≤ α₀, ∀ x : Fin N → ℝ, norm₂ x = 1 → Compressible α ν x →
        ∃ y ∈ S, norm₂ (x - y) ≤ 2 * ν := by
  let q := 5 / (ν / 2) + 3
  have hq : 0 < q := by positivity
  let τ := min (min 1 (η / q)) (min 1 κ)
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ * q ≤ η := (le_div_iff₀ hq).mp ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3 : τ ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ ^ 2, by positivity, by nlinarith, fun N => ?_⟩
  let k := ⌊τ ^ 2 * (N : ℝ)⌋₊
  have hk : k ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N)
    (pow_le_one₀ hτ.le hτ1))
  obtain ⟨A, hA1, hA2⟩ := NearFair.Compressible.exists_sparse_ball_net hk (half_pos hν)
    (by linarith : ν / 2 ≤ 1)
  let g : (Fin N → ℝ) → Fin N → ℝ := fun y =>
    if h : ∃ x, Tikhomirov.suppCard x ≤ k ∧ Tikhomirov.l2norm (x - y) < ν / 2 then h.choose else 0
  have hg (y) : Tikhomirov.suppCard (g y) ≤ k := by
    by_cases h : ∃ x, Tikhomirov.suppCard x ≤ k ∧ Tikhomirov.l2norm (x - y) < ν / 2
    · simp only [g, dite_eq_left h]
      exact h.choose_spec.1
    · simp only [g, dite_eq_right h]
      simp [Tikhomirov.suppCard]
  refine ⟨A.image g, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (hA1.trans ?_)
    refine (NearFair.Compressible.sparse_net_cost_le (half_pos hν) hτ hτ1 N).trans ?_
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hτ2 (Nat.cast_nonneg N)
  · intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    have h1 : ((Tikhomirov.suppCard (g x) : ℕ) : ℝ) ≤ k := by exact_mod_cast hg x
    have h2 : ((univ.filter fun i => g x i ≠ 0).card : ℝ) = (Tikhomirov.suppCard (g x) : ℕ) := by
      unfold Tikhomirov.suppCard
      congr!
    rw [h2]
    exact h1.trans (Nat.floor_le (by positivity))
  · rintro α hα x hx ⟨z, hz, hxz⟩
    have h1 : Tikhomirov.suppCard z ≤ k := by
      refine Nat.le_floor ?_
      have h2 : ((Tikhomirov.suppCard z : ℕ) : ℝ) = ((univ.filter fun i => z i ≠ 0).card : ℝ) := by
        unfold Tikhomirov.suppCard
        congr!
      rw [h2]
      exact hz.trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg N))
    have h2 : Tikhomirov.l2norm z ≤ 2 := by
      have h3 := Tikhomirov.Compressible.abs_l2norm_sub_le x z
      have h4 := (abs_le.mp (h3.trans hxz)).1
      have h5 : Tikhomirov.l2norm x = 1 := hx
      linarith
    obtain ⟨y, hy, hzy⟩ := hA2 z h2 h1
    refine ⟨g y, mem_image_of_mem g hy, ?_⟩
    have h3 : ∃ x, Tikhomirov.suppCard x ≤ k ∧ Tikhomirov.l2norm (x - y) < ν / 2 := ⟨z, h1, hzy⟩
    have h4 : Tikhomirov.l2norm (g y - y) < ν / 2 := by
      simp only [g, dite_eq_left h3]
      exact h3.choose_spec.2
    have h5 : norm₂ (z - g y) ≤ ν := by
      refine (norm₂_triangle z y (g y)).trans ?_
      have h6 : norm₂ (y - g y) = Tikhomirov.l2norm (g y - y) := by
        rw [norm₂_eq]
        exact Tikhomirov.Compressible.l2norm_sub_comm _ _
      have h7 : norm₂ (z - y) < ν / 2 := hzy
      linarith
    linarith [norm₂_triangle x z (g y)]

/-! ## The operator norm -/

/-- The transposed matrix has operator norm at most `K √m`. -/
def Bounded (K : ℝ) (x : Draw m n) : Prop :=
  ∀ u : Fin m → ℝ, norm₂ ((real x)ᵀ *ᵥ u) ≤ K * √m * norm₂ u

theorem bounded_prob (T : ℝ) {z : ℝ} (hz : 0 < z) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ m n : ℕ, n ≤ 2 * m → ∀ ρ δ : ℝ, IsLaw ρ δ → (m : ℝ) * δ ^ 2 ≤ T →
      pr ρ δ {x : Draw m n | ¬ Bounded K x} ≤ z ^ m := by
  obtain ⟨K, hK, h⟩ := FiniteMath.Review.Compression.norm_choice (le_max_right T 0) hz
  refine ⟨K, hK, fun m n hn ρ δ hl hT => ?_⟩
  have h1 := h m n hn ρ δ hl.1 hl.2.1 (hT.trans (le_max_left _ _))
  rw [← prob_columnBlock] at h1
  refine le_of_eq_of_le (pr_eq ρ δ _ _ fun x => ?_) h1
  refine not_congr (forall_congr' fun u => ?_)
  have h2 : (_root_.RareZero.ternaryRealMat (columnBlock (flipEquiv m n x))).mulVec u =
      (real x)ᵀ *ᵥ u := by
    unfold columnBlock
    rw [ternaryRealMat_optBlock]
    funext j
    change ∑ i, ((vector (fun i => x i j) i : ℤ) : ℝ) * u i = ∑ i, real x i j * u i
    exact sum_congr rfl fun i _ => by
      rw [show ((vector (fun i => x i j) i : ℤ) : ℝ) = letter (x i j) from letter_cast _]
      rfl
  rw [h2]
  rfl

/-- The same bound for the matrix itself. -/
theorem Bounded.mulVec {K : ℝ} {x : Draw m n} (h : Bounded K x) (hK : 0 ≤ K) (v : Fin n → ℝ) :
    norm₂ (real x *ᵥ v) ≤ K * √m * norm₂ v := by
  by_cases h0 : norm₂ (real x *ᵥ v) = 0
  · rw [h0]
    exact mul_nonneg (by positivity) (norm₂_nonneg v)
  have hp : 0 < norm₂ (real x *ᵥ v) := lt_of_le_of_ne (norm₂_nonneg _) (Ne.symm h0)
  refine le_of_mul_le_mul_right ?_ hp
  have h1 : norm₂ (real x *ᵥ v) * norm₂ (real x *ᵥ v) = v ⬝ᵥ ((real x)ᵀ *ᵥ (real x *ᵥ v)) := by
    rw [← sq, norm₂_sq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact sum_congr rfl fun i _ => sq _
  rw [h1]
  refine (le_abs_self _).trans ((dot_le _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (h _) (norm₂_nonneg v)).trans_eq ?_
  ring

/-- Kernel vectors make the products with nearby vectors small. -/
theorem residual {K s : ℝ} (hK : 0 ≤ K) (A : Matrix (Fin M) (Fin N) ℝ)
    (hA : ∀ u, norm₂ (A *ᵥ u) ≤ K * norm₂ u) (Q c : Matrix (Fin N) (Fin d) ℝ)
    (hQ : A * Q = 0) (hc : ∀ k, norm₂ ((fun i => Q i k) - fun i => c i k) ≤ s) :
    ∑ j, norm₂ (cᵀ *ᵥ A j) ^ 2 ≤ d * (K * s) ^ 2 := by
  have h1 : ∑ j, norm₂ (cᵀ *ᵥ A j) ^ 2 = ∑ k, norm₂ (A *ᵥ fun i => c i k) ^ 2 := by
    simp only [norm₂_sq]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    congr 1
    exact dotProduct_comm _ _
  rw [h1]
  refine (sum_le_card_nsmul _ _ ((K * s) ^ 2) fun k _ => ?_).trans_eq (by simp)
  refine pow_le_pow_left₀ (norm₂_nonneg _) ?_ 2
  have h2 : A *ᵥ (fun i => c i k) = A *ᵥ ((fun i => c i k) - fun i => Q i k) := by
    rw [Matrix.mulVec_sub]
    have : A *ᵥ (fun i => Q i k) = 0 := funext fun j => congrFun (congrFun hQ j) k
    rw [this, sub_zero]
  rw [h2]
  refine (hA _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine le_of_eq_of_le ?_ (hc k)
  exact Tikhomirov.Compressible.l2norm_sub_comm _ _

/-! ## Many tests -/

/-- Few columns can fail a test of small probability. A small set `J` of columns is ignored. -/
theorem tube {p a r : ℝ} (hp : 0 < p) (hpa : p < a) (hr : 0 < r) :
    ∃ t κ : ℝ, 0 < t ∧ 0 < κ ∧ ∀ (N M : ℕ) (ρ δ : ℝ), IsLaw ρ δ →
      ∀ Q : Matrix (Fin N) (Fin d) ℝ, close ρ δ r Q 0 ≤ p → ∀ J : Finset (Fin M),
      (J.card : ℝ) ≤ κ * M →
      pr ρ δ {x : Draw N M | ∑ j ∈ Jᶜ, norm₂ (Qᵀ *ᵥ (real x)ᵀ j) ^ 2 ≤ t ^ 2 * M} ≤ a ^ M := by
  obtain ⟨θ, ε, hθ, hε, hbase⟩ := FiniteMath.Review.Compression.chernoff_parameters hp hpa
  have hθ0 : 0 < θ := by linarith
  refine ⟨r * √(ε / 2), ε / 8, by positivity, by positivity, fun N M ρ δ h Q hQ J hJ => ?_⟩
  let μ : Fin M → (Fin N → Fin 3) → ℝ := fun _ y => ∏ i, entry ρ δ (y i)
  have hμ (j : Fin M) : Tikhomirov.IsLaw (μ j) :=
    ⟨fun y => prod_entry_nonneg h y, words_sum ρ δ (Fin N)⟩
  let ξ : Fin M → (Fin N → Fin 3) → ℝ := fun j y =>
    if j ∈ J then 2 * r else norm₂ (Qᵀ *ᵥ fun i => letter (y i))
  have hξ (j : Fin M) : Tikhomirov.prob (μ j) (fun y => |ξ j y| ≤ r) ≤ p := by
    by_cases hj : j ∈ J
    · refine le_of_eq_of_le ?_ hp.le
      refine sum_eq_zero fun y _ => ?_
      have : ¬ |ξ j y| ≤ r := by
        simp only [ξ, ite_eq_left hj, abs_of_pos (by linarith : 0 < 2 * r)]
        linarith
      rw [Tikhomirov.ind, ite_eq_right this, mul_zero]
    · refine le_of_eq_of_le ?_ hQ
      refine sum_congr rfl fun y _ => ?_
      simp only [ξ, ite_eq_right hj, abs_of_nonneg (norm₂_nonneg _), sub_zero, Tikhomirov.ind, μ,
        mul_ite, mul_one, mul_zero]
  have key := Tikhomirov.tensorization_two_chernoff hμ ξ hr hθ hε.le hξ
  have hsub : pr ρ δ {x : Draw N M |
      ∑ j ∈ Jᶜ, norm₂ (Qᵀ *ᵥ (real x)ᵀ j) ^ 2 ≤ (r * √(ε / 2)) ^ 2 * M} ≤
      Tikhomirov.prob (Tikhomirov.piW μ)
        (fun ω => Tikhomirov.l2norm (fun k => ξ k (ω k)) ≤ r * √(ε * M)) := by
    unfold pr Tikhomirov.prob
    rw [← (flipEquiv N M).sum_comp]
    refine sum_le_sum fun x _ => ?_
    have hW : Tikhomirov.piW μ (flipEquiv N M x) = ∏ i, ∏ j, entry ρ δ (x i j) := prod_comm
    have h0 : 0 ≤ ∏ i, ∏ j, entry ρ δ (x i j) := prod_nonneg fun i _ => prod_entry_nonneg h _
    rw [hW]
    by_cases hx : x ∈ {x : Draw N M |
      ∑ j ∈ Jᶜ, norm₂ (Qᵀ *ᵥ (real x)ᵀ j) ^ 2 ≤ (r * √(ε / 2)) ^ 2 * M}
    · rw [ite_eq_left hx]
      have h1 : Tikhomirov.l2norm (fun k => ξ k (flipEquiv N M x k)) ≤ r * √(ε * M) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [← sum_compl_add_sum J, mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : ∑ j ∈ Jᶜ, ξ j (flipEquiv N M x j) ^ 2 ≤ (r * √(ε / 2)) ^ 2 * M := by
          refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_) hx
          simp only [ξ, ite_eq_right (mem_compl.mp hj)]
          rfl
        have h3 : ∑ j ∈ J, ξ j (flipEquiv N M x j) ^ 2 = J.card * (2 * r) ^ 2 := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun j hj => by simp only [ξ, ite_eq_left hj]
        rw [h3]
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        have h4 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (2 * r) ^ 2)
        nlinarith
      rw [Tikhomirov.ind, ite_eq_left h1, mul_one]
    · rw [ite_eq_right hx]
      refine mul_nonneg h0 ?_
      unfold Tikhomirov.ind
      split <;> norm_num
  refine hsub.trans ?_
  rw [show (M : ℝ) - ε * M = (1 - ε) * M by ring, Real.rpow_mul_natCast hθ0.le] at key
  have hpos : 0 < θ ^ (1 - ε) := Real.rpow_pos_of_pos hθ0 _
  apply le_of_mul_le_mul_right _ (pow_pos hpos M)
  refine key.trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (by linarith) hp.le)) hbase _

/-! ## Elementary rules for probabilities of events of matrices -/

theorem law_nonneg (h : IsLaw ρ δ) (x : Draw m n) : 0 ≤ ∏ i, ∏ j, entry ρ δ (x i j) :=
  prod_nonneg fun i _ => prod_entry_nonneg h (x i)

theorem pr_mono (h : IsLaw ρ δ) {E F : Set (Draw m n)} (hEF : E ⊆ F) : pr ρ δ E ≤ pr ρ δ F := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ E
  · rw [ite_eq_left hx, ite_eq_left (hEF hx)]
  · rw [ite_eq_right hx]
    split
    · exact law_nonneg h x
    · exact le_rfl

theorem pr_nonneg (h : IsLaw ρ δ) (E : Set (Draw m n)) : 0 ≤ pr ρ δ E := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact law_nonneg h x
  · exact le_rfl

theorem pr_union (h : IsLaw ρ δ) (E F : Set (Draw m n)) : pr ρ δ (E ∪ F) ≤ pr ρ δ E + pr ρ δ F := by
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := law_nonneg h x
  by_cases h1 : x ∈ E <;> by_cases h2 : x ∈ F <;> simp [h1, h2, this]

theorem pr_exists (h : IsLaw ρ δ) {ι : Type*} (S : Finset ι) (E : ι → Set (Draw m n)) {b : ℝ}
    (hb : ∀ i ∈ S, pr ρ δ (E i) ≤ b) : pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ≤ S.card * b := by
  induction S using Finset.induction_on with
  | empty => simp [pr]
  | insert a S ha ih =>
    have h1 : {x | ∃ i ∈ insert a S, x ∈ E i} ⊆ E a ∪ {x | ∃ i ∈ S, x ∈ E i} := by
      rintro x ⟨i, hi, hx⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx⟩
    refine (pr_mono h h1).trans ((pr_union h _ _).trans ?_)
    rw [card_insert_of_notMem ha]
    push_cast
    linarith [hb a (mem_insert_self _ _), ih fun i hi => hb i (mem_insert_of_mem hi)]

theorem pr_transpose (ρ δ : ℝ) (E : Set (Draw m n)) : pr ρ δ {x : Draw n m | xᵀ ∈ E} = pr ρ δ E := by
  unfold pr
  refine Fintype.sum_equiv ⟨Matrix.transpose, Matrix.transpose, fun _ => rfl, fun _ => rfl⟩ _ _
    fun x => ?_
  exact if_congr Iff.rfl prod_comm rfl

theorem draw_sum (ρ δ : ℝ) (m n : ℕ) : ∑ x : Draw m n, ∏ i, ∏ j, entry ρ δ (x i j) = 1 := by
  have h := words_sum ρ δ (Fin n)
  have h1 := Fintype.prod_sum fun (_ : Fin m) (y : Fin n → Fin 3) => ∏ j, entry ρ δ (y j)
  rw [h, prod_const_one] at h1
  exact h1.symm

/-- Events on disjoint sets of columns are independent. -/
theorem pr_inter (ρ δ : ℝ) (J : Finset (Fin n)) (E F : Set (Draw m n))
    (hE : ∀ x y : Draw m n, (∀ i, ∀ j ∉ J, x i j = y i j) → (x ∈ E ↔ y ∈ E))
    (hF : ∀ x y : Draw m n, (∀ i, ∀ j ∈ J, x i j = y i j) → (x ∈ F ↔ y ∈ F)) :
    pr ρ δ (E ∩ F) = pr ρ δ E * pr ρ δ F := by
  let L : Draw m n → ℝ := fun x => ∏ i, ∏ j, entry ρ δ (x i j)
  let c : Draw m n → Draw m n → Draw m n := fun x y i j => if j ∈ J then y i j else x i j
  have hcc (x y : Draw m n) : c (c x y) (c y x) = x := by
    funext i j
    by_cases hj : j ∈ J <;> simp [c, hj]
  have hL (x y : Draw m n) : L (c x y) * L (c y x) = L x * L y := by
    simp only [L, ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J <;> simp [c, hj, mul_comm]
  have hEc (x y : Draw m n) : c x y ∈ E ↔ x ∈ E := hE _ _ fun i j hj => by simp [c, hj]
  have hFc (x y : Draw m n) : c x y ∈ F ↔ y ∈ F := hF _ _ fun i j hj => by simp [c, hj]
  let e : Draw m n × Draw m n ≃ Draw m n × Draw m n :=
    ⟨fun q => (c q.1 q.2, c q.2 q.1), fun q => (c q.1 q.2, c q.2 q.1),
      fun q => by simp only [hcc], fun q => by simp only [hcc]⟩
  calc pr ρ δ (E ∩ F) = ∑ q : Draw m n × Draw m n, if q.1 ∈ E ∩ F then L q.1 * L q.2 else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ E ∩ F
        · simp only [ite_eq_left hx]
          rw [← mul_sum, draw_sum, mul_one]
        · simp only [ite_eq_right hx, sum_const_zero]
    _ = ∑ q : Draw m n × Draw m n, if (e q).1 ∈ E ∩ F then L (e q).1 * L (e q).2 else 0 :=
        (e.sum_comp fun q => if q.1 ∈ E ∩ F then L q.1 * L q.2 else 0).symm
    _ = ∑ q : Draw m n × Draw m n, (if q.1 ∈ E then L q.1 else 0) * (if q.2 ∈ F then L q.2 else 0) := by
        refine sum_congr rfl fun q _ => ?_
        have h1 : (e q).1 ∈ E ∩ F ↔ q.1 ∈ E ∧ q.2 ∈ F := and_congr (hEc _ _) (hFc _ _)
        have h2 : L (e q).1 * L (e q).2 = L q.1 * L q.2 := hL _ _
        rw [h2]
        by_cases h3 : q.1 ∈ E <;> by_cases h4 : q.2 ∈ F <;> simp [h1, h3, h4]
    _ = pr ρ δ E * pr ρ δ F := by
        rw [Fintype.sum_prod_type, pr, pr, sum_mul_sum]

end FiniteMath.Verification.ExpansionTermsReduction
end
