module

public import Review.MarginEntropyProof.Joint
public import FiniteMath.Corank.Corner

@[expose] public section

/-! # Blocks and lists of mutually compatible blocks

Paper 8, Lemmas 11.2 and 11.3 in the words of the paper. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped BigOperators Classical

def residues (ℓ : ℕ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) (ZMod ℓ) :=
  Matrix.of fun i j => if A i j then 1 else 0

def Balanced (p ζ : ℝ) (n : ℕ) {b R : ℕ} (A : Fin b → Fin R → Bool) : Prop :=
  ∑ j, |(#{i | A i j = true} : ℝ) / b - p| ≤ ζ * n

def Compatible {ℓ b R : ℕ} (V : Matrix (Fin R) (Fin R) (ZMod ℓ))
    (X : Fin R → Fin b → Bool) (Y : Fin b → Fin R → Bool) : Prop :=
  ∀ i k, (residues ℓ Y * V * residues ℓ X) i k = 0 ∨ (residues ℓ Y * V * residues ℓ X) i k = 1

/-- Exchange the two indices. -/
def flipE (b R : ℕ) : (Fin b → Fin R → Bool) ≃ (Fin R → Fin b → Bool) :=
  ⟨fun Y j i => Y i j, fun X i j => X j i, fun _ => rfl, fun _ => rfl⟩

lemma code_cast {b ℓ : ℕ} (a : Fin b → Bool) :
    code (ℓ := ℓ) a = ∑ i : Fin b, (2 : ZMod ℓ) ^ (i : ℕ) * (if a i then 1 else 0) := by
  unfold code natCode
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

/-- The encoded product of two compatible blocks is a small integer. -/
lemma compatible_mem {ℓ b R : ℕ} (V : Matrix (Fin R) (Fin R) (ZMod ℓ))
    (X : Fin R → Fin b → Bool) (Y : Fin b → Fin R → Bool) (h : Compatible V X Y) :
    (fun j => code (fun i => Y i j)) ᵥ* V ⬝ᵥ (fun j => code (X j)) ∈
      ((range (4 ^ b)).image fun k : ℕ => (k : ZMod ℓ)) := by
  set c : Fin b → ZMod ℓ := fun i => 2 ^ (i : ℕ) with hc
  have e1 : (fun j => code (ℓ := ℓ) (fun i => Y i j)) = c ᵥ* residues ℓ Y := by
    funext j; rw [code_cast]; rfl
  have e2 : (fun j => code (ℓ := ℓ) (X j)) = residues ℓ X *ᵥ c := by
    funext j; rw [code_cast]; simp only [mulVec, dotProduct, residues, of_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, e2, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc]
  have hh : ∀ i k, ∃ d : ℕ, d ≤ 1 ∧ (residues ℓ Y * V * residues ℓ X) i k = d := by
    intro i k
    rcases h i k with h | h
    · exact ⟨0, by omega, by rw [h]; simp⟩
    · exact ⟨1, by omega, by rw [h]; simp⟩
  choose d d1 hd using hh
  refine mem_image.2 ⟨∑ k : Fin b, (∑ i : Fin b, 2 ^ (i : ℕ) * d i k) * 2 ^ (k : ℕ), ?_, ?_⟩
  · rw [mem_range]
    have s1 : ∑ i : Fin b, 2 ^ (i : ℕ) < 2 ^ b := by
      have := natCode_lt (fun _ : Fin b => true)
      simpa [natCode] using this
    calc _ ≤ ∑ k : Fin b, (∑ i : Fin b, 2 ^ (i : ℕ)) * 2 ^ (k : ℕ) := by
          refine sum_le_sum fun k _ => Nat.mul_le_mul_right _ (sum_le_sum fun i _ => ?_)
          exact (Nat.mul_le_mul_left _ (d1 i k)).trans (by omega)
      _ = (∑ i : Fin b, 2 ^ (i : ℕ)) * ∑ k : Fin b, 2 ^ (k : ℕ) := (mul_sum _ _ _).symm
      _ < 2 ^ b * 2 ^ b := Nat.mul_lt_mul'' s1 s1
      _ = 4 ^ b := by rw [← mul_pow]; norm_num
  · simp only [dotProduct, vecMul, hd, hc]
    push_cast; rfl

lemma balanced_ones {p ζ : ℝ} {n b R : ℕ} (hb : 1 ≤ b) {A : Fin b → Fin R → Bool} (h : Balanced p ζ n A) :
    ∑ j, |(ones (fun i => A i j) : ℝ) - b * p| ≤ b * ζ * n := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : ∀ j, |(ones (fun i => A i j) : ℝ) - b * p| = b * |(#{i | A i j = true} : ℝ) / b - p| := by
    intro j
    rw [← abs_of_pos b0, ← abs_mul, abs_of_pos b0, mul_sub, mul_div_cancel₀ _ b0.ne']; rfl
  simp_rw [e]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h b0.le

section
variable {η ζ θ : ℝ} {b ℓ : ℕ} [Fact ℓ.Prime]

/-- Lemma 11.2, exponential form, with a nonnegative constant. -/
theorem joint_exp (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hb : 1 ≤ b) (hζ : 0 < ζ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hℓ : 2 * 4 ^ b / θ < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, η ≤ p → p ≤ 1 - η → ∀ n R : ℕ, R ≤ n →
      ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V →
        ∀ (𝒳 : Finset (Fin R → Fin b → Bool)) (𝒴 : Finset (Fin b → Fin R → Bool)),
          𝒳.Nonempty → 𝒴.Nonempty → (∀ X ∈ 𝒳, Balanced p ζ n fun i j => X j i) →
          (∀ Y ∈ 𝒴, Balanced p ζ n Y) →
          θ * (#𝒳 * #𝒴) < ∑ Y ∈ 𝒴, (#{X ∈ 𝒳 | Compatible V X Y} : ℝ) →
            (#𝒳 * #𝒴 : ℝ) ≤ Real.exp (
              b * R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * b * ζ * n + C) := by
  obtain ⟨C, C0, H⟩ := joint_words hη hη1 hb hζ hθ hθ1 hℓ
  refine ⟨C, C0, fun p p1 p2 n R hR V hV 𝒳 𝒴 hX hY bX bY many => ?_⟩
  have := H p p1 p2 n R hR V ((isUnit_iff_isUnit_det _).1 hV) 𝒳 (𝒴.map (flipE b R).toEmbedding) hX
    (by simpa using hY) (fun x hx => balanced_ones hb (bX x hx)) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact balanced_ones hb (bY y hy)) (by
      rw [card_map, sum_map, mul_assoc]
      refine many.trans_le (sum_le_sum fun Y _ => ?_)
      rw [card_filter, Nat.cast_sum]
      refine sum_le_sum fun X _ => ?_
      by_cases h : Compatible V X Y
      · have := compatible_mem V X Y h
        rw [ite_eq_left h, ite_eq_left]
        · simp
        · exact this
      · rw [ite_eq_right h]; split <;> simp)
  rwa [card_map] at this

theorem joint_blocks (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hb : 1 ≤ b) (hζ : 0 < ζ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hℓ : 2 * 4 ^ b / θ < ℓ) :
    ∃ C : ℝ, ∀ p, η ≤ p → p ≤ 1 - η → ∀ n R : ℕ, R ≤ n →
      ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V →
        ∀ (𝒳 : Finset (Fin R → Fin b → Bool)) (𝒴 : Finset (Fin b → Fin R → Bool)),
          𝒳.Nonempty → 𝒴.Nonempty → (∀ X ∈ 𝒳, Balanced p ζ n fun i j => X j i) →
          (∀ Y ∈ 𝒴, Balanced p ζ n Y) →
          θ * (#𝒳 * #𝒴) < #{z ∈ 𝒳 ×ˢ 𝒴 | Compatible V z.1 z.2} →
            Real.log (#𝒳 * #𝒴) ≤
              b * R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * b * ζ * n + C := by
  obtain ⟨C, -, H⟩ := joint_exp hη hη1 hb hζ hθ hθ1 hℓ
  refine ⟨C, fun p p1 p2 n R hR V hV 𝒳 𝒴 hX hY bX bY many => ?_⟩
  have x0 : (0 : ℝ) < #𝒳 := by exact_mod_cast hX.card_pos
  have y0 : (0 : ℝ) < #𝒴 := by exact_mod_cast hY.card_pos
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine H p p1 p2 n R hR V hV 𝒳 𝒴 hX hY bX bY (many.trans_eq ?_)
  rw [card_filter, sum_product_right]
  push_cast
  simp_rw [card_filter]
  push_cast; rfl

end

/-- The number of balanced blocks. -/
lemma balanced_count {η p ζ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η) {b : ℕ}
    (hb : 1 ≤ b) (n R : ℕ) :
    (#{A : Fin b → Fin R → Bool | Balanced p ζ n A} : ℝ) ≤
      Real.exp (b * R * Real.binEntropy p + Real.log (1 / η) * (b * ζ * n)) := by
  set c := Real.log (1 / η) with hc
  have c0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  set w := weight (b := b) η 0 p with hw
  have wt : ∑ a, w a ≤ Real.exp (b * Real.binEntropy p) := by
    simpa using weight_total hη h1 h2 b 0
  have tot : ∑ x : Fin R → Fin b → Bool, ∏ j, w (x j) ≤ Real.exp (b * R * Real.binEntropy p) := by
    have := prod_univ_sum (fun _ : Fin R => (univ : Finset (Fin b → Bool))) (fun _ x => w x)
    rw [Fintype.piFinset_univ] at this
    rw [← this, prod_const, card_univ, Fintype.card_fin]
    calc _ ≤ Real.exp (b * Real.binEntropy p) ^ R :=
          pow_le_pow_left₀ (sum_nonneg fun a _ => (Real.exp_pos _).le) wt _
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have low : ∀ A ∈ ({A | Balanced p ζ n A} : Finset (Fin b → Fin R → Bool)),
      Real.exp (-(c * (b * ζ * n))) ≤ ∏ j, w (flipE b R A j) := by
    intro A hA
    have := balanced_ones hb (mem_filter.1 hA).2
    rw [hw]; unfold weight
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    have e : ∑ j, (-((b : ℝ) * 0 / 2) - Real.log (1 / η) * |(ones (flipE b R A j) : ℝ) - b * p|) =
        -(c * ∑ j, |(ones (fun i => A i j) : ℝ) - b * p|) := by
      rw [mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_
      rw [mul_zero, zero_div, neg_zero, zero_sub]; rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left this c0
    linarith
  have s1 := card_nsmul_le_sum _ _ _ low
  have s2 : ∑ A ∈ ({A | Balanced p ζ n A} : Finset (Fin b → Fin R → Bool)), ∏ j, w (flipE b R A j) ≤
      ∑ x : Fin R → Fin b → Bool, ∏ j, w (x j) := by
    rw [← Equiv.sum_comp (flipE b R)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at s1
  rw [Real.exp_add]
  exact s1.trans (by gcongr; exact s2.trans tot)

section Relation
open Corner
variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
lemma incidence_flip {E : A → B → Prop} {θ K : ℝ} (h : Incidence E θ K) :
    Incidence (fun b a => E a b) θ K := by
  intro X Y hX hY hc
  rw [mul_comm]
  apply h Y X hY hX
  have : ∑ y ∈ Y, ((neighbors (fun b a => E a b) X y).card : ℝ) = ∑ x ∈ X, ((neighbors E Y x).card : ℝ) := by
    unfold neighbors
    simp_rw [card_filter]
    push_cast
    exact sum_comm
  rw [← this]; linarith

/-- The count of lists with the fixed threshold T. -/
lemma lists_le (E : A → B → Prop) {θ K N M : ℝ} (hθ : 0 < θ) (hK : 1 ≤ K) (h : Incidence E θ K)
    (hN : (Fintype.card B : ℝ) ≤ N) (hM : (Fintype.card A : ℝ) * Fintype.card B ≤ M) (M1 : 1 ≤ M) {T : ℝ} (T0 : 0 ≤ T)
    (θ1 : θ < 1) (hT : ∀ j : ℕ, T ≤ j → M * θ ^ j ≤ 1) {u v : ℕ} (huv : u ≤ v) :
    (Nat.card (Pairs E u v) : ℝ) ≤ N ^ (v - u) * ((2 * K) ^ u * M ^ T) := by
  rw [count_pairs]
  refine (mass_le hθ.le (by linarith) h huv univ).trans ?_
  have K2 : 0 ≤ 2 * K := by linarith
  have f : ∀ i ∈ range u, K + Fintype.card A * (Fintype.card B : ℝ) * θ ^ (v - i) ≤
      2 * K * (if ((v - i : ℕ) : ℝ) < T then M else 1) := by
    intro i _
    split_ifs with hi
    · have : θ ^ (v - i) ≤ 1 := pow_le_one₀ hθ.le θ1.le
      have : Fintype.card A * (Fintype.card B : ℝ) * θ ^ (v - i) ≤ M * 1 := by gcongr
      nlinarith
    · have := hT _ (not_lt.1 hi)
      have : Fintype.card A * (Fintype.card B : ℝ) * θ ^ (v - i) ≤ M * θ ^ (v - i) := by gcongr
      linarith
  have g : ∏ i ∈ range u, (K + Fintype.card A * (Fintype.card B : ℝ) * θ ^ (v - i)) ≤ (2 * K) ^ u * M ^ T := by
    refine (prod_le_prod₀ (fun i _ => by positivity) f).trans ?_
    rw [prod_mul_distrib, prod_const, card_range, prod_ite, prod_const, prod_const_one, mul_one,
      ← Real.rpow_natCast M]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le M1 ?_) (by positivity)
    have : #{i ∈ range u | ((v - i : ℕ) : ℝ) < T} ≤ #(Icc 1 ⌊T⌋₊) := by
      apply card_le_card_of_injOn (fun i => v - i)
      · intro i hi
        have := mem_filter.1 hi
        have h1 := mem_range.1 this.1
        exact mem_Icc.2 ⟨show 1 ≤ v - i by omega, Nat.le_floor (show ((v - i : ℕ) : ℝ) ≤ T from this.2.le)⟩
      · intro i hi j hj hij
        have h1 := mem_range.1 (mem_filter.1 hi).1
        have h2 := mem_range.1 (mem_filter.1 hj).1
        simp only at hij; omega
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc _ ≤ ((⌊T⌋₊ : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ T := Nat.floor_le T0
  rw [card_univ]
  have N0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) g
    (prod_nonneg fun i _ => by positivity) (by positivity)

end Relation

section
open Corner
variable {ℓ b R : ℕ}

/-- The balanced row blocks and column blocks. -/
abbrev RowSet (p ζ : ℝ) (n b R : ℕ) := {A : Fin b → Fin R → Bool // Balanced p ζ n A}
abbrev ColSet (p ζ : ℝ) (n b R : ℕ) := {A : Fin R → Fin b → Bool // Balanced p ζ n fun i j => A j i}

def Rel (p ζ : ℝ) (n : ℕ) (V : Matrix (Fin R) (Fin R) (ZMod ℓ)) (Y : RowSet p ζ n b R) (X : ColSet p ζ n b R) :
    Prop := Compatible V X.1 Y.1

lemma lists_card (p ζ : ℝ) (n : ℕ) (V : Matrix (Fin R) (Fin R) (ZMod ℓ)) (u v : ℕ) :
    #{L : (Fin u → Fin b → Fin R → Bool) × (Fin v → Fin R → Fin b → Bool) |
      (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
        ∀ i j, Compatible V (L.2 j) (L.1 i)} = Nat.card (Pairs (Rel (b := b) p ζ n V) u v) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun L => ⟨(fun i => ⟨L.1.1 i, L.2.1 i⟩, fun j => ⟨L.1.2 j, L.2.2.1 j⟩), L.2.2.2⟩,
    fun z => ⟨(fun i => (z.1.1 i).1, fun j => (z.1.2 j).1), fun i => (z.1.1 i).2, fun j => (z.1.2 j).2, z.2⟩,
    fun _ => rfl, fun _ => rfl⟩

lemma pairs_flip {A B : Type*} (E : A → B → Prop) (u v : ℕ) :
    Nat.card (Pairs E u v) = Nat.card (Pairs (fun b a => E a b) v u) :=
  Nat.card_congr ⟨fun z => ⟨(z.1.2, z.1.1), fun i j => z.2 j i⟩, fun z => ⟨(z.1.2, z.1.1), fun i j => z.2 j i⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Lemma 11.3. -/
theorem list_blocks {η ζ τ θ ε : ℝ} [Fact ℓ.Prime] (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hb : 1 ≤ b) (hζ : 0 < ζ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hθ1 : θ < 1) (small : 3 * b ^ 2 / τ < Real.log (1 / θ))
    (hℓ : 2 * 4 ^ b / θ < ℓ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ R : ℕ, R ≤ n →
      ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V → ∀ u v : ℕ, u * b ≤ n → v * b ≤ n →
        (#{L : (Fin u → Fin b → Fin R → Bool) × (Fin v → Fin R → Fin b → Bool) |
            (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
              ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤
          Real.exp (b * max u v * (R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * ζ * n) +
            3 * τ * n ^ 2 + ε * n ^ 2) := by
  obtain ⟨C, C0, H⟩ := joint_exp hη hη1 hb hζ hθ hθ1 hℓ
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((1 + C) / ε)
  refine ⟨n₀, fun n hn p p1 p2 R hR V hV u v hu hv => ?_⟩
  have br : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have b0 : (0 : ℝ) < b := by linarith
  have nr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have Rr : (R : ℝ) ≤ n := by exact_mod_cast hR
  set c := Real.log (1 / η) with hc
  have c0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  set h := Real.binEntropy p with hh
  have h0 : 0 ≤ h := le_trans (by positivity) (entropy_lower hη p1 p2)
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  set k₀ : ℝ := b * R * h + (2 * c + 1) * b * ζ * n + C with hk₀
  have k0 : 0 ≤ k₀ := by positivity
  have K1 : 1 ≤ Real.exp k₀ := Real.one_le_exp k0
  have inc : Incidence (Rel (b := b) p ζ n V) θ (Real.exp k₀) := by
    intro X Y hX hY many
    have := H p p1 p2 n R hR V hV (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))
      (by simpa using hX) (by simpa using hY)
      (fun x hx => by obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2)
      (fun x hx => by obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2) (by
        rw [card_map, card_map, sum_map, ← mul_assoc]
        refine many.trans_le (sum_le_sum fun y _ => ?_)
        rw [filter_map, card_map]
        exact le_rfl)
    rwa [card_map, card_map] at this
  have cA : (Fintype.card (RowSet p ζ n b R) : ℝ) ≤ Real.exp (b * R * h + c * (b * ζ * n)) := by
    rw [Fintype.card_subtype]; exact balanced_count hη hη1 p1 p2 hb n R
  have eAB : Fintype.card (ColSet p ζ n b R) = Fintype.card (RowSet p ζ n b R) :=
    Fintype.card_congr ⟨fun X => ⟨fun i j => X.1 j i, X.2⟩, fun Y => ⟨fun j i => Y.1 i j, Y.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have cB : (Fintype.card (ColSet p ζ n b R) : ℝ) ≤ Real.exp (b * R * h + c * (b * ζ * n)) := by
    rw [eAB]; exact cA
  set M : ℝ := Real.exp (2 * (b * n)) with hM
  have cM : (Fintype.card (RowSet p ζ n b R) : ℝ) * Fintype.card (RowSet p ζ n b R) ≤ M := by
    have h1 : (Fintype.card (RowSet p ζ n b R) : ℝ) ≤ Real.exp (b * n) := by
      have : Fintype.card (RowSet p ζ n b R) ≤ 2 ^ (R * b) := by
        refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
        simp [pow_mul]
      calc (Fintype.card (RowSet p ζ n b R) : ℝ) ≤ 2 ^ (R * b) := by exact_mod_cast this
        _ ≤ (Real.exp 1) ^ (R * b) := by
          gcongr; linarith [Real.add_one_le_exp 1]
        _ = Real.exp (R * b) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ Real.exp (b * n) * Real.exp (b * n) := by gcongr
      _ = M := by rw [← Real.exp_add, hM]; ring_nf
  have M1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set T : ℝ := τ * n / b with hT
  have T0 : 0 ≤ T := by positivity
  have hTj : ∀ j : ℕ, T ≤ j → M * θ ^ j ≤ 1 := by
    intro j hj
    rw [← Real.exp_log (pow_pos hθ j), Real.log_pow, hM, ← Real.exp_add]
    apply Real.exp_le_one_iff.2
    rw [one_div, Real.log_inv] at small
    have h1 : T * (3 * b ^ 2 / τ) ≤ j * (-Real.log θ) := mul_le_mul hj small.le (by positivity) (by positivity)
    have h2 : T * (3 * b ^ 2 / τ) = 3 * (b * n) := by rw [hT]; field_simp
    have : 0 ≤ (b : ℝ) * n := by positivity
    linarith
  -- the final arithmetic, for r ≤ s
  have fin : ∀ r s : ℕ, r ≤ s → s * b ≤ n →
      Real.exp (b * R * h + c * (b * ζ * n)) ^ (s - r) * ((2 * Real.exp k₀) ^ r * M ^ T) ≤
        Real.exp (b * s * (R * h + (2 * c + 1) * ζ * n) + 3 * τ * n ^ 2 + ε * n ^ 2) := by
    intro r s hrs hs
    have e2 : 2 * Real.exp k₀ = Real.exp (Real.log 2 + k₀) := by
      rw [Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    rw [e2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hM, ← Real.exp_mul, ← Real.exp_add,
      ← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [Nat.cast_sub hrs]
    have sr : (r : ℝ) ≤ s := by exact_mod_cast hrs
    have sn : (s : ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_right s (by omega : 0 < b)).trans hs
    have t1 : 2 * ((b : ℝ) * n) * T = 2 * τ * n ^ 2 := by rw [hT]; field_simp
    have t2 : (r : ℝ) * (Real.log 2 + C) ≤ ε * n ^ 2 := by
      have g1 : (1 + C) ≤ ε * n := by
        have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
        have := hn₀.trans this
        rw [div_le_iff₀ hε] at this; linarith
      calc (r : ℝ) * (Real.log 2 + C) ≤ n * (1 + C) := mul_le_mul (sr.trans sn) (by linarith) (by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith) nr
        _ ≤ n * (ε * n) := by gcongr
        _ = _ := by ring
    have t3 : 0 ≤ ((s : ℝ) - r) * ((c + 1) * (b * ζ * n)) :=
      mul_nonneg (by linarith) (by positivity)
    have t4 : 0 ≤ τ * (n : ℝ) ^ 2 := by positivity
    rw [t1, hk₀]
    have key : (b * s * (R * h + (2 * c + 1) * ζ * n) + 3 * τ * n ^ 2 + ε * n ^ 2) -
        (((s : ℝ) - r) * (b * R * h + c * (b * ζ * n)) +
          (r * (Real.log 2 + (b * R * h + (2 * c + 1) * b * ζ * n + C)) + 2 * τ * n ^ 2)) =
        ((s : ℝ) - r) * ((c + 1) * (b * ζ * n)) + (ε * n ^ 2 - r * (Real.log 2 + C)) + τ * n ^ 2 := by ring
    linarith
  rw [lists_card]
  rcases le_total u v with huv | huv
  · rw [max_eq_right huv]
    exact (lists_le _ hθ K1 inc cB (by rw [eAB]; exact cM) M1 T0 hθ1 hTj huv).trans (fin u v huv hv)
  · rw [max_eq_left huv, pairs_flip]
    exact (lists_le _ hθ K1 (incidence_flip inc) cA (by rw [eAB]; exact cM) M1 T0 hθ1 hTj huv).trans (fin v u huv hu)

end

end MarginEntropy
