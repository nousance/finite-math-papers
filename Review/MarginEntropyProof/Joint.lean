module

public import Review.MarginEntropyProof.Tensor
public import Review.MarginEntropyProof.Pairing
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Combinatorics.Colex

@[expose] public section

/-! # The joint bound for compatible sets of balanced words

Paper 8, Lemma 11.2, with columns of a block encoded as letters. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped BigOperators

/-- Number of ones of a letter. -/
def ones {b : ℕ} (a : Fin b → Bool) : ℕ := #{i | a i = true}

/-- Binary code of a letter as a natural number. -/
def natCode {b : ℕ} (a : Fin b → Bool) : ℕ := ∑ i, if a i then 2 ^ (i : ℕ) else 0

lemma natCode_eq {b : ℕ} (a : Fin b → Bool) :
    natCode a = ∑ k ∈ ({i | a i = true} : Finset (Fin b)).map Fin.valEmbedding, 2 ^ k := by
  rw [natCode, sum_map, sum_filter]; rfl

lemma natCode_lt {b : ℕ} (a : Fin b → Bool) : natCode a < 2 ^ b := by
  rw [natCode_eq]
  refine Nat.geomSum_lt le_rfl fun k hk => ?_
  obtain ⟨i, -, rfl⟩ := mem_map.1 hk
  exact i.2

lemma natCode_injective {b : ℕ} : Function.Injective (natCode (b := b)) := by
  intro a c h
  rw [natCode_eq, natCode_eq] at h
  have h1 := map_injective _ (geomSum_injective le_rfl h)
  funext i
  have := congrArg (i ∈ ·) h1
  simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
  exact Bool.eq_iff_iff.2 this

/-- The code in the prime field. -/
def code {b ℓ : ℕ} (a : Fin b → Bool) : ZMod ℓ := (natCode a : ZMod ℓ)

lemma code_injective {b ℓ : ℕ} (h : 2 ^ b ≤ ℓ) : Function.Injective (code (b := b) (ℓ := ℓ)) := by
  intro a c hac
  apply natCode_injective
  have h1 := natCode_lt a
  have h2 := natCode_lt c
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hac
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

section Weights
variable {η p : ℝ}

lemma entropy_eq (p : ℝ) :
    Real.binEntropy p = p * -Real.log p + (1 - p) * -Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

lemma entropy_lower (hη : 0 < η) (h1 : η ≤ p) (h2 : p ≤ 1 - η) : 2 * η ^ 2 ≤ Real.binEntropy p := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  rw [entropy_eq]
  have a := Real.log_le_sub_one_of_pos p0
  have b := Real.log_le_sub_one_of_pos q0
  have a' : p * (1 - p) ≤ p * -Real.log p := by gcongr; linarith
  have b' : (1 - p) * p ≤ (1 - p) * -Real.log (1 - p) := by gcongr; linarith
  have c : η * η ≤ p * (1 - p) := by gcongr; linarith
  nlinarith

lemma entropy_le_one : Real.binEntropy p ≤ 1 :=
  Real.binEntropy_le_log_two.trans (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])

/-- The weight of a letter. -/
def weight (η ζ p : ℝ) {b : ℕ} (a : Fin b → Bool) : ℝ :=
  Real.exp (-(b * ζ / 2) - Real.log (1 / η) * |(ones a : ℝ) - b * p|)

lemma bits_total (b : ℕ) (p : ℝ) :
    ∑ a : Fin b → Bool, p ^ ones a * (1 - p) ^ (b - ones a) = 1 := by
  have h1 : ∀ a : Fin b → Bool, p ^ ones a * (1 - p) ^ (b - ones a) = ∏ i, if a i then p else 1 - p := by
    intro a
    rw [prod_ite, prod_const, prod_const]
    congr 2
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin b))) (fun i => a i = true)
    rw [card_univ, Fintype.card_fin] at this
    unfold ones; omega
  simp_rw [h1]
  have := prod_univ_sum (fun _ : Fin b => (univ : Finset Bool)) (fun _ x => if x then p else 1 - p)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp

lemma ones_le {b : ℕ} (a : Fin b → Bool) : ones a ≤ b := by
  unfold ones; simpa using card_le_univ ({i | a i = true} : Finset (Fin b))

/-- A deviating letter is not charged more than its probability allows. -/
lemma tilt (hη : 0 < η) (h1 : η ≤ p) (h2 : p ≤ 1 - η) {b d : ℕ} (hd : d ≤ b) :
    Real.exp (-(Real.log (1 / η) * |(d : ℝ) - b * p|)) ≤
      Real.exp (b * Real.binEntropy p) * (p ^ d * (1 - p) ^ (b - d)) := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have e : p ^ d * (1 - p) ^ (b - d) = Real.exp (d * Real.log p + (b - d) * Real.log (1 - p)) := by
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log p0, ← Nat.cast_sub hd, Real.exp_natCast_mul, Real.exp_log q0]
  rw [e, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [entropy_eq, one_div, Real.log_inv]
  have l1 : Real.log η ≤ Real.log p := Real.log_le_log hη h1
  have l2 : Real.log η ≤ Real.log (1 - p) := Real.log_le_log hη (by linarith)
  have l3 := Real.log_nonpos p0.le (by linarith)
  have l4 := Real.log_nonpos q0.le (by linarith)
  have key : b * (p * -Real.log p + (1 - p) * -Real.log (1 - p)) + (d * Real.log p + (b - d) * Real.log (1 - p))
      = ((d : ℝ) - b * p) * (Real.log p - Real.log (1 - p)) := by ring
  rw [key]
  have : |Real.log p - Real.log (1 - p)| ≤ -Real.log η := abs_le.2 ⟨by linarith, by linarith⟩
  have := neg_abs_le (((d : ℝ) - b * p) * (Real.log p - Real.log (1 - p)))
  rw [abs_mul] at this
  nlinarith [abs_nonneg ((d : ℝ) - b * p)]

lemma weight_total (hη : 0 < η) (h1 : η ≤ p) (h2 : p ≤ 1 - η) (b : ℕ) (ζ : ℝ) :
    ∑ a : Fin b → Bool, weight η ζ p a ≤ Real.exp (b * Real.binEntropy p - b * ζ / 2) := by
  calc _ ≤ ∑ a : Fin b → Bool, Real.exp (b * Real.binEntropy p - b * ζ / 2) * (p ^ ones a * (1 - p) ^ (b - ones a)) := by
        refine sum_le_sum fun a _ => ?_
        have := tilt hη h1 h2 (ones_le a)
        have h3 : weight η ζ p a = Real.exp (-(b * ζ / 2)) *
            Real.exp (-(Real.log (1 / η) * |(ones a : ℝ) - b * p|)) := by
          unfold weight; rw [← Real.exp_add]; congr 1
        have h4 : Real.exp (b * Real.binEntropy p - b * ζ / 2) =
            Real.exp (-(b * ζ / 2)) * Real.exp (b * Real.binEntropy p) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h3, h4, mul_assoc]
        gcongr
    _ = _ := by rw [← mul_sum, bits_total, mul_one]

end Weights

/-- Solving the two-sided bound for the joint logarithm. -/
lemma solve {x y ℓ lam a B r : ℝ} {t L : ℕ} (x0 : 0 < x) (y0 : 0 < y) (ℓ0 : 0 < ℓ) (lam0 : 0 < lam)
    (lam1 : lam ≤ 1) (a0 : 0 < a) (ia : a⁻¹ ≤ r)
    (h : lam ^ (4 * L ^ 2) ≤ ℓ ^ t * (y ^ (-a) * Real.exp (a * B) * (x ^ (-a) * Real.exp (a * B)))) :
    x * y ≤ Real.exp (a⁻¹ * (t * Real.log ℓ) + 2 * B + 4 * L ^ 2 * -Real.log lam * r) := by
  have ll : 0 ≤ -Real.log lam := by linarith [Real.log_nonpos lam0.le lam1]
  have lf := Real.log_le_log (by positivity) h
  have yy := Real.rpow_pos_of_pos y0 (-a)
  have xx := Real.rpow_pos_of_pos x0 (-a)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul yy.ne' (Real.exp_pos _).ne', Real.log_mul xx.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_rpow y0, Real.log_rpow x0] at lf
  push_cast at lf
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul x0.ne' y0.ne']
  have : a * (Real.log x + Real.log y) ≤ t * Real.log ℓ + a * (2 * B) + 4 * L ^ 2 * -Real.log lam := by linarith
  have e2 : a⁻¹ * (4 * L ^ 2 * -Real.log lam) ≤ 4 * L ^ 2 * -Real.log lam * r := by
    rw [mul_comm]; gcongr
  calc _ = a⁻¹ * (a * (Real.log x + Real.log y)) := by rw [inv_mul_cancel_left₀ a0.ne']
    _ ≤ a⁻¹ * (t * Real.log ℓ + a * (2 * B) + 4 * L ^ 2 * -Real.log lam) := by gcongr
    _ = a⁻¹ * (t * Real.log ℓ) + 2 * B + a⁻¹ * (4 * L ^ 2 * -Real.log lam) := by
      rw [mul_add, mul_add, inv_mul_cancel_left₀ a0.ne']
    _ ≤ _ := by linarith

/-- Lemma 11.2 for sets of words. -/
theorem joint_words {η ζ θ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {b : ℕ} (hb : 1 ≤ b) (hζ : 0 < ζ)
    (hθ : 0 < θ) (hθ1 : θ < 1) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 * 4 ^ b / θ < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, η ≤ p → p ≤ 1 - η → ∀ n t : ℕ, t ≤ n → ∀ V : Matrix (Fin t) (Fin t) (ZMod ℓ),
      IsUnit V.det → ∀ X Y : Finset (Fin t → Fin b → Bool), X.Nonempty → Y.Nonempty →
      (∀ x ∈ X, ∑ j, |(ones (x j) : ℝ) - b * p| ≤ b * ζ * n) →
      (∀ x ∈ Y, ∑ j, |(ones (x j) : ℝ) - b * p| ≤ b * ζ * n) →
      θ * X.card * Y.card < ∑ y ∈ Y, ∑ x ∈ X, (if (fun j => code (y j)) ᵥ* V ⬝ᵥ (fun j => code (x j)) ∈
        ((range (4 ^ b)).image fun k : ℕ => (k : ZMod ℓ)) then (1 : ℝ) else 0) →
      (X.card : ℝ) * Y.card ≤
        Real.exp (b * t * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * b * ζ * n + C) := by
  have br : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ℓ1 : 1 < ℓ := (Fact.out : Nat.Prime ℓ).one_lt
  have ℓr : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have fb : (4 : ℝ) ^ b ≤ ℓ / 2 * θ := by rw [div_lt_iff₀ hθ] at hℓ; linarith
  have inj : Function.Injective (code (b := b) (ℓ := ℓ)) := by
    apply code_injective
    have h1 : (2 : ℝ) ^ b ≤ 4 ^ b := by gcongr; norm_num
    have h2 : (2 : ℝ) ^ b ≤ ℓ := by nlinarith
    exact_mod_cast h2
  set S : Finset (ZMod ℓ) := (range (4 ^ b)).image fun k : ℕ => (k : ZMod ℓ) with hS
  have Sne : S.Nonempty := ⟨((0 : ℕ) : ZMod ℓ), mem_image.2 ⟨0, by simp, rfl⟩⟩
  have Sc : (S.card : ℝ) ≤ 4 ^ b := by
    have : S.card ≤ 4 ^ b := card_image_le.trans (by simp)
    exact_mod_cast this
  have S1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Sne.card_pos
  have Sq : (S.card : ℝ) / Fintype.card (ZMod ℓ) ≤ θ / 2 := by
    rw [ZMod.card, div_le_iff₀ ℓr]; linarith
  set c : ℝ := Real.log (1 / η) with hc
  have c0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  set lg : ℝ := Real.log ℓ with hlg
  have lg2 : 1 / 2 ≤ lg := by
    have : Real.log 2 ≤ lg := Real.log_le_log (by norm_num) (by exact_mod_cast ℓ1)
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have w₀pos : 0 < Real.exp (-(b * ζ / 2) - c * b) := Real.exp_pos _
  have κpos : 0 < 1 - Real.exp (-(b * ζ / 4)) := by
    have : Real.exp (-(b * ζ / 4)) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < b * ζ := by positivity
      linarith)
    linarith
  have ρ1 : Real.exp (-(ζ * lg / 2)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < ζ * lg := by positivity
    linarith)
  obtain ⟨L, L0, La, H⟩ := letter (a₁ := lg / (b * (2 * η ^ 2))) (ZMod.injective_stdAddChar (N := ℓ))
    inj w₀pos κpos ρ1
  set lam : ℝ := θ / (2 * S.card) with hlam
  have lam0 : 0 < lam := by positivity
  have lam1 : lam ≤ 1 := by rw [hlam, div_le_one (by positivity)]; linarith
  have ll : 0 ≤ -Real.log lam := by linarith [Real.log_nonpos lam0.le lam1]
  refine ⟨4 * L ^ 2 * -Real.log lam * (2 * b), by positivity, fun p p1 p2 n t ht V hV X Y hX hY bX bY many => ?_⟩
  have Hl := entropy_lower hη p1 p2
  have Hp : 0 < Real.binEntropy p := lt_of_lt_of_le (by positivity) Hl
  set E := Real.binEntropy p with hE
  set a : ℝ := lg / (b * E) with ha
  have lg0 : 0 < lg := by linarith
  have a0 : 0 < a := by positivity
  have a1 : a ≤ lg / (b * (2 * η ^ 2)) := by rw [ha]; gcongr
  have aL : a < L := a1.trans_lt La
  set w := weight (b := b) η ζ p with hw
  have dev : ∀ x : Fin b → Bool, |(ones x : ℝ) - b * p| ≤ b := by
    intro x
    have h1 : (ones x : ℝ) ≤ b := by exact_mod_cast ones_le x
    have h2 : (0 : ℝ) ≤ ones x := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ b * p := by have : 0 < p := by linarith
                                    positivity
    have h4 : (b : ℝ) * p ≤ b := by nlinarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ww : ∀ x, Real.exp (-(b * ζ / 2) - c * b) ≤ w x := by
    intro x
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (dev x) c0
    linarith
  have wk : ∀ x, √(w x) ≤ 1 - (1 - Real.exp (-(b * ζ / 4))) := by
    intro x
    rw [sub_sub_cancel, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have : 0 ≤ c * |(ones x : ℝ) - b * p| := by positivity
    push_cast; linarith
  have ws : (∑ x, w x) ^ a ≤ ℓ * Real.exp (-(ζ * lg / 2)) := by
    have h1 : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => (Real.exp_pos _).le
    refine (Real.rpow_le_rpow h1 (weight_total hη p1 p2 b ζ) a0.le).trans ?_
    rw [← Real.exp_mul]
    nth_rw 1 [← Real.exp_log ℓr]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have e1 : (b * E - b * ζ / 2) * a = lg - ζ * lg / 2 / E := by rw [ha]; field_simp
    rw [e1]
    have : ζ * lg / 2 ≤ ζ * lg / 2 / E := by
      rw [le_div_iff₀ Hp]
      have : E ≤ 1 := entropy_le_one
      have : 0 ≤ ζ * lg / 2 := by positivity
      nlinarith
    linarith
  have HL := H L le_rfl w a ww wk a0 a1 ws
  set B : ℝ := (c + 1 / 2) * b * ζ * n with hB
  have low : ∀ x : Fin t → Fin b → Bool, ∑ j, |(ones (x j) : ℝ) - b * p| ≤ b * ζ * n →
      Real.exp (-B) ≤ ∏ i, w (x i) := by
    intro x hx
    rw [hw]; unfold weight
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hx c0
    have h2 : (t : ℝ) * (b * ζ / 2) ≤ n * (b * ζ / 2) := by gcongr
    rw [hB, ← hc]; nlinarith
  have wpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have mX := word_moment (ψ := ZMod.stdAddChar (N := ℓ)) wpos a0 aL L0 HL X hX (fun x hx => low x (bX x hx))
  have mY := word_moment (ψ := ZMod.stdAddChar (N := ℓ)) wpos a0 aL L0 HL Y hY (fun x hx => low x (bY x hx))
  have fin := combine (ψ := ZMod.stdAddChar (N := ℓ)) (k := L) BinaryBilinear.standard_nontrivial V hV X Y hX hY
    (fun x j => code (x j)) S Sne hθ Sq many
    (by rw [ZMod.card]; exact mX) (by rw [ZMod.card]; exact mY)
  rw [ZMod.card] at fin
  have x0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have y0 : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have ia : a⁻¹ ≤ 2 * b := by
    rw [ha, inv_div, div_le_iff₀ lg0]
    have : E ≤ 1 := entropy_le_one
    nlinarith
  have e1 : a⁻¹ * (t * lg) = b * t * E := by rw [ha]; field_simp
  have := solve x0 y0 ℓr lam0 lam1 a0 ia fin
  rw [← hlg, e1] at this
  have e2 : 2 * B = (2 * c + 1) * b * ζ * n := by rw [hB]; ring
  rwa [e2] at this

end MarginEntropy
