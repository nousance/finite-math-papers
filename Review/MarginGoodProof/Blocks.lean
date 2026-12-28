module

public import Review.MarginGoodProof.Parity
public import Review.MarginGoodProof.MasksAnswer

@[expose] public section

/-! # Blocks of rows and Fourier analysis on the group

The transform of the restricted law of one column, multiplied by the size of the
group, is a function on the group. A block of independent rows acts on such
functions by averaging, and multiplies each Fourier coefficient by a product. -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Real Classical ComplexConjugate

variable {r : ℕ} {t : Fin r → ℕ} {J J' : Type} [Fintype J] [Fintype J']

/-- The sum of the entries selected by a binary column. -/
def pk (v : J → Grp t) (c : J → Bool) : Grp t := ∑ i, if c i then v i else 0

/-- The probability of a column of independent bits. -/
def bt (p : ℝ) (c : J → Bool) : ℝ := ∏ i, if c i then p else 1 - p

/-- The phase of a column. -/
def ph (y : J → T) (c : J → Bool) : ℂ := ∏ i, if c i then e (y i) else 1

/-- The size of the group. -/
def gr (t : Fin r → ℕ) : ℝ := Fintype.card (Grp t)

lemma gr_pos : 0 < gr t := by
  unfold gr; exact_mod_cast Fintype.card_pos

/-- The function on the group attached to a block and an event. -/
def fn (p : ℝ) (E : (J → Bool) → Prop) (v : J → Grp t) (y : J → T) (ω : Grp t) : ℂ :=
  gr t * ∑ c, if E c ∧ pk v c = ω then (bt p c : ℂ) * ph y c else 0

/-- The mass function of a block and an event, relative to the uniform one. -/
def ma (p : ℝ) (E : (J → Bool) → Prop) (v : J → Grp t) (ω : Grp t) : ℝ :=
  gr t * ∑ c, if E c ∧ pk v c = ω then bt p c else 0

/-- Averaging over an independent block. -/
def sm (p : ℝ) (v : J → Grp t) (y : J → T) (f : Grp t → ℂ) (ω : Grp t) : ℂ :=
  ∑ c, (bt p c : ℂ) * ph y c * f (ω - pk v c)

/-- Fourier coefficients. -/
def hat (f : Grp t → ℂ) (z : Grp t) : ℂ := (gr t : ℂ)⁻¹ * ∑ ω, f ω * e (pairing ω z)

/-- The factor of a block at one character. -/
def fac (p : ℝ) (v : J → Grp t) (y : J → T) (z : Grp t) : ℂ :=
  ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i + pairing (v i) z))

lemma bt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (c : J → Bool) : 0 ≤ bt p c :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

lemma bt_sum (p : ℝ) : ∑ c : J → Bool, bt p c = 1 := by
  have := (Finset.prod_univ_sum (fun _ : J => (univ : Finset Bool))
    (fun _ b => (if b then p else 1 - p)))
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at this
  unfold bt
  rw [← this]; simp

lemma ph_norm (y : J → T) (c : J → Bool) : ‖ph y c‖ = 1 := by
  unfold ph
  rw [norm_prod]
  apply prod_eq_one
  intro i _
  cases c i <;> simp [e_norm]

lemma pairing_zero_left (z : Grp t) : pairing 0 z = 0 := by simp [pairing]

lemma pairing_comm (v z : Grp t) : pairing v z = pairing z v := by
  simp only [pairing, mul_comm]

lemma pairing_neg_left (v z : Grp t) : pairing (-v) z = -pairing v z := by
  simp [pairing]

lemma pairing_sub_left (v v' z : Grp t) : pairing (v - v') z = pairing v z - pairing v' z := by
  rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left, ← sub_eq_add_neg]

lemma pairing_sum {ι : Type*} (s : Finset ι) (f : ι → Grp t) (z : Grp t) :
    pairing (∑ i ∈ s, f i) z = ∑ i ∈ s, pairing (f i) z := by
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pairing_add_left, ih]

lemma phase_shift (v : J → Grp t) (y : J → T) (c : J → Bool) (z : Grp t) :
    ph y c * e (pairing (pk v c) z) = ph (fun i => y i + pairing (v i) z) c := by
  unfold ph pk
  rw [pairing_sum, e_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases c i <;> simp [e_add, e_zero, pairing_zero_left]

lemma bits_total (p : ℝ) (y : J → T) :
    ∑ c, (bt p c : ℂ) * ph y c = ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i)) := by
  have := (Finset.prod_univ_sum (fun _ : J => (univ : Finset Bool))
    (fun i b => (if b then (p : ℂ) * e (y i) else ((1 - p : ℝ) : ℂ))))
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at this
  rw [show (∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i))) = _ from
    prod_congr rfl fun _ _ => add_comm _ _, this]
  apply sum_congr rfl
  intro c _
  unfold bt ph
  rw [Complex.ofReal_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split_ifs <;> simp

lemma fac_norm (p : ℝ) (v : J → Grp t) (y : J → T) (z : Grp t) :
    ‖fac p v y z‖ = ∏ i, K p (y i + pairing (v i) z) := by
  unfold fac; rw [norm_prod]; rfl

/-! ## Inversion and Parseval -/

lemma conj_e (x : T) : conj (e x) = e (-x) := by
  rw [e_neg]
  exact eq_inv_of_mul_eq_one_right (e_conj x)

lemma characters_apart (ω ω' : Grp t) :
    ∑ z : Grp t, e (pairing ω z) * e (-pairing ω' z) = if ω = ω' then (gr t : ℂ) else 0 := by
  have := sum_characters (ω - ω')
  have h : ∀ z, e (pairing ω z) * e (-pairing ω' z) = e (pairing (ω - ω') z) := by
    intro z; rw [pairing_sub_left, sub_eq_add_neg, e_add]
  simp only [h, this, sub_eq_zero, gr]
  split_ifs <;> simp

lemma characters_apart' (z z' : Grp t) :
    ∑ ω : Grp t, e (pairing ω z) * e (-pairing ω z') = if z = z' then (gr t : ℂ) else 0 := by
  simp only [pairing_comm _ z, pairing_comm _ z']; exact characters_apart z z'

lemma gr_ne : (gr t : ℂ) ≠ 0 := by exact_mod_cast (gr_pos (t := t)).ne'

/-- Functions are recovered from their coefficients. -/
lemma inversion (f : Grp t → ℂ) (ω : Grp t) : f ω = ∑ z, hat f z * e (-pairing ω z) := by
  unfold hat
  simp only [mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm]
  simp only [← mul_sum, characters_apart]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [mul_comm (f ω), ← mul_assoc, inv_mul_cancel₀ gr_ne, one_mul]

/-- The coefficients of a trigonometric sum. -/
lemma hat_series (a : Grp t → ℂ) (z : Grp t) :
    hat (fun ω => ∑ z', a z' * e (-pairing ω z')) z = a z := by
  unfold hat
  simp only [sum_mul]
  rw [sum_comm]
  have : ∀ z', ∑ ω : Grp t, a z' * e (-pairing ω z') * e (pairing ω z) =
      a z' * if z = z' then (gr t : ℂ) else 0 := by
    intro z'
    rw [← characters_apart', mul_sum]
    apply sum_congr rfl; intro ω _; ring
  simp only [this]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm (a z), ← mul_assoc, inv_mul_cancel₀ gr_ne, one_mul]

lemma parseval (f : Grp t → ℂ) : ∑ z, ‖hat f z‖ ^ 2 = (gr t)⁻¹ * ∑ ω, ‖f ω‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * conj z := fun z => (Complex.mul_conj' z).symm
  simp only [h1]
  have h2 : ∀ z, hat f z * conj (hat f z) =
      ∑ ω, ((gr t : ℂ)⁻¹ * f ω * conj (hat f z)) * e (pairing ω z) := by
    intro z
    generalize conj (hat f z) = q
    rw [hat, mul_sum, sum_mul]
    apply sum_congr rfl; intro ω _; ring
  have h3 : ∀ ω, ∑ z, conj (hat f z) * e (pairing ω z) = conj (f ω) := by
    intro ω
    conv_rhs => rw [inversion f ω]
    rw [map_sum]
    apply sum_congr rfl; intro z _
    rw [map_mul, conj_e, neg_neg]
  simp only [h2]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro ω _
  simp only [mul_assoc, ← mul_sum, h3]

/-! ## Blocks -/

lemma hat_sm (p : ℝ) (v : J → Grp t) (y : J → T) (f : Grp t → ℂ) (z : Grp t) :
    hat (sm p v y f) z = hat f z * fac p v y z := by
  unfold hat sm
  simp only [sum_mul]
  rw [sum_comm]
  have : ∀ c : J → Bool, ∑ ω, (bt p c : ℂ) * ph y c * f (ω - pk v c) * e (pairing ω z) =
      (∑ ω, f ω * e (pairing ω z)) * ((bt p c : ℂ) * ph (fun i => y i + pairing (v i) z) c) := by
    intro c
    rw [← phase_shift, sum_mul]
    refine (Equiv.sum_comp (Equiv.addRight (pk v c)) _).symm.trans ?_
    apply sum_congr rfl
    intro ω _
    simp only [Equiv.coe_addRight, add_sub_cancel_right, pairing_add_left, e_add]
    ring
  simp only [this, ← mul_sum]
  rw [bits_total, mul_assoc]
  rfl

lemma sm_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (v : J → Grp t) (y : J → T) (f : Grp t → ℂ)
    (ω : Grp t) : ‖sm p v y f ω‖ ≤ ∑ c, bt p c * ‖f (ω - pk v c)‖ := by
  unfold sm
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  rw [norm_mul, norm_mul, ph_norm, Complex.norm_real, Real.norm_of_nonneg (bt_nonneg hp hp1 c), mul_one]

lemma sm_sup {p U : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (v : J → Grp t) (y : J → T) {f : Grp t → ℂ}
    (h : ∀ ω, ‖f ω‖ ≤ U) (ω : Grp t) : ‖sm p v y f ω‖ ≤ U := by
  refine (sm_le hp hp1 v y f ω).trans ?_
  calc _ ≤ ∑ c : J → Bool, bt p c * U := sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (h _) (bt_nonneg hp hp1 c)
    _ = U := by rw [← sum_mul, bt_sum, one_mul]

lemma sm_add (p : ℝ) (v : J → Grp t) (y : J → T) (f f' : Grp t → ℂ) (ω : Grp t) :
    sm p v y (fun ω => f ω + f' ω) ω = sm p v y f ω + sm p v y f' ω := by
  unfold sm; rw [← sum_add_distrib]; apply sum_congr rfl; intro c _; ring

/-- One character is an eigenfunction. -/
lemma sm_char (p : ℝ) (v : J → Grp t) (y : J → T) (a : ℂ) (z ω : Grp t) :
    sm p v y (fun ω => a * e (-pairing ω z)) ω = a * e (-pairing ω z) * fac p v y z := by
  unfold sm fac
  rw [← bits_total, mul_sum]
  apply sum_congr rfl
  intro c _
  rw [← phase_shift]
  have : -pairing (ω - pk v c) z = pairing (pk v c) z + -pairing ω z := by
    rw [pairing_sub_left]; abel
  simp only [this, e_add]; ring

lemma fn_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (J → Bool) → Prop) (v : J → Grp t) (y : J → T)
    (ω : Grp t) : ‖fn p E v y ω‖ ≤ ma p E v ω := by
  unfold fn ma
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg gr_pos.le]
  gcongr
  · exact gr_pos.le
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  split_ifs
  · rw [norm_mul, ph_norm, Complex.norm_real, Real.norm_of_nonneg (bt_nonneg hp hp1 c), mul_one]
  · simp

lemma ma_mean {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (J → Bool) → Prop) (v : J → Grp t) :
    (gr t)⁻¹ * ∑ ω, ma p E v ω ≤ 1 := by
  unfold ma
  rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ gr_pos.ne', one_mul, sum_comm, ← bt_sum (J := J) p]
  apply sum_le_sum
  intro c _
  by_cases h : E c
  · simp [h]
  · simp [h, bt_nonneg hp hp1 c]

/-- The probability that independent bits miss an event. -/
def ms (p : ℝ) (E : (J → Bool) → Prop) : ℝ := ∑ c : J → Bool, if E c then 0 else bt p c

/-- The coefficients of a block with an event are close to the product. -/
lemma hat_fn {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (J → Bool) → Prop) (v : J → Grp t) (y : J → T)
    (z : Grp t) : ‖hat (fn p E v y) z - fac p v y z‖ ≤ ms p E := by
  have h1 : hat (fn p E v y) z =
      ∑ c, if E c then (bt p c : ℂ) * ph (fun i => y i + pairing (v i) z) c else 0 := by
    unfold hat fn
    simp only [mul_assoc, sum_mul]
    rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ gr_ne, one_mul, sum_comm]
    apply sum_congr rfl
    intro c _
    rw [← phase_shift]
    by_cases h : E c
    · simp [h, mul_assoc]
    · simp [h]
  unfold fac ms
  rw [h1, ← bits_total, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  split_ifs
  · simp
  · rw [zero_sub, norm_neg, norm_mul, ph_norm, Complex.norm_real,
      Real.norm_of_nonneg (bt_nonneg hp hp1 c), mul_one]

lemma pk_sum (v : J ⊕ J' → Grp t) (c : J → Bool) (c' : J' → Bool) :
    pk v (Sum.elim c c') = pk (fun i => v (.inl i)) c + pk (fun i => v (.inr i)) c' := by
  unfold pk
  rw [Fintype.sum_sum_type]
  congr 1

lemma sum_two {R : Type*} [AddCommMonoid R] {inst : Fintype (J ⊕ J' → Bool)} (g : (J ⊕ J' → Bool) → R) :
    (@Finset.sum _ _ _ (@univ _ inst) g) = ∑ c' : J' → Bool, ∑ c : J → Bool, g (Sum.elim c c') := by
  rw [sum_comm, ← Fintype.sum_prod_type (f := fun q : (J → Bool) × (J' → Bool) => g (Sum.elim q.1 q.2))]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow J J' Bool) _ _ fun c => ?_
  congr 1
  funext i
  cases i <;> rfl

/-- A further independent block acts by averaging. -/
lemma fn_sum (p : ℝ) (E : (J → Bool) → Prop) (v : J ⊕ J' → Grp t) (y : J ⊕ J' → T) :
    fn p (fun c => E (fun i => c (.inl i))) v y =
      sm p (fun i => v (.inr i)) (fun i => y (.inr i))
        (fn p E (fun i => v (.inl i)) (fun i => y (.inl i))) := by
  funext ω
  unfold fn sm
  rw [sum_two, mul_sum]
  apply sum_congr rfl
  intro c' _
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [pk_sum]
  have e2 : bt p (Sum.elim c c') = bt p c * bt p c' := by
    unfold bt; rw [Fintype.prod_sum_type]; congr 1
  have e3 : ph y (Sum.elim c c') = ph (fun i => y (.inl i)) c * ph (fun i => y (.inr i)) c' := by
    unfold ph; rw [Fintype.prod_sum_type]; congr 1
  have e4 : (pk (fun i => v (.inl i)) c + pk (fun i => v (.inr i)) c' = ω) ↔
      (pk (fun i => v (.inl i)) c = ω - pk (fun i => v (.inr i)) c') := eq_sub_iff_add_eq.symm
  simp only [e2, e3, e4, Sum.elim_inl]
  split_ifs
  · push_cast; ring
  · simp

end MarginGood
