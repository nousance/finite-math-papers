module

public import Review.BallsFillingProof.Average
public import Mathlib.Combinatorics.SetFamily.LYM

@[expose] public section

/-! Independent bits, Gibbs' inequality, and a positive weighted sum of bits. -/

noncomputable section
namespace BallsEnt
open Finset
open scoped Classical
open BallsFill (words mem_words card_words mean)

variable {H ι : Type} [Fintype H] [Fintype ι]

def bit (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The probability of a word under independent bits of parameter p. -/
def wt (p : ℝ) (x : H → Bool) : ℝ := ∏ i, bit p (x i)

def wgt (x : H → Bool) : ℕ := #{i | x i = true}

lemma bit_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bit p b := by
  cases b <;> simp [bit] <;> linarith

lemma bit_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 < bit p b := by
  cases b <;> simp [bit] <;> linarith

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : H → Bool) : 0 ≤ wt p x :=
  Finset.prod_nonneg fun _ _ => bit_nonneg h0 h1 _

lemma wt_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (x : H → Bool) : 0 < wt p x :=
  Finset.prod_pos fun _ _ => bit_pos h0 h1 _

lemma sum_bit (p : ℝ) : ∑ b, bit p b = 1 := by simp [bit]

lemma sum_prod (g : H → Bool → ℝ) : ∑ x : H → Bool, ∏ i, g i (x i) = ∏ i, ∑ b, g i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma sum_wt (p : ℝ) : ∑ x : H → Bool, wt p x = 1 := by
  unfold wt
  rw [sum_prod (fun _ => bit p)]; simp only [sum_bit, prod_const_one]

lemma wt_eq (p : ℝ) (x : H → Bool) : wt p x = p ^ wgt x * (1 - p) ^ (Fintype.card H - wgt x) := by
  unfold wt bit wgt
  rw [Finset.prod_ite]
  simp only [prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset H)) (fun i => x i = true)
  rw [card_univ] at this; omega

lemma wt_lower {η p : ℝ} (hη : 0 ≤ η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (x : H → Bool) : η ^ Fintype.card H ≤ wt p x := by
  unfold wt
  rw [← card_univ, ← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => hη) fun i _ => ?_
  cases x i <;> simp [bit] <;> linarith

/-- Mean of a function of the weight. -/
lemma sum_weight (p : ℝ) (F : ℕ → ℝ) : ∑ x : H → Bool, wt p x * F (wgt x) =
    ∑ t ∈ range (Fintype.card H + 1), ((Fintype.card H).choose t : ℝ) * p ^ t * (1 - p) ^ (Fintype.card H - t) * F t := by
  have hm : ∀ x ∈ (univ : Finset (H → Bool)), wgt x ∈ range (Fintype.card H + 1) := by
    intro x _
    have : wgt x ≤ Fintype.card H := (card_filter_le _ _).trans (by simp)
    simp; omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => p ^ t * (1 - p) ^ (Fintype.card H - t) * F t)
    (fun x hx => by rw [wt_eq, (mem_filter.1 hx).2])]
  have e : #(univ.filter fun x : H → Bool => wgt x = t) = (Fintype.card H).choose t := by
    rw [← card_words]; rfl
  rw [sum_const, e, nsmul_eq_mul]; ring

/-- The marginal on a set of coordinates. -/
lemma marginal (p : ℝ) (J : Finset ι) (G : (↥J → Bool) → ℝ) :
    ∑ x : ι → Bool, wt p x * G (fun a => x a.1) = ∑ z : ↥J → Bool, wt p z * G z := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => Bool)
  have h1 : ∀ x : ι → Bool, wt p x * G (fun a => x a.1) = (wt p (e x).1 * G (e x).1) * wt p (e x).2 := by
    intro x
    have : wt p x = wt p (e x).1 * wt p (e x).2 := by
      unfold wt
      have h := (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ J) (fun i => bit p (x i))).symm
      refine h.trans (congrArg₂ _ ?_ ?_)
      · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
      · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    rw [this, mul_right_comm]; rfl
  rw [Finset.sum_congr rfl fun x _ => h1 x, e.sum_comp (fun q => (wt p q.1 * G q.1) * wt p q.2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only
  rw [← Finset.mul_sum]
  have h := sum_wt (H := {i // i ∉ J}) p
  have h2 : ∑ i : {i // i ∉ J} → Bool, wt p i = 1 := by convert h
  convert mul_one _

/-- Gibbs' inequality in the form used throughout. -/
lemma gibbs {Ω : Type} [Fintype Ω] (w r : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, 0 < r x)
    (h : ∑ x, w x * r x ≤ ∑ x, w x) : ∑ x, w x * Real.log (r x) ≤ 0 := by
  have : ∑ x, w x * Real.log (r x) ≤ ∑ x, (w x * r x - w x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hr x)) (hw x)
    linarith
  rw [Finset.sum_sub_distrib] at this
  linarith

/-! ### One positive sum -/

def lin (l : H → ℝ) (x : H → Bool) : ℝ := ∑ i, if x i then l i else 0

/-- The number of values of the sum. -/
def vals (l : H → ℝ) : ℕ := #(univ.image (lin l))

/-- The probability of the value of the sum at x. -/
def atom (p : ℝ) (l : H → ℝ) (x : H → Bool) : ℝ := ∑ y : H → Bool with lin l y = lin l x, wt p y

/-- The entropy of the letters given the sum. -/
def gain (p : ℝ) (l : H → ℝ) : ℝ := ∑ z : H → Bool, wt p z * Real.log (atom p l z / wt p z)

def spread (l : H → ℝ) (x : H → Bool) : ℝ :=
  ∑ y : H → Bool with lin l y = lin l x, ((Fintype.card H).choose (wgt y) : ℝ)⁻¹

lemma choose_pos' (x : H → Bool) : (0 : ℝ) < (Fintype.card H).choose (wgt x) := by
  exact_mod_cast Nat.choose_pos ((card_filter_le _ _).trans (by simp) : wgt x ≤ Fintype.card H)

lemma spread_pos (l : H → ℝ) (x : H → Bool) : 0 < spread l x :=
  Finset.sum_pos (fun y _ => inv_pos.2 (choose_pos' y)) ⟨x, by simp⟩

lemma atom_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (l : H → ℝ) (x : H → Bool) : 0 < atom p l x :=
  Finset.sum_pos (fun y _ => wt_pos h0 h1 y) ⟨x, by simp⟩

lemma spread_le (l : H → ℝ) (hl : ∀ i, 0 < l i) (x : H → Bool) : spread l x ≤ 1 := by
  let S : Finset (Finset H) := (univ.filter fun y : H → Bool => lin l y = lin l x).image fun y => univ.filter fun i => y i = true
  have hinj : Function.Injective fun y : H → Bool => univ.filter fun i => y i = true := by
    intro y z h; funext i
    have := Finset.ext_iff.1 h i
    simp only [mem_filter, mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe S) := by
    intro A hA B hB hne hsub
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hA)
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hB)
    have hy := (mem_filter.1 hy).2
    have hz := (mem_filter.1 hz).2
    have e : ∀ u : H → Bool, lin l u = ∑ i ∈ univ.filter (fun i => u i = true), l i := fun u => by
      unfold lin; rw [Finset.sum_filter]
    have hss := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
    obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset hss
    have : ∑ i ∈ univ.filter (fun i => y i = true), l i < ∑ i ∈ univ.filter (fun i => z i = true), l i :=
      Finset.sum_lt_sum_of_subset hsub hi hi' (hl i) fun k _ _ => (hl k).le
    rw [← e, ← e, hy, hz] at this
    exact lt_irrefl _ this
  have := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) hanti
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at this
  exact this

lemma sum_swap (F : (H → Bool) → (H → Bool) → ℝ) (l : H → ℝ) :
    ∑ x : H → Bool, ∑ y : H → Bool with lin l y = lin l x, F x y = ∑ y : H → Bool, ∑ x : H → Bool with lin l x = lin l y, F x y := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [eq_comm]

lemma atom_congr {p : ℝ} {l : H → ℝ} {x y : H → Bool} (h : lin l y = lin l x) : atom p l y = atom p l x := by
  unfold atom; rw [h]

lemma spread_congr {l : H → ℝ} {x y : H → Bool} (h : lin l y = lin l x) : spread l y = spread l x := by
  unfold spread; rw [h]

/-- Sum over a class, each class counted once per value. -/
lemma sum_class (l : H → ℝ) (F : ℝ → ℝ) (G : (H → Bool) → ℝ) :
    ∑ v ∈ univ.image (lin l), F v * ∑ y : H → Bool with lin l y = v, G y = ∑ x : H → Bool, F (lin l x) * G x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (lin l)) (g := lin l) (fun x _ => mem_image_of_mem _ (mem_univ x))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]

lemma sum_inv_choose : ∑ x : H → Bool, ((Fintype.card H).choose (wgt x) : ℝ)⁻¹ = Fintype.card H + 1 := by
  have h := sum_weight (H := H) (1 / 2) (fun t => ((Fintype.card H).choose t : ℝ)⁻¹)
  have e : ∀ x : H → Bool, wt (1 / 2) x = (1 / 2 : ℝ) ^ Fintype.card H := by
    intro x
    have hle : wgt x ≤ Fintype.card H := (card_filter_le _ _).trans (by simp)
    rw [wt_eq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]; congr 1; omega
  simp only [e] at h
  rw [← Finset.mul_sum] at h
  have h2 : ∑ t ∈ range (Fintype.card H + 1), ((Fintype.card H).choose t : ℝ) * (1 / 2) ^ t * (1 - 1 / 2) ^ (Fintype.card H - t) *
      ((Fintype.card H).choose t : ℝ)⁻¹ = ∑ _t ∈ range (Fintype.card H + 1), (1 / 2 : ℝ) ^ Fintype.card H := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht : t ≤ Fintype.card H := by simpa [Nat.lt_succ_iff] using ht
    have hc : ((Fintype.card H).choose t : ℝ) ≠ 0 := by
      have := Nat.choose_pos ht; positivity
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have : (1 / 2 : ℝ) ^ Fintype.card H = (1 / 2) ^ t * (1 / 2) ^ (Fintype.card H - t) := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [h2, sum_const, card_range, nsmul_eq_mul, mul_comm] at h
  have := mul_right_cancel₀ (by positivity) h
  rw [this]; push_cast; ring

/-- The entropy of the letters given a positive sum, with the loss from additional values. -/
lemma positive_sum {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (l : H → ℝ) (hl : ∀ i, 0 < l i) :
    gain p l ≤
      mean (Fintype.card H) p - η ^ Fintype.card H * (vals l - (Fintype.card H + 1)) := by
  unfold vals gain
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  set j := Fintype.card H with hj
  have hmean : mean j p = ∑ z : H → Bool, wt p z * Real.log (j.choose (wgt z)) := by
    rw [sum_weight p (fun t => Real.log (j.choose t))]; rfl
  have wp := fun z : H → Bool => wt_pos hp0 hp1 z
  have ap := fun z : H → Bool => atom_pos hp0 hp1 l z
  have sp := fun z : H → Bool => spread_pos l z
  have cp := fun z : H → Bool => choose_pos' z
  -- Gibbs
  have hg := gibbs (fun z : H → Bool => wt p z) (fun z => atom p l z / (wt p z * j.choose (wgt z) * spread l z))
    (fun z => (wp z).le) (fun z => by have := wp z; have := ap z; have := sp z; have := cp z; positivity) ?_
  swap
  · have e1 : ∀ x : H → Bool, wt p x * (atom p l x / (wt p x * j.choose (wgt x) * spread l x)) =
        ∑ y : H → Bool with lin l y = lin l x, wt p y * ((j.choose (wgt x) : ℝ)⁻¹ * (spread l x)⁻¹) := by
      intro x
      rw [← Finset.sum_mul]
      have := (wp x).ne'; have := (sp x).ne'; have := (cp x).ne'
      change _ = atom p l x * _
      field_simp
    rw [Finset.sum_congr rfl fun x _ => e1 x, sum_swap]
    refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.sum_congr rfl (g := fun x => wt p y * (spread l y)⁻¹ * (j.choose (wgt x) : ℝ)⁻¹)
      (fun x hx => by rw [spread_congr (mem_filter.1 hx).2]; ring), ← Finset.mul_sum]
    change _ * spread l y = _
    have := (sp y).ne'
    field_simp
  have e2 : ∀ z : H → Bool, wt p z * Real.log (atom p l z / (wt p z * j.choose (wgt z) * spread l z)) =
      wt p z * Real.log (atom p l z / wt p z) - wt p z * Real.log (j.choose (wgt z)) - wt p z * Real.log (spread l z) := by
    intro z
    have a := (wp z).ne'; have b := (sp z).ne'; have c := (cp z).ne'; have d := (ap z).ne'
    rw [Real.log_div d (by positivity), Real.log_mul (by positivity) b, Real.log_mul a c, Real.log_div d a]
    ring
  rw [Finset.sum_congr rfl fun z _ => e2 z, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hmean] at hg
  -- loss
  have hloss : ∑ z : H → Bool, wt p z * Real.log (spread l z) ≤ - (η ^ j * (#(univ.image (lin l)) - (j + 1))) := by
    have s1 : ∑ z : H → Bool, wt p z * Real.log (spread l z) ≤ ∑ z : H → Bool, (spread l z - 1) * wt p z := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (sp z)) (wp z).le
    let S : ℝ → ℝ := fun v => ∑ y : H → Bool with lin l y = v, ((Fintype.card H).choose (wgt y) : ℝ)⁻¹
    have s2 := sum_class l (fun v => S v - 1) (wt p)
    refine s1.trans ?_
    change ∑ z : H → Bool, (S (lin l z) - 1) * wt p z ≤ _
    rw [← s2]
    have s3 : ∑ v ∈ univ.image (lin l), (S v - 1) * ∑ y : H → Bool with lin l y = v, wt p y ≤
        ∑ v ∈ univ.image (lin l), (S v - 1) * η ^ j := by
      refine Finset.sum_le_sum fun v hv => ?_
      obtain ⟨x, _, rfl⟩ := mem_image.1 hv
      refine mul_le_mul_of_nonpos_left ?_ ?_
      · exact (wt_lower hη.le h0 h1 x).trans (Finset.single_le_sum (f := wt p) (fun y _ => (wp y).le) (by simp))
      · have := spread_le l hl x
        change spread l x - 1 ≤ 0; linarith
    refine s3.trans ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    have s4 := sum_class l (fun _ => 1) (fun y => ((Fintype.card H).choose (wgt y) : ℝ)⁻¹)
    simp only [one_mul] at s4
    rw [sum_inv_choose] at s4
    change ∑ v ∈ univ.image (lin l), S v = _ at s4
    rw [s4]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    apply le_of_eq; ring
  linarith

end BallsEnt
