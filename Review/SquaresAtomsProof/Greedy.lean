module

public import Review.SquaresAtomsProof.Atoms
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # The short list -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

variable {n q : ℕ}

abbrev ch [NeZero q] (x : ZMod q) : ℂ := ZMod.stdAddChar x

lemma re_char [NeZero q] (x : ZMod q) : (ch x).re = 1 - 2 * Real.sin (Real.pi * dist x) ^ 2 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have e : (ZMod.stdAddChar x : ℂ) = Complex.exp (((2 * Real.pi * (x.valMinAbs / q) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs x]
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  show (ZMod.stdAddChar x : ℂ).re = _
  rw [e, Complex.exp_ofReal_mul_I_re]
  have a : 2 * (Real.pi * dist x) = |2 * Real.pi * (x.valMinAbs / q)| := by
    unfold dist
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos q0]; ring
  rw [← Real.cos_abs, ← a]
  have h2 := Real.cos_two_mul (Real.pi * dist x)
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * dist x)
  linarith

lemma sin_le [NeZero q] (x : ZMod q) : Real.sin (Real.pi * dist x) ^ 2 ≤ 10 * dist x ^ 2 := by
  have d0 := dist_nonneg x
  have h : |Real.sin (Real.pi * dist x)| ≤ |Real.pi * dist x| := Real.abs_sin_le_abs
  have h2 := sq_le_sq.2 h
  have : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  calc _ ≤ (Real.pi * dist x) ^ 2 := h2
    _ = Real.pi ^ 2 * dist x ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The characteristic function of the difference of two bits of mean 1/4. -/
def ph [NeZero q] (x : ZMod q) : ℝ := 5 / 8 + 3 / 8 * (ch x).re

lemma ph_eq [NeZero q] (x : ZMod q) : ph x = 1 - 3 / 4 * Real.sin (Real.pi * dist x) ^ 2 := by unfold ph; rw [re_char]; ring

lemma ph_pos [NeZero q] (x : ZMod q) : 0 < ph x := by
  rw [ph_eq]; nlinarith [Real.sin_sq_le_one (Real.pi * dist x)]

lemma ph_le [NeZero q] (x : ZMod q) : ph x ≤ 1 := by rw [ph_eq]; nlinarith [sq_nonneg (Real.sin (Real.pi * dist x))]

lemma exp_low {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 3 / 4) : Real.exp (-(2 * u)) ≤ 1 - u := by
  obtain ⟨-, c⟩ := convexOn_exp
  have c := c (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(3 / 2) : ℝ)) (show 0 ≤ 1 - 4 / 3 * u by linarith) (show 0 ≤ 4 / 3 * u by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at c
  have e : Real.exp (-(3 / 2)) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    have : Real.exp (3 / 2) = Real.exp (3 / 4) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [this]; nlinarith
  have e2 : 4 / 3 * u * -(3 / 2) = -(2 * u) := by ring
  rw [e2] at c
  nlinarith

lemma ph_low [NeZero q] (x : ZMod q) : Real.exp (-(15 * dist x ^ 2)) ≤ ph x := by
  rw [ph_eq]
  have s0 := sq_nonneg (Real.sin (Real.pi * dist x))
  have s1 := Real.sin_sq_le_one (Real.pi * dist x)
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_low (by positivity) (by linarith))
  have := sin_le x
  linarith

def en (I : Finset (Fin n)) (z : ZMod q) (v : Fin n → ZMod q) : ℝ := ∑ i ∈ I, dist (z * v i) ^ 2

def ret [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) : ℝ := 1 / q * ∑ z : ZMod q, ∏ i ∈ I, ph (z * v i)

def hit [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) (t : ZMod q) : ℝ := 1 / q * ∑ z : ZMod q, (ch (z * t)).re * ∏ i ∈ I, ph (z * v i)

lemma en_nonneg (I : Finset (Fin n)) (z : ZMod q) (v : Fin n → ZMod q) : 0 ≤ en I z v := sum_nonneg fun _ _ => sq_nonneg _

lemma prod_low [NeZero q] (I : Finset (Fin n)) (z : ZMod q) (v : Fin n → ZMod q) : Real.exp (-(15 * en I z v)) ≤ ∏ i ∈ I, ph (z * v i) := by
  unfold en
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ph_low _

lemma ret_nonneg [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) : 0 ≤ ret I v :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => (ph_pos _).le)

lemma ret_insert [NeZero q] {I : Finset (Fin n)} (v : Fin n → ZMod q) {i : Fin n} (hi : i ∉ I) :
    ret (insert i I) v = 5 / 8 * ret I v + 3 / 8 * hit I v (v i) := by
  unfold ret hit
  simp only [prod_insert hi]
  have : ∀ z : ZMod q, ph (z * v i) * ∏ i ∈ I, ph (z * v i) = 5 / 8 * ∏ i ∈ I, ph (z * v i) + 3 / 8 * ((ch (z * v i)).re * ∏ i ∈ I, ph (z * v i)) := by
    intro z; conv_lhs => rw [ph]
    ring
  simp only [this, sum_add_distrib, ← mul_sum]; ring

/-- The sums of k members of S. -/
def lay (S : Finset (ZMod q)) : ℕ → Finset (ZMod q)
  | 0 => {0}
  | k + 1 => (lay S k ×ˢ S).image fun r => r.1 + r.2

lemma mem_lay {S : Finset (ZMod q)} {k : ℕ} {z : ZMod q} : z ∈ lay S (k + 1) ↔ ∃ x ∈ lay S k, ∃ s ∈ S, x + s = z := by
  change z ∈ (lay S k ×ˢ S).image (fun r => r.1 + r.2) ↔ _
  constructor
  · intro h
    obtain ⟨⟨x, s⟩, h1, rfl⟩ := mem_image.1 h
    exact ⟨x, (mem_product.1 h1).1, s, (mem_product.1 h1).2, rfl⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact mem_image.2 ⟨(x, s), mem_product.2 ⟨hx, hs⟩, rfl⟩

lemma lay_mono {S : Finset (ZMod q)} (h0 : (0 : ZMod q) ∈ S) {k m : ℕ} (h : k ≤ m) : lay S k ⊆ lay S m := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans fun x hx => mem_lay.2 ⟨x, hx, 0, h0, add_zero x⟩

lemma lay_energy {S : Finset (ZMod q)} [NeZero q] {I : Finset (Fin n)} {v : Fin n → ZMod q} {M : ℝ} (h : ∀ s ∈ S, en I s v ≤ M) :
    ∀ k : ℕ, ∀ z ∈ lay S k, en I z v ≤ (k : ℝ) ^ 2 * M := by
  have M0 : ∀ s ∈ S, 0 ≤ M := fun s hs => (en_nonneg I s v).trans (h s hs)
  intro k
  induction k with
  | zero =>
    intro z hz
    have : z = 0 := mem_singleton.1 hz
    subst this
    simp [en, dist]
  | succ k ih =>
    intro z hz
    obtain ⟨x, hx, s, hs, rfl⟩ := mem_lay.1 hz
    have hM := M0 s hs
    have h1 := ih x hx
    have h2 := h s hs
    by_cases k0 : k = 0
    · subst k0
      have : x = 0 := mem_singleton.1 hx
      subst this
      rw [zero_add]; simpa using h2
    have kr : (0 : ℝ) < k := by positivity
    have pt : ∀ i, dist ((x + s) * v i) ^ 2 ≤ (1 + 1 / k) * dist (x * v i) ^ 2 + (1 + k) * dist (s * v i) ^ 2 := by
      intro i
      have t := dist_add (x * v i) (s * v i)
      rw [← add_mul] at t
      have t0 := dist_nonneg ((x + s) * v i)
      obtain ⟨a, ha⟩ : ∃ a, a = dist (x * v i) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = dist (s * v i) := ⟨_, rfl⟩
      rw [← ha, ← hb] at t ⊢
      have : (a + b) ^ 2 ≤ (1 + 1 / k) * a ^ 2 + (1 + k) * b ^ 2 := by
        have : (1 + 1 / (k : ℝ)) * a ^ 2 + (1 + k) * b ^ 2 - (a + b) ^ 2 = (a - k * b) ^ 2 / k := by field_simp; ring
        have : 0 ≤ (a - k * b) ^ 2 / k := by positivity
        linarith
      exact (pow_le_pow_left₀ t0 t 2).trans this
    calc en I (x + s) v ≤ ∑ i ∈ I, ((1 + 1 / (k : ℝ)) * dist (x * v i) ^ 2 + (1 + k) * dist (s * v i) ^ 2) := sum_le_sum fun i _ => pt i
      _ = (1 + 1 / (k : ℝ)) * en I x v + (1 + k) * en I s v := by unfold en; rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ (1 + 1 / (k : ℝ)) * ((k : ℝ) ^ 2 * M) + (1 + k) * M := by gcongr
      _ = _ := by push_cast; field_simp; ring

lemma lay_add {S : Finset (ZMod q)} {k m : ℕ} {x y : ZMod q} (hx : x ∈ lay S k) (hy : y ∈ lay S m) : x + y ∈ lay S (k + m) := by
  induction m generalizing y with
  | zero => have : y = 0 := mem_singleton.1 hy
            subst this; simpa using hx
  | succ m ih =>
    obtain ⟨u, hu, s, hs, rfl⟩ := mem_lay.1 hy
    exact mem_lay.2 ⟨x + u, ih hu, s, hs, by ring⟩

lemma lay_stuck {S : Finset (ZMod q)} {k : ℕ} (h : lay S (k + 1) = lay S k) (h0 : (0 : ZMod q) ∈ S) {s : ZMod q} (hs : s ∈ S) (t : ℕ) : t • s ∈ lay S k := by
  induction t with
  | zero => rw [zero_smul]; exact lay_mono h0 (Nat.zero_le k) (mem_singleton_self _)
  | succ t ih => rw [← h]; exact mem_lay.2 ⟨_, ih, s, hs, (succ_nsmul s t).symm⟩

/-- Growth of the sums. -/
lemma lay_grow {S : Finset (ZMod q)} (h0 : (0 : ZMod q) ∈ S) (sym : ∀ s ∈ S, -s ∈ S) {j : ℕ} (no : ∀ k < j, lay S (k + 1) ≠ lay S k) :
    j * #S ≤ 3 * #(lay S j) := by
  have ex : ∀ m : ℕ, 3 * m + 1 ≤ j → ∃ y ∈ lay S (3 * m), m = 0 ∨ y ∉ lay S (3 * m - 1) := by
    intro m hm
    by_cases m0 : m = 0
    · subst m0; exact ⟨0, mem_singleton_self _, Or.inl rfl⟩
    · have h1 := no (3 * m - 1) (by omega)
      rw [show 3 * m - 1 + 1 = 3 * m by omega] at h1
      by_contra hc
      push Not at hc
      exact h1 (Subset.antisymm (fun y hy => (hc y hy).2) (lay_mono h0 (by omega)))
  let J := (j + 2) / 3
  have hJ : ∀ m ∈ range J, 3 * m + 1 ≤ j := by intro m hm; have := mem_range.1 hm; omega
  choose! y y1 y2 using ex
  have dis : ∀ m ∈ range J, ∀ m' ∈ range J, m < m' → Disjoint (S.image fun s => y m + s) (S.image fun s => y m' + s) := by
    intro m hm m' hm' lt
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨s', hs', e⟩ := mem_image.1 hx'
    have : y m' = (y m + s) + -s' := by rw [← e]; ring
    refine (y2 m' (hJ m' hm')).resolve_left (by omega) ?_
    rw [this]
    exact lay_mono h0 (by omega : 3 * m + 1 + 1 ≤ 3 * m' - 1) (mem_lay.2 ⟨_, mem_lay.2 ⟨_, y1 m (hJ m hm), s, hs, rfl⟩, -s', sym s' hs', rfl⟩)
  have sub : (range J).biUnion (fun m => S.image fun s => y m + s) ⊆ lay S j := by
    intro x hx
    obtain ⟨m, hm, hx⟩ := mem_biUnion.1 hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact lay_mono h0 (hJ m hm) (mem_lay.2 ⟨_, y1 m (hJ m hm), s, hs, rfl⟩)
  have c := card_le_card sub
  rw [card_biUnion (fun m hm m' hm' ne => by
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · exact dis m hm m' hm' h
    · exact (dis m' hm' m hm h).symm)] at c
  simp only [card_image_of_injective _ (add_right_injective _), sum_const, card_range, smul_eq_mul] at c
  have : j ≤ 3 * J := by omega
  calc j * #S ≤ 3 * J * #S := Nat.mul_le_mul_right _ this
    _ = 3 * (J * #S) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ c

/-- A nonzero element all of whose multiples have small energy. -/
lemma multiples [NeZero q] {v : Fin n → ZMod q} {D M : ℝ} (spread : ∀ P : ℕ, P.Prime → P ∣ q → D ≤ #{i | ¬ P ∣ (v i).val}) {s : ZMod q} (s0 : s ≠ 0)
    (h : ∀ t : ℕ, en univ (t • s) v ≤ M) : D ≤ 20 * M := by
  obtain ⟨o, ho⟩ : ∃ o, o = addOrderOf s := ⟨_, rfl⟩
  have opos : 0 < o := ho ▸ addOrderOf_pos s
  have o1 : o ≠ 1 := fun h1 => s0 (AddMonoid.addOrderOf_eq_one_iff.1 (ho ▸ h1))
  obtain ⟨P, hP, Po⟩ := Nat.exists_prime_and_dvd o1
  have oq : o ∣ q := by
    rw [ho]; apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul]; simp
  let r : ZMod q := (o / P) • s
  have ro : addOrderOf r = P := by
    show addOrderOf ((o / P) • s) = P
    rw [addOrderOf_nsmul' s (Nat.div_pos (Nat.le_of_dvd opos Po) hP.pos).ne', ← ho, Nat.gcd_eq_right (Nat.div_dvd_of_dvd Po), Nat.div_div_self Po opos.ne']
  have zero : ∀ i, ¬ P ∣ (v i).val → ∑ t ∈ range P, (ch ((t • r) * v i)).re = 0 := by
    intro i hi
    let w : ℂ := ch (r * v i)
    have e : ∀ t : ℕ, ch ((t • r) * v i) = w ^ t := by
      intro t
      rw [smul_mul_assoc]; exact AddChar.map_nsmul_eq_pow _ _ _
    have w1 : w ≠ 1 := by
      intro hw
      have : r * v i = 0 := ZMod.injective_stdAddChar (hw.trans (AddChar.map_zero_eq_one _).symm)
      apply hi
      rw [← ro]; apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]; exact this
    have wP : w ^ P = 1 := by
      rw [← e, ← ro, addOrderOf_nsmul_eq_zero, zero_mul]; exact AddChar.map_zero_eq_one _
    have g := mul_neg_geom_sum w P
    rw [wP, sub_self] at g
    have g := (mul_eq_zero.1 g).resolve_left (sub_ne_zero.2 (Ne.symm w1))
    rw [← Complex.re_sum]
    simp only [e, g, Complex.zero_re]
  have low : ∀ i, ¬ P ∣ (v i).val → (P : ℝ) / 20 ≤ ∑ t ∈ range P, dist ((t • r) * v i) ^ 2 := by
    intro i hi
    have z := zero i hi
    simp only [re_char, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum] at z
    have : ∑ t ∈ range P, Real.sin (Real.pi * dist ((t • r) * v i)) ^ 2 ≤ ∑ t ∈ range P, 10 * dist ((t • r) * v i) ^ 2 := sum_le_sum fun t _ => sin_le _
    rw [← mul_sum] at this
    simp only [nsmul_eq_mul] at this ⊢
    linarith
  have Pr : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have up : ∑ t ∈ range P, en univ (t • r) v ≤ P * M := by
    calc _ ≤ ∑ _t ∈ range P, M := sum_le_sum fun t _ => by
          show en univ (t • ((o / P) • s)) v ≤ M
          rw [smul_smul]; exact h _
      _ = _ := by simp
  have dn : #{i | ¬ P ∣ (v i).val} * ((P : ℝ) / 20) ≤ ∑ t ∈ range P, en univ (t • r) v := by
    unfold en
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun i hi => low i (mem_filter.1 hi).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have sp := spread P hP (Po.trans oq)
  have : D * ((P : ℝ) / 20) ≤ P * M := (mul_le_mul_of_nonneg_right sp (by positivity)).trans (dn.trans up)
  have : P * D ≤ P * (20 * M) := by linarith
  exact le_of_mul_le_mul_left this Pr

/-- The weights and the mean ratio of energies. -/
def om (κ : ℝ) (v : Fin n → ZMod q) (z : ZMod q) : ℝ := Real.exp (-κ * en univ z v)
def WW [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) : ℝ := ∑ z : ZMod q, om κ v z
def RR [NeZero q] (κ : ℝ) (I : Finset (Fin n)) (v : Fin n → ZMod q) : ℝ := ∑ z : ZMod q, om κ v z * (en I z v / en univ z v)

theorem claim [NeZero q] {κ L D : ℝ} (hκ : 0 < κ) (h1 : 15 / L ^ 4 ≤ κ / 2) (h2 : 10 * L ≤ Real.exp (κ * L / 2)) (h3 : 100 ≤ L)
    (h4 : 20 * L ^ 3 < D) {v : Fin n → ZMod q} (spread : ∀ P : ℕ, P.Prime → P ∣ q → D ≤ #{i | ¬ P ∣ (v i).val}) (W2 : 2 < WW κ v)
    {I : Finset (Fin n)} (hR : RR κ I v ≤ WW κ v / L ^ 5) : L / 40 * (WW κ v / q) ≤ ret I v := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have L0 : 0 < L := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = WW κ v := ⟨_, rfl⟩
  rw [← hW] at W2 hR ⊢
  have W0 : 0 < W := by linarith
  have o0 : ∀ z, 0 < om κ v z := fun z => Real.exp_pos _
  have o1 : ∀ z, om κ v z ≤ 1 := fun z => Real.exp_le_one_iff.2 (by have := en_nonneg univ z v; nlinarith)
  suffices H : L / 40 * W ≤ ∑ z : ZMod q, ∏ i ∈ I, ph (z * v i) by
    unfold ret
    calc L / 40 * (W / q) = 1 / q * (L / 40 * W) := by ring
      _ ≤ _ := by gcongr
  have pp : ∀ z, 0 ≤ ∏ i ∈ I, ph (z * v i) := fun z => prod_nonneg fun _ _ => (ph_pos _).le
  -- the frequencies violating the ratio bound
  let G : Finset (ZMod q) := univ.filter fun z => en I z v ≤ en univ z v / L ^ 4
  have bad : ∑ z ∈ univ.filter (fun z => ¬ en I z v ≤ en univ z v / L ^ 4), om κ v z ≤ W / L := by
    have : ∑ z ∈ univ.filter (fun z => ¬ en I z v ≤ en univ z v / L ^ 4), om κ v z ≤ L ^ 4 * RR κ I v := by
      unfold RR
      rw [mul_sum]
      refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => ?_)
      · have hz := (mem_filter.1 hz).2
        push Not at hz
        have e0 := en_nonneg univ z v
        have e1 : en I z v ≤ en univ z v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
        have epos : 0 < en univ z v := by
          rcases e0.lt_or_eq with h | h
          · exact h
          · rw [← h] at hz e1; simp at hz; linarith
        have : 1 ≤ L ^ 4 * (en I z v / en univ z v) := by
          rw [div_lt_iff₀ (by positivity)] at hz
          rw [← mul_div_assoc, le_div_iff₀ epos]; linarith
        calc om κ v z ≤ om κ v z * (L ^ 4 * (en I z v / en univ z v)) := le_mul_of_one_le_right (o0 z).le this
          _ = _ := by ring
      · have := o0 z
        have := en_nonneg I z v
        have := en_nonneg univ z v
        positivity
    refine this.trans ?_
    calc L ^ 4 * RR κ I v ≤ L ^ 4 * (W / L ^ 5) := by gcongr
      _ = W / L := by field_simp
  have wl : W / L ≤ W / 100 := by gcongr
  have tot : ∑ z ∈ G, om κ v z + ∑ z ∈ univ.filter (fun z => ¬ en I z v ≤ en univ z v / L ^ 4), om κ v z = W := by
    rw [hW]; exact sum_filter_add_sum_filter_not _ _ _
  let G1 := G.filter fun z => L < en univ z v
  let S := G.filter fun z => ¬ L < en univ z v
  have tot2 : ∑ z ∈ G1, om κ v z + ∑ z ∈ S, om κ v z = ∑ z ∈ G, om κ v z := sum_filter_add_sum_filter_not _ _ _
  by_cases c1 : W / 10 ≤ ∑ z ∈ G1, om κ v z
  · have each : ∀ z ∈ G1, om κ v z * (10 * L) ≤ ∏ i ∈ I, ph (z * v i) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      have hz1 := (mem_filter.1 hz1).2
      refine le_trans ?_ (prod_low I z v)
      calc om κ v z * (10 * L) ≤ om κ v z * Real.exp (κ * L / 2) := by have := o0 z; gcongr
        _ = Real.exp (-κ * en univ z v + κ * L / 2) := by unfold om; rw [← Real.exp_add]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            have a1 : 15 * en I z v ≤ κ / 2 * en univ z v := by
              calc 15 * en I z v ≤ 15 * (en univ z v / L ^ 4) := by gcongr
                _ = 15 / L ^ 4 * en univ z v := by ring
                _ ≤ _ := by have := en_nonneg univ z v; gcongr
            have a2 : κ * L ≤ κ * en univ z v := by gcongr
            linarith
    calc L / 40 * W ≤ W / 10 * (10 * L) := by nlinarith
      _ ≤ (∑ z ∈ G1, om κ v z) * (10 * L) := by gcongr
      _ = ∑ z ∈ G1, om κ v z * (10 * L) := sum_mul _ _ _
      _ ≤ ∑ z ∈ G1, ∏ i ∈ I, ph (z * v i) := sum_le_sum each
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => pp z
  · push Not at c1
    have cS : 4 / 5 * W ≤ #S := by
      have : ∑ z ∈ S, om κ v z ≤ #S := by
        calc _ ≤ ∑ _z ∈ S, (1 : ℝ) := sum_le_sum fun z _ => o1 z
          _ = _ := by simp
      linarith
    have mS : ∀ z, z ∈ S ↔ en I z v ≤ en univ z v / L ^ 4 ∧ en univ z v ≤ L := by
      intro z; simp only [S, G, mem_filter, mem_univ, true_and, not_lt]
    have e00 : ∀ J : Finset (Fin n), en J (0 : ZMod q) v = 0 := by intro J; simp [en, dist]
    have eneg : ∀ (J : Finset (Fin n)) (z : ZMod q), en J (-z) v = en J z v := by
      intro J z; unfold en; exact sum_congr rfl fun i _ => by rw [neg_mul, dist_neg]
    have S0 : (0 : ZMod q) ∈ S := (mS 0).2 (by rw [e00, e00]; simp [L0.le])
    have Ssym : ∀ s ∈ S, -s ∈ S := by
      intro s hs; rw [mS] at hs ⊢; rw [eneg, eneg]; exact hs
    obtain ⟨j, hj⟩ : ∃ j, j = ⌊L⌋₊ := ⟨_, rfl⟩
    have j1 : (j : ℝ) ≤ L := hj ▸ Nat.floor_le L0.le
    have j2 : L < j + 1 := hj ▸ Nat.lt_floor_add_one L
    obtain ⟨s, hs, s0⟩ : ∃ s ∈ S, s ≠ 0 := by
      have : 1 < #S := by
        have : (1 : ℝ) < #S := by linarith
        exact_mod_cast this
      obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 this
      by_cases x0 : x = 0
      · exact ⟨y, hy, fun h => ne (x0.trans h.symm)⟩
      · exact ⟨x, hx, x0⟩
    have big := lay_energy (I := univ) (v := v) (M := L) (S := S) (fun s hs => ((mS s).1 hs).2)
    have small := lay_energy (I := I) (v := v) (M := L / L ^ 4) (S := S) (fun s hs => ((mS s).1 hs).1.trans (by have := ((mS s).1 hs).2; gcongr))
    have no : ∀ k < j, lay S (k + 1) ≠ lay S k := by
      intro k hk h
      have m := multiples spread s0 (M := L ^ 3) (fun t => (big k _ (lay_stuck h S0 hs t)).trans (by
        have : (k : ℝ) ≤ L := le_trans (by exact_mod_cast hk.le) j1
        calc (k : ℝ) ^ 2 * L ≤ L ^ 2 * L := by gcongr
          _ = _ := by ring))
      linarith
    have gr := lay_grow S0 Ssym no
    have gr' : (j : ℝ) * #S ≤ 3 * #(lay S j) := by exact_mod_cast gr
    have half : ∀ z ∈ lay S j, 1 / 2 ≤ ∏ i ∈ I, ph (z * v i) := by
      intro z hz
      refine le_trans ?_ (prod_low I z v)
      have h := small j z hz
      have : (j : ℝ) ^ 2 * (L / L ^ 4) ≤ 1 / L := by
        calc _ ≤ L ^ 2 * (L / L ^ 4) := by gcongr
          _ = _ := by field_simp
      have : 1 / L ≤ 1 / 100 := by gcongr
      have := Real.add_one_le_exp (-(15 * en I z v))
      linarith
    calc L / 40 * W ≤ 1 / 2 * (((L - 1) * (4 / 5 * W)) / 3) := by nlinarith
      _ ≤ 1 / 2 * ((j * #S) / 3) := by gcongr; linarith
      _ ≤ 1 / 2 * #(lay S j) := by linarith
      _ = ∑ _z ∈ lay S j, (1 / 2 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ z ∈ lay S j, ∏ i ∈ I, ph (z * v i) := sum_le_sum half
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => pp z

/-- Unused positions that would lower the return probability. -/
def badpos [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) : Finset (Fin n) :=
  univ.filter fun i => i ∉ I ∧ ret (insert i I) v < 13 / 16 * ret I v

theorem greedy [NeZero q] {κ L D A B : ℝ} (hκ : 0 < κ) (h1 : 15 / L ^ 4 ≤ κ / 2) (h2 : 10 * L ≤ Real.exp (κ * L / 2)) (h3 : 100 ≤ L)
    (h4 : 20 * L ^ 3 < D) {v : Fin n → ZMod q} (spread : ∀ P : ℕ, P.Prime → P ∣ q → D ≤ #{i | ¬ P ∣ (v i).val}) (W2 : 2 < WW κ v)
    (hA : 0 < A) (hT : Real.exp (-(2 * A)) < WW κ v / q) (hB : 0 < B) (hAB : ((⌈20 * A⌉₊ : ℕ) : ℝ) * L ^ 5 ≤ B) :
    ∃ I : Finset (Fin n), #I ≤ ⌈20 * A⌉₊ ∧ L / 40 * (WW κ v / q) ≤ ret I v ∧ (#(badpos I v) : ℝ) ≤ B := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have L0 : 0 < L := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈20 * A⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hAB ⊢
  have W0 : 0 < WW κ v := by linarith
  have cl : ∀ I : Finset (Fin n), ∀ s ≤ N, RR κ I v ≤ s * (WW κ v / B) → L / 40 * (WW κ v / q) ≤ ret I v := by
    intro I s hs h
    refine claim hκ h1 h2 h3 h4 spread W2 (h.trans ?_)
    rw [← mul_div_assoc, div_le_div_iff₀ hB (by positivity)]
    calc (s : ℝ) * WW κ v * L ^ 5 ≤ N * WW κ v * L ^ 5 := by gcongr
      _ = WW κ v * (N * L ^ 5) := by ring
      _ ≤ _ := by gcongr
  by_contra hc
  push Not at hc
  have run : ∀ s ≤ N, ∃ I : Finset (Fin n), #I = s ∧ RR κ I v ≤ s * (WW κ v / B) ∧ ret I v ≤ (13 / 16) ^ s := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨∅, rfl, by simp [RR, en], ?_⟩
      unfold ret; simp [ZMod.card, q0.ne']
    | succ s ih =>
      intro hs
      obtain ⟨I, cI, hR, hr⟩ := ih (by omega)
      have hb := hc I (by omega) (cl I s (by omega) hR)
      -- a cheap bad position
      let f : Fin n → ℝ := fun i => ∑ z : ZMod q, om κ v z * (dist (z * v i) ^ 2 / en univ z v)
      have tot : ∑ i ∈ badpos I v, f i ≤ ∑ _i ∈ badpos I v, WW κ v / B := by
        have a1 : ∑ i ∈ badpos I v, f i ≤ WW κ v := by
          calc _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun z _ =>
                mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (en_nonneg _ _ _))
            _ = ∑ z : ZMod q, om κ v z * (en univ z v / en univ z v) := by
                simp only [f]; rw [sum_comm]
                refine sum_congr rfl fun z _ => ?_
                rw [← mul_sum, ← sum_div]; rfl
            _ ≤ ∑ z : ZMod q, om κ v z * 1 := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (div_self_le_one _) (Real.exp_pos _).le
            _ = _ := by simp [WW]
        rw [sum_const, nsmul_eq_mul]
        calc _ ≤ WW κ v := a1
          _ = B * (WW κ v / B) := by field_simp
          _ ≤ _ := by gcongr
      obtain ⟨i, hi, fi⟩ := exists_le_of_sum_le (card_pos.1 (by
        have : (0 : ℝ) < #(badpos I v) := lt_trans hB hb
        exact_mod_cast this)) tot
      obtain ⟨-, i1, i2⟩ := mem_filter.1 hi
      refine ⟨insert i I, by rw [card_insert_of_notMem i1, cI], ?_, ?_⟩
      · have : RR κ (insert i I) v = f i + RR κ I v := by
          simp only [RR, f]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun z _ => ?_
          have : en (insert i I) z v = dist (z * v i) ^ 2 + en I z v := sum_insert i1
          rw [this, add_div, mul_add]
        rw [this]; push_cast; linarith
      · rw [pow_succ]; linarith
  obtain ⟨I, cI, hR, hr⟩ := run N le_rfl
  have c := cl I N le_rfl hR
  have T0 : 0 < WW κ v / q := by positivity
  have c' : WW κ v / q ≤ (13 / 16) ^ N := by nlinarith
  have e : ((13 : ℝ) / 16) ^ N ≤ Real.exp (-(2 * A)) := by
    have h := Real.add_one_le_exp (-(3 / 16 : ℝ))
    calc ((13 : ℝ) / 16) ^ N ≤ Real.exp (-(3 / 16)) ^ N := by gcongr; linarith
      _ = Real.exp (-(3 / 16) * N) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : 20 * A ≤ N := hN ▸ Nat.le_ceil _
          linarith
  linarith

/-- At every other position the random sums hit the entry often. -/
lemma good_hit [NeZero q] {I : Finset (Fin n)} {v : Fin n → ZMod q} {i : Fin n} (h1 : i ∉ I) (h2 : i ∉ badpos I v) : ret I v / 2 ≤ hit I v (v i) := by
  have : ¬ ret (insert i I) v < 13 / 16 * ret I v := fun h => h2 (mem_filter.2 ⟨mem_univ _, h1, h⟩)
  rw [ret_insert v h1] at this
  linarith

end SquaresAt
