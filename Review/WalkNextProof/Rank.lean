module

public import Review.WalkNextProof.Strong

@[expose] public section

/-!
# Rank one, and the largest fair mass

In rank one with equal parity vectors the comparison leaves no room for a lazy word that
uses the basis column. Then this column has the same sign at every hit, and the comparison
for the other columns shows that they vanish.

By induction a score of at least c forces the largest possible fair mass.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Matrix
open scoped Classical
open LazyWalk LazyWalk.Exact
open WalkExtra (unit unit_sq unit_ne)

variable {I N : Type} [Fintype I] {p : ℝ}

theorem lazyMass_odds (hle : p ≤ 1/32) (A : Matrix N I ℚ) :
    lazyMass p A = (1 - 2*p)^Fintype.card I * oddsW (fun _ => ratio p) A.col := by
  have h := lazyMassv_odds (p := fun _ => p) (fun _ => hle) A
  rw [prod_const, card_univ] at h
  rw [← h, lazyMass, lazyMassv]
  refine sum_congr rfl fun y _ => ?_
  have h2 := solves_cast A 0 fun i => jump (y i)
  simp only [Pi.zero_apply, Rat.cast_zero] at h2
  have h2 : Solves A 0 (fun i => (jump (y i) : ℝ)) ↔ _ := h2
  simp only [h2]

theorem stay_ratio (hle : p ≤ 1/32) : (1 - 2*p) * (1 + 2 * ratio p) = 1 := by
  rw [mul_add, mul_one, mul_left_comm, ratio_mul hle]; ring

/-- Half the difference of two sign words is a lazy word. -/
theorem half_difference (x y : Bit) : ∃ t : Step, sign x - sign y = 2 * jump t ∧
    (x ≠ y → t ≠ none) := by
  have : ∀ x y : Bit, ∃ t : Step, sign x - sign y = 2 * jump t ∧ (x ≠ y → t ≠ none) := by decide
  exact this x y

theorem count_le {X Y : Type} [Fintype X] [Fintype Y] {P : X → Prop} {Q : Y → Prop} (g : X → Y)
    (hg : ∀ x, P x → Q (g x)) (hi : ∀ x x', P x → P x' → g x = g x' → x = x') :
    (∑ x, if P x then (1:ℝ) else 0) ≤ ∑ y, if Q y then (1:ℝ) else 0 := by
  rw [sum_boole, sum_boole]
  exact_mod_cast card_le_card_of_injOn g
    (fun x hx => mem_filter.mpr ⟨mem_univ _, hg x (mem_filter.mp hx).2⟩)
    fun x hx x' hx' h => hi x x' (mem_filter.mp hx).2 (mem_filter.mp hx').2 h

theorem rank_one_equal [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℚ)
    {r n : ℕ} (a : I → Fin A.rank → ℤ) (e : Split I A.rank r n) (D : Fin n → Fin r → Bit)
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (hD : ∀ i, bitSum (middle e (residue 2 ∘ a)) (D i) = right e (residue 2 ∘ a) i)
    (hk : A.rank = 1) (hr : r = parityRank a e) (hm : 0 < signMass A b)
    (hrev : mergeAlpha p / (1 - 2*p) * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A b) :
    ∃ i₀, ∀ i, i ≠ i₀ → A.col i = 0 := by
  have hq : 0 < 1 - 2*p := by linarith
  have ha := mergeAlpha_pos p
  have hv0 := ratio_pos hp hle
  have hv1 := ratio_le hle
  have hstay := stay_ratio hle
  let v := ratio p
  obtain ⟨S, hS, _, hvis⟩ := fair_visible A a e hrel hE hF D hD
  have hcard : Fintype.card I = A.rank + r + n := by
    rw [← Fintype.card_congr e]; simp [add_assoc]
  have hS1 : Sᶜ.card = 1 := by rw [card_compl]; omega
  obtain ⟨i₀, hi₀⟩ := card_eq_one.mp hS1
  have hmem (i : I) : i ∈ S ↔ i ≠ i₀ := by
    rw [← not_iff_not, not_not, ← mem_compl, hi₀, mem_singleton]
  let u : I → ℝ := fun i => if i ∈ S then v else 0
  have hu0 (i) : 0 ≤ u i := by simp only [u]; split; exacts [hv0.le, le_rfl]
  have hu1 (i) : u i ≤ 1/30 := by simp only [u]; split; exacts [hv1, by norm_num]
  have huv (i) : u i ≤ v := by simp only [u]; split; exacts [le_rfl, hv0.le]
  have h1 := hvis b u hu0 hu1
  have hprod : ∏ i ∈ S, (1 + 2 * u i) = (1 + 2*v)^S.card := by
    rw [prod_congr rfl fun i hi => by rw [show u i = v from ite_eq_left hi], prod_const]
  have hSc : S.card + 1 = Fintype.card I := by omega
  rw [hprod, hk, pow_one] at h1
  -- the return mass is at most the walk without the basis column
  have hW : oddsW (fun _ => v) A.col ≤ 2 * signMass A b * (1 + 2*v)^S.card := by
    rw [lazyMass_odds hle, hk, pow_one, ← hSc, pow_succ] at hrev
    have h2 : (1 - 2*p)^S.card * (1 + 2*v)^S.card = 1 := by
      rw [← mul_pow, hstay, one_pow]
    have h3 : mergeAlpha p * ((1 - 2*p)^S.card * oddsW (fun _ => v) A.col) ≤
        mergeAlpha p * (2 * signMass A b) := by
      refine le_trans (le_of_eq ?_) (hrev.trans (le_of_eq (by ring)))
      change _ = mergeAlpha p / (1 - 2*p) * ((1 - 2*p)^S.card * (1 - 2*p) * oddsW (fun _ => v) A.col)
      field_simp
    have h4 := le_of_mul_le_mul_left h3 ha
    calc
      _ = ((1 - 2*p)^S.card * (1 + 2*v)^S.card) * oddsW (fun _ => v) A.col := by rw [h2, one_mul]
      _ = (1 + 2*v)^S.card * ((1 - 2*p)^S.card * oddsW (fun _ => v) A.col) := by ring
      _ ≤ (1 + 2*v)^S.card * (2 * signMass A b) :=
        mul_le_mul_of_nonneg_left h4 (by have := hv0; positivity)
      _ = _ := by ring
  have hterm (y : I → Step) : (∏ i, odd (u i) (y i)) * (if stepSum A.col y = 0 then 1 else 0) ≤
      (∏ i, odd v (y i)) * (if stepSum A.col y = 0 then (1:ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_right ?_ (by split <;> norm_num)
    refine prod_le_prod₀ (fun i _ => odd_nonneg (hu0 i) _) fun i _ => ?_
    cases y i
    · exact le_rfl
    · exact huv i
  have hzero : ∀ y : I → Step, stepSum A.col y = 0 → y i₀ = none := by
    intro y hy
    by_contra hne
    have hlt : oddsW u A.col < oddsW (fun _ => v) A.col := by
      refine sum_lt_sum (fun y _ => by convert hterm y) ⟨y, mem_univ y, ?_⟩
      rw [ite_eq_left hy, mul_one, mul_one]
      have hz : ∏ i, odd (u i) (y i) = 0 := by
        refine prod_eq_zero (mem_univ i₀) ?_
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hx]
        exact ite_eq_right fun h => (hmem i₀).mp h rfl
      rw [hz]
      refine prod_pos fun i _ => ?_
      cases y i
      · exact one_pos
      · exact hv0
    linarith
  have hhits : ∀ x x' : I → Bit, A.mulVec (fun i => (sign (x i) : ℚ)) = b →
      A.mulVec (fun i => (sign (x' i) : ℚ)) = b → x i₀ = x' i₀ := by
    intro x x' hx hx'
    by_contra hne
    choose t ht ht' using fun i => half_difference (x i) (x' i)
    refine ht' i₀ hne (hzero t ?_)
    rw [stepSum_col]
    have h2 : (2:ℚ) • A.mulVec (fun i => (jump (t i) : ℚ)) = 0 := by
      rw [← Matrix.mulVec_smul]
      have : (2:ℚ) • (fun i => (jump (t i) : ℚ)) =
          (fun i => (sign (x i) : ℚ)) - fun i => (sign (x' i) : ℚ) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        exact_mod_cast (ht i).symm
      rw [this, Matrix.mulVec_sub, hx, hx', sub_self]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨i₀, ?_⟩
  by_contra! hcol
  obtain ⟨j, hj, hjc⟩ := hcol
  -- compare the matrix of the other columns
  let ι : {i // i ≠ i₀} → I := Subtype.val
  let A₁ : Matrix N {i // i ≠ i₀} ℚ := A.submatrix id ι
  have hw : ∃ w : I → Bit, A.mulVec (fun i => (sign (w i) : ℚ)) = b := by
    by_contra! hn
    simp [signMass, hn] at hm
  obtain ⟨w, hw⟩ := hw
  let b₁ : N → ℚ := b - (sign (w i₀) : ℚ) • A.col i₀
  have hsplit (x : I → ℚ) : A.mulVec x = x i₀ • A.col i₀ + A₁.mulVec (fun i => x i.1) := by
    funext l
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, A₁, Matrix.submatrix_apply, id_eq, ι]
    rw [← add_sum_erase univ _ (mem_univ i₀), mul_comm (x i₀)]
    congr 1
    refine (sum_subtype (univ.erase i₀) (fun i => ?_) fun i => A l i * x i)
    simp
  have hcnt : 2 * signMass A b ≤ signMass A₁ b₁ := by
    have hc1 : Fintype.card I = Fintype.card {i // i ≠ i₀} + 1 := by
      have := Fintype.card_subtype_compl fun i => i = i₀
      rw [Fintype.card_subtype_eq] at this
      have h0 : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₀⟩
      have : Fintype.card {i // i ≠ i₀} = Fintype.card I - 1 := this
      omega
    rw [signMass, signMass, hc1, pow_succ, ← mul_div_assoc, mul_comm (2:ℝ), 
      mul_div_mul_right _ _ two_ne_zero]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_of_le_of_eq (count_le (P := fun x : I → Bit => A.mulVec (fun i => (sign (x i) : ℚ)) = b)
      (Q := fun x : {i // i ≠ i₀} → Bit => A₁.mulVec (fun i => (sign (x i) : ℚ)) = b₁)
      (fun x i => x i.1) (fun x hx => ?_) (fun x x' hx hx' h => ?_))
      (sum_congr (by ext; simp) fun _ _ => rfl)
    · have h2 := hsplit fun i => (sign (x i) : ℚ)
      rw [hx, hhits x w hx hw] at h2
      simp only [b₁]
      rw [h2, add_sub_cancel_left]
    · funext i
      by_cases hi : i = i₀
      · rw [hi]; exact hhits x x' hx hx'
      · exact congrFun h ⟨i, hi⟩
  have hr1 : 1 ≤ A₁.rank := by
    by_contra! h
    have hz := mulVec_of_rank_zero (A := A₁) (by omega) (Pi.single ⟨j, hj⟩ 1)
    rw [Matrix.mulVec_single_one] at hz
    exact hjc hz
  have hcmp := comparison hp.le hle A₁ b₁
  have hbase : 1 ≤ 2 * (1 - 4*p + 6*p^2) := by nlinarith
  have hbase2 : 1 < 2 * (1 - 4*p + 6*p^2) := by nlinarith
  have hpow := pow_le_pow_right₀ hbase hr1
  rw [pow_one] at hpow
  have hc1 : Fintype.card {i // i ≠ i₀} = S.card := by
    have := Fintype.card_subtype_compl fun i => i = i₀
    rw [Fintype.card_subtype_eq] at this
    have : Fintype.card {i // i ≠ i₀} = Fintype.card I - 1 := this
    omega
  have hL : lazyMass p A₁ ≤ 2 * signMass A b := by
    rw [lazyMass_odds hle, hc1]
    have h2 : oddsW (fun _ : {i // i ≠ i₀} => ratio p) A₁.col ≤ oddsW (fun _ => v) A.col :=
      oddsW_inj (u := fun _ => v) (fun _ => hv0.le) A.col Subtype.val_injective
    have h3 : (1 - 2*p)^S.card * (1 + 2*v)^S.card = 1 := by
      rw [← mul_pow, hstay, one_pow]
    calc
      _ ≤ (1 - 2*p)^S.card * (2 * signMass A b * (1 + 2*v)^S.card) :=
        mul_le_mul_of_nonneg_left (h2.trans hW) (by positivity)
      _ = 2 * signMass A b * ((1 - 2*p)^S.card * (1 + 2*v)^S.card) := by ring
      _ = _ := by rw [h3, mul_one]
  have h5 : 0 < signMass A₁ b₁ := lt_of_lt_of_le (by positivity) hcnt
  have h6 := mul_le_mul_of_nonneg_right hpow h5.le
  have h7 := mul_lt_mul_of_pos_right hbase2 h5
  linarith

/-- A score of at least c gives a pair with correlation above 1/4, unless at most one
column is nonzero. -/
theorem strong_pair [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℚ)
    (hk : 0 < A.rank) (hm : 0 < signMass A b)
    (hrev : mergeAlpha p / (1 - 2*p) * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A b) :
    (∃! i, A.col i ≠ 0) ∨ ∃ i j, i ≠ j ∧ 1/4 < |condPair A b i j| := by
  by_cases hsmall : ∃ i j, i ≠ j ∧ 1/4 < |condPair A b i j|
  · exact .inr hsmall
  push Not at hsmall
  obtain ⟨a, r, n, e, D, hrel, hr, hE, hF, hD, _⟩ := relative_blocks A
  obtain ⟨h1, h2⟩ := main_cases hp hle A b a e D hrel hr hE hF hD hk hm hrev hsmall
  obtain ⟨i₀, hi₀⟩ := rank_one_equal hp hle A b a e D hrel hE hF hD h1 h2 hm hrev
  refine .inl ⟨i₀, ?_, fun i hi => ?_⟩
  · intro h0
    have : A = 0 := by
      ext j i
      by_cases hi : i = i₀
      · rw [hi]; exact congrFun h0 j
      · exact congrFun (hi₀ i hi) j
    rw [this, Matrix.rank_zero] at hk
    exact lt_irrefl _ hk
  · by_contra hne
    exact hi (hi₀ i hne)

/-- One nonzero column and a hit: the sign on this column is fixed. -/
theorem single_full [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ) (h : ∃! i, A.col i ≠ 0)
    (hm : 0 < signMass A b) : 2^A.rank * signMass A b = 1 := by
  obtain ⟨i₀, hi₀, huniq⟩ := h
  rw [← fairMass_cast] at hm ⊢
  obtain ⟨w, hw⟩ := hit_of_pos hm
  have hsum (x : I → ℝ) (j : N) : ∑ i, (A j i : ℝ) * x i = A j i₀ * x i₀ := by
    refine sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (mem_univ _) h)
    have : A.col i = 0 := by
      by_contra hne
      exact hi (huniq i hne)
    have : A j i = 0 := congrFun this j
    rw [this, Rat.cast_zero, zero_mul]
  obtain ⟨j₀, hj₀⟩ : ∃ j, A j i₀ ≠ 0 := by
    by_contra! h
    exact hi₀ (funext h)
  have hcast : (A j₀ i₀ : ℝ) ≠ 0 := by exact_mod_cast hj₀
  obtain ⟨s, hs⟩ : ∃ s : Bool, signs w i₀ = unit s := by
    have h : ∀ b : Bit, sign b = 1 ∨ sign b = -1 := by decide
    rcases h (w i₀) with h | h
    · exact ⟨true, by simp [signs, h, unit]⟩
    · exact ⟨false, by simp [signs, h, unit]⟩
  let f : I → Option {i // i ≠ i₀} := fun i => if h : i = i₀ then none else some ⟨i, h⟩
  have hf : Fills f := fun c => ⟨c.1, by simp [f, c.2]⟩
  refine fair_blocks (f := f) (e := fun _ => s) hf fun x => ?_
  have h1 : Solves A (fun j => (b j : ℝ)) x ↔ x i₀ = unit s := by
    constructor
    · intro hx
      have h2 := (hx j₀).trans (hw j₀).symm
      rw [hsum, hsum] at h2
      rw [← hs]; exact mul_left_cancel₀ hcast h2
    · intro hx j
      rw [← hw j, hsum, hsum, hx, hs]
  rw [h1]
  constructor
  · intro hx
    refine ⟨fun i hi => ?_, fun i j hij hi => ?_⟩
    · have : i = i₀ := by by_contra h; simp [f, h] at hi
      rw [this]; exact hx
    · have hi' : i ≠ i₀ := fun h => hi (by simp [f, h])
      have hj' : j ≠ i₀ := fun h => hi (by rw [hij]; simp [f, h])
      simp only [f, hi', hj', dite_false, Option.some.injEq, Subtype.mk.injEq] at hij
      rw [hij]
  · intro hx
    exact hx.1 i₀ (by simp [f])

theorem alpha_gap (hp : 0 < p) (hle : p ≤ 1/32) :
    1 < 5/4 * mergeAlpha p * (mergeAlpha p / (1 - 2*p)) := by
  have hq : 0 < 1 - 2*p := by linarith
  rw [← mul_div_assoc, lt_div_iff₀ hq]
  have h4 : 1 - 4*p ≤ mergeAlpha p := by unfold mergeAlpha; nlinarith
  have h5 : (1 - 4*p)^2 ≤ mergeAlpha p^2 := pow_le_pow_left₀ (by linarith) h4 2
  nlinarith

theorem full_of_score [Fintype N] (hp : 0 < p) (hle : p ≤ 1/32) (b : N → ℚ) (n : ℕ) :
    ∀ {I : Type} [Fintype I] (A : Matrix N I ℚ), Fintype.card I = n → 0 < signMass A b →
    mergeAlpha p / (1 - 2*p) * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A b →
      2^A.rank * signMass A b = 1 := by
  have hq : 0 < 1 - 2*p := by linarith
  have ha := mergeAlpha_pos p
  have hc : 0 < mergeAlpha p / (1 - 2*p) := div_pos ha hq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I _ A hn hm hrev
    rcases Nat.eq_zero_or_pos A.rank with hz | hk
    · obtain ⟨x, hx⟩ := Merge.hits_range hm
      have hb : b = 0 := by rw [← hx, Matrix.mulVecLin_apply, mulVec_of_rank_zero hz]
      rw [hz, pow_zero, one_mul, signMass]
      simp only [mulVec_of_rank_zero hz, hb, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_fun]
      have : Fintype.card Bit = 2 := ZMod.card 2
      rw [this]; push_cast
      exact div_self (by positivity)
    rcases strong_pair hp hle A b hk hm hrev with h | ⟨i, j, hij, hcorr⟩
    · exact single_full A b h hm
    obtain ⟨R, _, q, hi, hj⟩ := Merge.order_exists hij
    let c := condPair A b (q none) (q (some none))
    have hcc : 1/4 < |c| := by simp only [c]; rw [hi, hj]; exact hcorr
    obtain ⟨same, hs⟩ : ∃ same : Bool, (if same then (1 : ℝ) else -1) * c = |c| := by
      rcases le_total 0 c with h | h
      · exact ⟨true, by simp [abs_of_nonneg h]⟩
      · exact ⟨false, by simp [abs_of_nonpos h]⟩
    let B := Merge.combine A q (Merge.direction same)
    have hB : 5/4 * signMass A b < signMass B b := by
      have h2 := Merge.signMass_condPair A q same b hm
      rw [show (if same then (1 : ℝ) else -1) * condPair A b (q none) (q (some none)) = |c|
        from hs] at h2
      rw [show signMass B b = _ from h2]
      exact mul_lt_mul_of_pos_right (by linarith) hm
    have hmB : 0 < signMass B b := lt_trans (by positivity) hB
    have hlazy : mergeAlpha p * lazyMass p B ≤ lazyMass p A :=
      Merge.lazy_combine hp.le (by linarith) A q same
    have hcard := Merge.card_formula q
    have h3 := (mul_le_mul_of_nonneg_left hlazy hc.le).trans hrev
    rcases Merge.rank_cases A q (Merge.direction same) with hr | hr
    · exfalso
      change B.rank = A.rank at hr
      have hcmp : (2 * mergeAlpha p)^B.rank * signMass B b ≤ lazyMass p B :=
        comparison hp.le hle B b
      rw [hr] at hcmp
      have hP : 0 < (2 * mergeAlpha p)^A.rank := by positivity
      have h4 := (mul_le_mul_of_nonneg_left hcmp (mul_pos hc ha).le).trans
        (le_of_eq_of_le (mul_assoc _ _ _) h3)
      have h5 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hB hP) (mul_pos hc ha)
      have h6 := mul_lt_mul_of_pos_right (alpha_gap hp hle) (mul_pos hP hm)
      linarith
    · change A.rank = B.rank + 1 at hr
      have hd : signMass B b = 2 * signMass A b :=
        Merge.double_of_drop A q same b (by change B.rank < A.rank; omega) hmB
      have h4 := ih (Fintype.card (Option R)) (by omega) B rfl hmB (by
        rw [hr, pow_succ] at h3
        refine le_of_mul_le_mul_left ?_ ha
        rw [hd]
        linarith)
      rw [hr, pow_succ, ← h4, hd]
      ring

end FiniteMath.WalkNext
