module

public import Review.SymmTextBlocksProof.Space
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-! # Few linear spaces contain almost every member of a rank class -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix Module FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

theorem exact_card (n s : ℕ) (hsn : s ≤ n) (hs : 1 ≤ s) (hollow : Bool) :
    (family n s hollow true).card ≤ 2^(n + n*s) := by
  have h1 : ∀ U : Board s, lists U (n-s) ≤ 2^(s*(n-s)) := fun U => by
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp [← pow_mul]
  have h2 : (pivots s).card ≤ 2^(s*s) := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    simp [← pow_mul]
  have h3 : (family n s hollow true).card ≤ 2^n * (2^(s*s) * 2^(s*(n-s))) := by
    refine (pivot_sum n s hollow).trans (Nat.mul_le_mul (Nat.choose_le_two_pow n s) ?_)
    refine (sum_le_card_nsmul _ _ _ fun U _ => h1 U).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h2
  refine h3.trans (le_of_eq ?_)
  rw [← pow_add, ← pow_add]
  have e : s*s + s*(n-s) = s*n := by rw [← Nat.mul_add]; congr 1; omega
  rw [e, mul_comm]

theorem small_rank_card (n r : ℕ) (hollow : Bool) : (family n r hollow false).card ≤ 2^(2*n + n*r) := by
  have cov : family n r hollow false ⊆ (range (n+1)).biUnion fun s => if s ≤ r then family n s hollow true else ∅ := by
    intro X hX
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
    simp only [Bool.false_eq_true, ite_false] at h2
    refine mem_biUnion.2 ⟨(rational X).rank, mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
    · simpa using rank_le_card_height (rational X)
    · rw [if_pos h2]; exact mem_filter.2 ⟨mem_univ _, h1, by simp⟩
  refine (card_le_card cov).trans (card_biUnion_le.trans ?_)
  have each : ∀ s ∈ range (n+1), (if s ≤ r then family n s hollow true else ∅).card ≤ 2^(n + n*r) := by
    intro s hs
    have hsn := Nat.lt_succ_iff.1 (mem_range.1 hs)
    split
    · rename_i h
      rcases Nat.eq_zero_or_pos s with rfl | h0
      · exact (rank_zero_card n hollow).trans Nat.one_le_two_pow
      · refine (exact_card n s hsn h0 hollow).trans (Nat.pow_le_pow_right two_pos ?_)
        have := Nat.mul_le_mul_left n h; omega
    · simp
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [card_range, smul_eq_mul, show 2*n + n*r = n + (n + n*r) by ring, pow_add 2 n (n + n*r)]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)

/-- The choices of `(S, C)`: `C` is written as a board that vanishes outside the block. -/
def choices (n t : ℕ) (hollow : Bool) (r : ℝ) : Finset (Finset (Fin n) × Board n) :=
  univ.filter fun q => q.1.card = n - t/2 ∧ (∀ i j, q.2 i j = q.2 j i) ∧ (hollow = true → ∀ i, q.2 i i = false) ∧
    (∀ i j, ¬ (i ∈ q.1 ∧ j ∈ q.1) → q.2 i j = false) ∧
    (((rational q.2).submatrix (fun i : q.1 => i.1) (fun i : q.1 => i.1)).rank : ℝ) ≤ r

theorem cut_rank {n : ℕ} (S : Finset (Fin n)) (C : Board n) :
    (cut S C).rank ≤ ((rational C).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank := by
  have hS : S.card + (n - S.card) = n := by have := card_le_univ S; simp at this; omega
  let A : Matrix (Fin n) S ℚ := Matrix.of fun i s => if i = s.1 then 1 else 0
  have : cut S C = A * (rational C).submatrix (fun i : S => i.1) (fun i : S => i.1) * Aᵀ := by
    ext i j
    rw [cut_apply]
    simp only [Matrix.mul_apply, A, of_apply, transpose_apply, submatrix_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero]
    split
    · rename_i h
      rw [sum_eq_single (⟨j, h.2⟩ : S), if_pos rfl, sum_eq_single (⟨i, h.1⟩ : S), if_pos rfl]
      · intro b _ hb; rw [if_neg]; intro e; exact hb (Subtype.ext e.symm)
      · simp
      · intro b _ hb; rw [if_neg]; intro e; exact hb (Subtype.ext e.symm)
      · simp
    · rename_i h
      symm
      refine sum_eq_zero fun x _ => ?_
      split
      · rename_i hx
        refine sum_eq_zero fun y _ => ?_
        rw [if_neg]; intro e; exact h ⟨e ▸ y.2, hx ▸ x.2⟩
      · rfl
  rw [this]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem choices_card (n t : ℕ) (hollow : Bool) {r : ℝ} (r0 : 0 ≤ r) :
    ((choices n t hollow r).card : ℝ) ≤ (2:ℝ)^(r*n + 3*n) := by
  have sub : choices n t hollow r ⊆ (univ : Finset (Finset (Fin n))) ×ˢ family n ⌊r⌋₊ hollow false := by
    rintro ⟨S, C⟩ hq
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := mem_filter.1 hq
    refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ⟨h2, h3⟩, ?_⟩⟩
    simp only [Bool.false_eq_true, ite_false]
    refine Nat.le_floor (le_trans (Nat.cast_le.2 ?_) h5)
    have e : rational C = cut S C := by
      ext i j
      rw [cut_apply]
      split
      · rfl
      · rename_i h; have := h4 i j h; simp only at this; simp [rational, this]
    calc (rational C).rank = (cut S C).rank := by rw [← e]
      _ ≤ _ := cut_rank S C
  have h1 := card_le_card sub
  rw [card_product, card_univ, Fintype.card_finset, Fintype.card_fin] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ (small_rank_card n _ hollow))
  rw [← pow_add] at h2
  calc ((choices n t hollow r).card : ℝ) ≤ (2:ℝ)^((n + (2*n + n*⌊r⌋₊) : ℕ):ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast h2
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast
      have := Nat.floor_le r0
      have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith

theorem dim_near {n t h : ℕ} (hh : h = t/2) (htn : (t:ℝ) ≤ 4*n/5) (hn : 1 ≤ n) (δ ε : ℕ) (hδ : δ ≤ h) (hε : ε ≤ 1) :
    |((h*(n-h) + h.choose 2 + δ + ε : ℕ) : ℝ) - lead n t| ≤ 2*n := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have hle : h ≤ n := by
    have : (t:ℝ) ≤ n := by linarith
    have : t ≤ n := by exact_mod_cast this
    omega
  rw [lead_low t0 htn]
  push_cast
  rw [Nat.cast_sub hle, Nat.cast_choose_two]
  have a1 : (2*h:ℝ) ≤ t := by have : 2*h ≤ t := by omega
                              exact_mod_cast this
  have a2 : (t:ℝ) ≤ 2*h+1 := by have : t ≤ 2*h+1 := by omega
                                exact_mod_cast this
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have d0 : (0:ℝ) ≤ δ := Nat.cast_nonneg _
  have d1 : (δ:ℝ) ≤ h := by exact_mod_cast hδ
  have e0 : (0:ℝ) ≤ ε := Nat.cast_nonneg _
  have e1 : (ε:ℝ) ≤ 1 := by exact_mod_cast hε
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 a1), mul_nonneg h0 (sub_nonneg.2 a2)]

theorem in_container {n t : ℕ} {hollow : Bool} {r : ℝ} {X : Board n} (hg : Good X hollow)
    (hB : HasBlock X (n - t/2) r) : ∃ q ∈ choices n t hollow r, rational X ∈ container hollow q.1 q.2 := by
  obtain ⟨S, s1, s2⟩ := hB
  obtain ⟨sX, dX⟩ := hg
  let C : Board n := fun i j => if i ∈ S ∧ j ∈ S then X i j else false
  have eC : ∀ i ∈ S, ∀ j ∈ S, C i j = X i j := fun i hi j hj => if_pos ⟨hi, hj⟩
  refine ⟨(S, C), mem_filter.2 ⟨mem_univ _, s1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j; simp only [C, sX i j, and_comm]
  · intro hh i; simp only [C, dX hh i, ite_self]
  · intro i j hij; exact if_neg hij
  · have : (rational C).submatrix (fun i : S => i.1) (fun i : S => i.1) =
        (rational X).submatrix (fun i : S => i.1) (fun i : S => i.1) := by
      ext i j; simp only [submatrix_apply, rational, of_apply, eC i i.2 j j.2]
    simp only [this]; exact s2
  · refine ⟨fun i j => ?_, fun hh i => ?_, 1, fun i hi j hj => ?_⟩
    · simp only [rational, of_apply, sX i j]
    · simp [rational, dX hh i]
    · simp only [rational, of_apply, eC i hi j hj, one_mul]

/-- What a list of spaces does for one order `n` at tolerance `ε`. -/
def Covers (κ₀ κ₁ ε q : ℝ) (n : ℕ) : Prop := ∀ (t : ℕ) (hollow : Bool), κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n →
  ∃ 𝒲 : Finset (Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)), (𝒲.card : ℝ) ≤ (2:ℝ)^(ε*(n:ℝ)^2 + 3*n) ∧
    (∀ W ∈ 𝒲, (∀ Z ∈ W, (Z.rank : ℝ) ≤ t + ε*n) ∧ |(finrank ℚ W : ℝ) - lead n t| ≤ 2*n) ∧
    ∀ ex : Bool, (((family n t hollow ex).filter fun X => ∀ W ∈ 𝒲, rational X ∉ W).card : ℝ) ≤
      q * (family n t hollow ex).card

theorem covers (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Covers κ₀ κ₁ ε ((2:ℝ)^(-(c*(n:ℝ)^2))) n := by
  obtain ⟨c, c0, n₀, h⟩ := tolerance p Cf hFR h₀ h₁ ε ε0
  refine ⟨c, c0, max n₀ 1, fun n hn t hollow h1 h2 => ?_⟩
  obtain ⟨t2, tn, -⟩ := h n t hollow true ((le_max_left _ _).trans hn) h1 h2
  have n1 := (le_max_right _ _).trans hn
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have cd : ∀ S : Finset (Fin n), S.card = n - t/2 → S.card + t/2 = n := fun S e => by omega
  refine ⟨(choices n t hollow (ε*n)).image fun q => container hollow q.1 q.2, ?_, ?_, fun ex => ?_⟩
  · refine (Nat.cast_le.2 card_image_le).trans ((choices_card n t hollow (by positivity)).trans (le_of_eq ?_))
    congr 1; ring
  · intro W hW
    obtain ⟨⟨S, C⟩, hq, rfl⟩ := mem_image.1 hW
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := mem_filter.1 hq
    simp only at a1 a2 a3 a4 a5
    refine ⟨fun Z hZ => ?_, ?_⟩
    · have r1 := container_rank hollow (cd S a1) C hZ
      have r2 : (Z.rank : ℝ) ≤ 2*((t/2 : ℕ):ℝ) + ((rational C).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank := by
        exact_mod_cast r1
      have r3 : 2*((t/2 : ℕ):ℝ) ≤ t := by have : 2*(t/2) ≤ t := by omega
                                          exact_mod_cast this
      linarith
    · rw [container_dim hollow (cd S a1) C a2 a3, a1]
      exact dim_near rfl (h2.trans (by nlinarith)) n1 _ _ (by split <;> omega) (by split <;> omega)
  · obtain ⟨-, -, key⟩ := h n t hollow ex ((le_max_left _ _).trans hn) h1 h2
    refine (Nat.cast_le.2 (card_le_card fun X hX => ?_)).trans key
    obtain ⟨b1, b2⟩ := mem_filter.1 hX
    refine mem_filter.2 ⟨b1, fun ⟨S, s1, s2⟩ => ?_⟩
    obtain ⟨q, q1, q2⟩ := in_container (mem_filter.1 b1).2.1 ⟨S, s1, s2⟩
    exact b2 _ (mem_image.2 ⟨q, q1, rfl⟩) q2

theorem rest {α : Type} (F : Finset α) (P Q : α → Prop) (h : ∀ x, ¬ P x → Q x) {δ : ℝ}
    (hQ : ((F.filter Q).card : ℝ) ≤ δ * F.card) : (1-δ) * F.card ≤ (F.filter P).card := by
  have h1 := card_filter_add_card_filter_not (s := F) P
  have h2 : (F.filter fun x => ¬ P x).card ≤ (F.filter Q).card := card_le_card fun x hx => by
    obtain ⟨a, b⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨a, h x b⟩
  have h3 : ((F.filter P).card : ℝ) + (F.filter fun x => ¬ P x).card = F.card := by exact_mod_cast h1
  have h4 : ((F.filter fun x => ¬ P x).card : ℝ) ≤ (F.filter Q).card := by exact_mod_cast h2
  linarith

/-- A tolerance that decreases slowly. -/
theorem slowly (P : ℝ → ℕ → Prop) (h1 : ∀ n, P 1 n) (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P ε n) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧ ∀ n, 0 < δ n ∧ P (δ n) n := by
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun k => P (1/((k:ℝ)+1)) n) n
  refine ⟨fun n => 1/((k n:ℝ)+1), ?_, fun n => ⟨by positivity, ?_⟩⟩
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_atTop.2 fun K => ?_)
    obtain ⟨N, hN⟩ := h (1/((K:ℝ)+1)) (by positivity)
    exact Filter.eventually_atTop.2 ⟨max N K, fun n hn =>
      Nat.le_findGreatest ((le_max_right _ _).trans hn) (hN n ((le_max_left _ _).trans hn))⟩
  · exact Nat.findGreatest_spec (P := fun k => P (1/((k:ℝ)+1)) n) (Nat.zero_le n) (by simpa using h1 n)

/-- The final sentence of the container paragraph. -/
theorem almost_all (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧ ∀ n, 0 < δ n ∧ ∀ (t : ℕ) (hollow : Bool), κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n →
      ∃ 𝒲 : Finset (Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)), (𝒲.card : ℝ) ≤ (2:ℝ)^(δ n*(n:ℝ)^2) ∧
        (∀ W ∈ 𝒲, (∀ Z ∈ W, (Z.rank : ℝ) ≤ t + δ n*n) ∧ |(finrank ℚ W : ℝ) - lead n t| ≤ 2*n) ∧
        ∀ ex : Bool, (((family n t hollow ex).filter fun X => ∀ W ∈ 𝒲, rational X ∉ W).card : ℝ) ≤
          δ n * (family n t hollow ex).card := by
  refine slowly (fun δ n => ∀ (t : ℕ) (hollow : Bool), κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n →
      ∃ 𝒲 : Finset (Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)), (𝒲.card : ℝ) ≤ (2:ℝ)^(δ*(n:ℝ)^2) ∧
        (∀ W ∈ 𝒲, (∀ Z ∈ W, (Z.rank : ℝ) ≤ t + δ*n) ∧ |(finrank ℚ W : ℝ) - lead n t| ≤ 2*n) ∧
        ∀ ex : Bool, (((family n t hollow ex).filter fun X => ∀ W ∈ 𝒲, rational X ∉ W).card : ℝ) ≤
          δ * (family n t hollow ex).card) ?_ ?_
  · intro n t hollow _ _
    refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity, by simp, fun ex => ?_⟩
    rw [one_mul]; exact Nat.cast_le.2 (card_le_card (filter_subset _ _))
  · intro ε ε0
    obtain ⟨c, c0, n₀, h⟩ := covers p Cf hFR h₀ h₁ (ε/2) (by positivity)
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (6/ε)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (Real.logb 2 (1/ε)/c)
    refine ⟨max n₀ (max n₁ (max n₂ 1)), fun n hn t hollow h1 h2 => ?_⟩
    simp only [max_le_iff] at hn
    obtain ⟨g0, g1, g2, g3⟩ := hn
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast g3
    obtain ⟨𝒲, w1, w2, w3⟩ := h n g0 t hollow h1 h2
    refine ⟨𝒲, w1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_), fun W hW => ⟨fun Z hZ => ((w2 W hW).1 Z hZ).trans ?_, (w2 W hW).2⟩,
      fun ex => (w3 ex).trans ?_⟩
    · have : 6/ε ≤ n := hn₁.trans (by exact_mod_cast g1)
      rw [div_le_iff₀' ε0] at this
      nlinarith
    · nlinarith
    · gcongr
      have : Real.logb 2 (1/ε)/c ≤ n := hn₂.trans (by exact_mod_cast g2)
      rw [div_le_iff₀' c0] at this
      calc (2:ℝ)^(-(c*(n:ℝ)^2)) ≤ (2:ℝ)^(-Real.logb 2 (1/ε)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [mul_nonneg c0.le (mul_nonneg (by linarith : (0:ℝ) ≤ n) (sub_nonneg.2 n1))])
        _ = ε := by rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) ε0]

end FiniteMath.SymmText
