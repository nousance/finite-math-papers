module

public import Review.CubeSectionRateProof.Reduce
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
/-! # Every dense system has a normal form with few controls -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- Inputs together with new variables. -/
def Ext (ι T : Type) : Type := ι ⊕ T

instance {ι T : Type} [Fintype ι] [Fintype T] : Fintype (Ext ι T) := inferInstanceAs (Fintype (ι ⊕ T))

lemma card_ext {ι T : Type} [Fintype ι] [Fintype T] :
    Fintype.card (Ext ι T) = Fintype.card ι + Fintype.card T := Fintype.card_sum

/-- Keep the values of the forms in `T` in new variables. -/
theorem keep_values {ι J : Type} [Fintype ι] [Fintype J] (a : J → ι → ℚ) (b : J → ℚ)
    (T : Finset J) (c : J → J → ℚ) :
    ∃ (a' : J → Ext ι T → ℚ) (b' : J → ℚ) (W : Ext ι T → Fin #T → ℚ) (W₀ : Fin #T → ℚ),
      #((univ : Finset (Finset (Ext ι T))).filter fun X =>
        (∀ j, pass a' b' j X) ∧ W₀ + ∑ i ∈ X, W i = 0) = #(sols a b) ∧
      ∀ j, #(supp a' j) ≤ #(univ.filter fun i => a j i ≠ ∑ t ∈ T, c j t * a t i) + #T := by
  let eT : Fin #T ≃ T := T.equivFin.symm
  let a' : J → Ext ι T → ℚ := fun j => Sum.elim (fun i => a j i - ∑ t ∈ T, c j t * a t i) fun t => c j t
  let b' : J → ℚ := fun j => b j - ∑ t ∈ T, c j t * b t
  let W : Ext ι T → Fin #T → ℚ := Sum.elim (fun i p => a (eT p) i) fun t p => if eT p = t then -1 else 0
  let W₀ : Fin #T → ℚ := fun p => b (eT p)
  refine ⟨a', b', W, W₀, ?_, ?_⟩
  · let g : ι ↪ Ext ι T := ⟨Sum.inl, Sum.inl_injective⟩
    let g' : T ↪ Ext ι T := ⟨Sum.inr, Sum.inr_injective⟩
    have hg' : (univ : Finset T).map g' = ((univ : Finset ι).map g)ᶜ := by
      ext z
      rw [mem_compl]
      rcases (z : ι ⊕ T) with z | z
      · refine iff_of_false ?_ (fun h => h (mem_map_of_mem g (mem_univ z)))
        intro h
        obtain ⟨q, _, hq⟩ := mem_map.mp h
        exact Sum.inr_ne_inl hq
      · refine iff_of_true (mem_map_of_mem g' (mem_univ z)) ?_
        intro h
        obtain ⟨q, _, hq⟩ := mem_map.mp h
        exact Sum.inl_ne_inr hq
    have hdis : ∀ (x : Finset ι) (y : Finset T), Disjoint (x.map g) (y.map g') := by
      intro x y
      rw [disjoint_left]
      rintro z hz hz'
      obtain ⟨p, _, rfl⟩ := mem_map.mp hz
      obtain ⟨q, _, hq⟩ := mem_map.mp hz'
      exact Sum.inr_ne_inl hq
    rw [card_filter, sum_split_emb g g' rfl hg', sols, card_filter]
    refine sum_congr rfl fun x _ => ?_
    let v : J → ℚ := fun j => b j + ∑ i ∈ x, a j i
    have hvec : ∀ y : Finset T, W₀ + ∑ i ∈ x.map g ∪ y.map g', W i = 0 ↔
        ∀ t : T, v t = if t ∈ y then 1 else 0 := by
      intro y
      rw [sum_union (hdis x y), sum_map, sum_map, funext_iff, ← eT.forall_congr_right]
      refine forall_congr' fun p => ?_
      simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
      have h1 : ∑ t ∈ y, W (g' t) p = - if eT p ∈ y then 1 else 0 := by
        change ∑ t ∈ y, (if eT p = t then (-1:ℚ) else 0) = _
        rw [sum_ite_eq]
        split_ifs <;> simp
      rw [h1]
      change b (eT p) + (∑ i ∈ x, a (eT p) i + _) = 0 ↔ b (eT p) + ∑ i ∈ x, a (eT p) i = _
      constructor <;> intro h <;> linarith
    have hpass : ∀ y : Finset T, (∀ t : T, v t = if t ∈ y then 1 else 0) → ∀ j,
        (pass a' b' j (x.map g ∪ y.map g') ↔ (v j = 0 ∨ v j = 1)) := by
      intro y hy j
      have h1 : b' j + ∑ i ∈ x.map g ∪ y.map g', a' j i = v j := by
        rw [sum_union (hdis x y), sum_map, sum_map]
        change b j - ∑ t ∈ T, c j t * b t + (∑ i ∈ x, (a j i - ∑ t ∈ T, c j t * a t i) +
          ∑ t ∈ y, c j t) = b j + ∑ i ∈ x, a j i
        have h2 : ∑ t ∈ y, c j t = ∑ t ∈ T, c j t * v t := by
          rw [← sum_coe_sort T]
          simp_rw [hy]
          rw [← sum_subset (subset_univ y) (fun t _ ht => by simp [ht])]
          exact sum_congr rfl fun t ht => by simp [ht]
        have h3 : ∑ i ∈ x, ∑ t ∈ T, c j t * a t i = ∑ t ∈ T, c j t * ∑ i ∈ x, a t i := by
          rw [sum_comm]; exact sum_congr rfl fun t _ => by rw [mul_sum]
        have h4 : ∑ t ∈ T, c j t * v t = ∑ t ∈ T, c j t * b t + ∑ t ∈ T, c j t * ∑ i ∈ x, a t i := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by simp only [v]; ring
        rw [sum_sub_distrib, h2, h3, h4]; ring
      unfold pass
      rw [h1]
    by_cases hx : ∀ j, v j = 0 ∨ v j = 1
    · rw [ite_eq_left (show ∀ j, b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1 from hx)]
      have hy₀ : ∀ t : T, v t = if t ∈ univ.filter (fun t : T => v t = 1) then 1 else 0 := by
        intro t
        rcases hx t with h | h <;> simp [h]
      rw [Finset.sum_eq_single (univ.filter fun t : T => v t = 1)]
      · rw [ite_eq_left ⟨fun j => (hpass _ hy₀ j).mpr (hx j), (hvec _).mpr hy₀⟩]
      · intro y _ hy
        rw [ite_eq_right]
        rintro ⟨_, h⟩
        apply hy
        have h2 := (hvec y).mp h
        ext t
        have h3 := h2 t
        by_cases ht : t ∈ y <;> simp [ht] at h3 ⊢ <;> simp [h3]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right (show ¬ ∀ j, b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1 from hx)]
      refine sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      have h3 := (hvec y).mp h2
      exact hx fun j => (hpass y h3 j).mp (h1 j)
  · intro j
    have h1 : supp a' j ⊆ ((univ.filter fun i => a j i ≠ ∑ t ∈ T, c j t * a t i).image Sum.inl) ∪
        (univ : Finset T).image Sum.inr := by
      intro z hz
      have hz' := (mem_filter.mp hz).2
      rcases (z : ι ⊕ T) with z | z
      · refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, fun h => hz' ?_⟩))
        change a j z - _ = 0
        rw [h, sub_self]
      · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    refine Nat.add_le_add card_image_le (card_image_le.trans (by simp))

/-- Few steps suffice at density `k^(-3/2) / 2^39`. -/
lemma steps_le {k t : ℕ} (hk : 1 ≤ k) (h : ((4:ℝ)/3)^t ≤ 2^39 * (k:ℝ)^(3/2:ℝ)) :
    (t:ℝ) ≤ 98 + 15/4 * Real.logb 2 k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (4:ℝ)^t ≤ (((4:ℝ)/3)^t)^5 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have h2 := h1.trans (pow_le_pow_left₀ (by positivity) h 5)
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [mul_pow, Real.logb_mul (by positivity) (by positivity), ← pow_mul, Real.logb_pow,
    Real.logb_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hk0] at h3
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [h4, Real.logb_self_eq_one (by norm_num)] at h3
  push_cast at h3
  linarith

/-- The normal form of a dense system. -/
theorem normal_form : ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ (ι J : Type) [Fintype ι] [Fintype J],
    k₀ ≤ Fintype.card ι → ∀ (a : J → ι → ℚ) (b : J → ℚ),
    (Fintype.card ι : ℝ)^(-(3/2) : ℝ) * 2^(Fintype.card ι) ≤ #(sols a b) →
    ∃ (s h r n : ℕ) (D : Core s h r n), s ≤ 39 ∧ h + n = Fintype.card ι + s ∧
      (h:ℝ) ≤ C * (Fintype.card ι : ℝ)^(1/10 : ℝ) * Real.logb 2 (Fintype.card ι) ∧
      (r:ℝ) ≤ 4 * Real.logb 2 (Fintype.card ι) ∧ D.count = #(sols a b) ∧
      D.count * 4^r ≤ 3^r * 2^h * maxHits D.w := by
  obtain ⟨C, k₀, hC, hff⟩ := few_forms
  refine ⟨4*C + 203, max k₀ (2^400), by positivity, ?_⟩
  intro ι J _ _ hk a b hp
  obtain ⟨T, hT, hc⟩ := hff ι J ((le_max_left _ _).trans hk) a b hp
  choose c hc using hc
  obtain ⟨a', b', W, W₀, hcount, hsupp⟩ := keep_values a b T c
  set k := Fintype.card ι with hkdef
  have hk2 : 2^400 ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_two_pow) hk2
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  have hL : 400 ≤ Real.logb 2 k := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hk0]
    have : ((2^400 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk2
    push_cast at this
    exact_mod_cast this
  set L := Real.logb 2 k
  have hx1 : (1:ℝ) ≤ (k:ℝ)^(1/10 : ℝ) := Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
  let K := ⌊C * (k:ℝ)^(1/10 : ℝ)⌋₊ + 39
  have hK : ∀ j, #(supp a' j) ≤ K := by
    intro j
    refine (hsupp j).trans (Nat.add_le_add (Nat.le_floor (hc j)) hT)
  have hι' : Fintype.card (Ext ι T) = k + #T := by rw [card_ext, Fintype.card_coe]
  let H₀ : Finset (Ext ι T) := univ.image Sum.inr
  have hH₀ : #H₀ ≤ 39 := (card_image_le.trans (by simp)).trans hT
  let t := ⌊4*L⌋₊
  have ht1 : (t:ℝ) ≤ 4*L := Nat.floor_le (by linarith)
  have ht2 : 4*L < t + 1 := Nat.lt_floor_add_one _
  -- a density bound turned into a bound for powers of 4/3
  have hdens : ∀ (r m : ℕ), #(sols a b) * 4^r ≤ 3^r * 2^m → m = k + #T →
      ((4:ℝ)/3)^r ≤ 2^39 * (k:ℝ)^(3/2:ℝ) := by
    intro r m h1 hm
    have h2 : (#(sols a b) : ℝ) * 4^r ≤ 3^r * 2^m := by exact_mod_cast h1
    have h3 : (2:ℝ)^m ≤ 2^k * 2^39 := by
      rw [hm, pow_add]; gcongr; norm_num
    have h4 : (k:ℝ)^(-(3/2):ℝ) * 2^k * 4^r ≤ 3^r * (2^k * 2^39) :=
      (mul_le_mul_of_nonneg_right hp (by positivity)).trans (h2.trans (by gcongr))
    have h5 : (k:ℝ)^(-(3/2):ℝ) * (k:ℝ)^(3/2:ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h6 : (k:ℝ)^(-(3/2):ℝ) * 4^r ≤ 3^r * 2^39 := by
      have : 2^k * ((k:ℝ)^(-(3/2):ℝ) * 4^r) ≤ 2^k * (3^r * 2^39) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    calc (4:ℝ)^r = (k:ℝ)^(3/2:ℝ) * ((k:ℝ)^(-(3/2):ℝ) * 4^r) := by
          rw [← mul_assoc, mul_comm ((k:ℝ)^(3/2:ℝ)), h5, one_mul]
      _ ≤ (k:ℝ)^(3/2:ℝ) * (3^r * 2^39) := by gcongr
      _ = _ := by ring
  rcases expose a' b' H₀ hK t with ⟨H, hH1, hH2, hH3⟩ | ⟨H, hH1, hH2, hH3⟩
  swap
  · exfalso
    have h2 : #(sols a b) * 4^t ≤ 3^t * 2^(Fintype.card (Ext ι T)) := by
      rw [mul_comm]
      refine (Nat.mul_le_mul_left _ ?_).trans hH3
      rw [← hcount]
      refine card_le_card fun X hX => ?_
      simp only [mem_filter, mem_univ, true_and] at hX ⊢
      exact fun j _ => hX.1 j
    have h3 := steps_le hk1 (hdens t _ h2 hι')
    linarith
  · obtain ⟨h, r, n, D, hh, hn, hD, hDb⟩ := make_core a' b' W W₀ H hH3
    have hD' : D.count = #(sols a b) := hD.trans hcount
    have hmax : maxHits D.w ≤ 2^n := by
      refine Finset.sup_le fun x _ => (card_le_univ _).trans (le_of_eq (by simp))
    have hr : (r:ℝ) ≤ 98 + 15/4 * L := by
      refine steps_le hk1 (hdens r (h+n) ?_ (hn.trans hι'))
      rw [← hD', pow_add, ← mul_assoc]
      exact hDb.trans (Nat.mul_le_mul_left _ hmax)
    refine ⟨#T, h, r, n, D, hT, hn.trans hι', ?_, by linarith, hD', hDb⟩
    have hKr : (K:ℝ) ≤ C * (k:ℝ)^(1/10 : ℝ) + 39 := by
      simp only [K]; push_cast
      linarith [Nat.floor_le (show 0 ≤ C * (k:ℝ)^(1/10 : ℝ) by positivity)]
    have hhr : (h:ℝ) ≤ 39 + t * K + r := by
      have : h ≤ 39 + t*K + r := by omega
      exact_mod_cast this
    have hLx : L ≤ (k:ℝ)^(1/10 : ℝ) * L := by nlinarith
    calc (h:ℝ) ≤ 39 + t*K + r := hhr
      _ ≤ 39 + 4*L * (C * (k:ℝ)^(1/10 : ℝ) + 39) + 4*L := by
          have : (t:ℝ)*K ≤ 4*L * (C * (k:ℝ)^(1/10 : ℝ) + 39) := by
            refine mul_le_mul ht1 hKr (by positivity) (by linarith)
          linarith
      _ ≤ _ := by nlinarith

end CubeRate
