module

public import Review.BallsEntropyProof.Convex
public import Review.BallsEntropyProof.Space

@[expose] public section

/-! The chain rule for one positive relation, and the number of values of a positive sum. -/

noncomputable section
namespace BallsEnt
open Finset Module
open scoped Classical
open BallsFill (words mem_words card_words mean)

variable {ι : Type} [Fintype ι]

def dif (y x : ι → Bool) : ι → ℝ := fun i => (if y i then 1 else 0) - if x i then 1 else 0

/-- The number of binary words in x + U. -/
def num (U : Submodule ℝ (ι → ℝ)) (x : ι → Bool) : ℕ := #{y : ι → Bool | dif y x ∈ U}

def meanLog (U : Submodule ℝ (ι → ℝ)) (p : ℝ) : ℝ := ∑ x : ι → Bool, wt p x * Real.log (num U x)

lemma dif_self (x : ι → Bool) : dif x x = 0 := by funext i; simp [dif]

lemma dif_symm {U : Submodule ℝ (ι → ℝ)} {x y : ι → Bool} : dif y x ∈ U ↔ dif x y ∈ U := by
  have : dif x y = - dif y x := by funext i; simp [dif]
  rw [this, Submodule.neg_mem_iff]

lemma dif_trans {U : Submodule ℝ (ι → ℝ)} {x y z : ι → Bool} (h : dif y x ∈ U) (h' : dif z y ∈ U) : dif z x ∈ U := by
  have : dif z x = dif z y + dif y x := by funext i; simp [dif]
  rw [this]; exact U.add_mem h' h

lemma dif_eq_zero {x y : ι → Bool} {i : ι} : dif y x i = 0 ↔ y i = x i := by
  unfold dif; cases y i <;> cases x i <;> simp

lemma dif_inj {x y z : ι → Bool} (h : dif y x = dif z x) : y = z := by
  funext i
  have := congrFun h i
  unfold dif at this
  revert this; cases y i <;> cases z i <;> cases x i <;> simp

lemma num_pos (U : Submodule ℝ (ι → ℝ)) (x : ι → Bool) : (0 : ℝ) < num U x := by
  have : 0 < num U x := card_pos.2 ⟨x, by simp [dif_self]⟩
  exact_mod_cast this

lemma num_bot (x : ι → Bool) : num (⊥ : Submodule ℝ (ι → ℝ)) x = 1 := by
  refine card_eq_one.2 ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, Submodule.mem_bot, mem_singleton]
  constructor
  · intro h; funext i; exact dif_eq_zero.1 (congrFun h i)
  · rintro rfl; exact dif_self _

lemma sum_letters (x : ι → Bool) : ∑ i, (if x i then (1 : ℝ) else 0) = wgt x := by
  unfold wgt; rw [Finset.card_filter]; push_cast; rfl

lemma sum_dif (x y : ι → Bool) : ∑ i, dif y x i = (wgt y : ℝ) - wgt x := by
  unfold dif; rw [Finset.sum_sub_distrib, sum_letters, sum_letters]

lemma same_wgt {U : Submodule ℝ (ι → ℝ)} (h0 : ∀ u ∈ U, ∑ i, u i = 0) {x y : ι → Bool} (h : dif y x ∈ U) : wgt y = wgt x := by
  have := h0 _ h
  rw [sum_dif] at this
  have : (wgt y : ℝ) = wgt x := by linarith
  exact_mod_cast this

lemma kerOn_num (U : Submodule ℝ (ι → ℝ)) (J : Finset ι) (x : ι → Bool) :
    num (kerOn U J) x = #{y : ι → Bool | dif y x ∈ U ∧ res J y = res J x} := by
  unfold num
  congr 1; ext y
  simp only [mem_filter, mem_univ, true_and, mem_kerOn, dif_eq_zero]
  refine and_congr_right fun _ => ⟨fun h => funext fun a => h a.1 a.2, fun h i hi => congrFun h ⟨i, hi⟩⟩

lemma lin_res {l : ι → ℝ} {J : Finset ι} (hl : ∀ i, i ∉ J → l i = 0) (x : ι → Bool) :
    lin (fun a : ↥J => l a.1) (res J x) = ∑ i, l i * (if x i then 1 else 0) := by
  unfold lin res
  rw [Finset.sum_coe_sort J (fun i => if x i = true then l i else 0),
    Finset.sum_subset (subset_univ J) (fun i _ hi => by rw [hl i hi]; simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The coset determines the positive sum. Given the letters on J only the smaller coset is left. -/
lemma chain {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (U : Submodule ℝ (ι → ℝ)) (h0 : ∀ u ∈ U, ∑ i, u i = 0)
    (l : ι → ℝ) (J : Finset ι) (hl : ∀ i, i ∉ J → l i = 0) (hU : ∀ u ∈ U, ∑ i, l i * u i = 0) :
    meanLog U p ≤ gain p (fun a : ↥J => l a.1) + meanLog (kerOn U J) p := by
  set m : ↥J → ℝ := fun a => l a.1 with hm
  have hgain : gain p m = ∑ x : ι → Bool, wt p x * Real.log (atom p m (res J x) / wt p (res J x)) := by
    rw [show (∑ x : ι → Bool, wt p x * Real.log (atom p m (res J x) / wt p (res J x))) = _ from marginal p J (fun z => Real.log (atom p m z / wt p z))]
    unfold gain; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [hgain]
  have wp := fun x : ι → Bool => wt_pos p0 p1 x
  have wq := fun z : ↥J → Bool => wt_pos p0 p1 z
  have ap := fun z : ↥J → Bool => atom_pos p0 p1 m z
  have hlin : ∀ x y : ι → Bool, dif y x ∈ U → lin m (res J y) = lin m (res J x) := by
    intro x y h
    rw [lin_res hl, lin_res hl, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hU _ h)
    exact (mul_sub (l i) _ _).symm
  have hg := gibbs (fun x : ι → Bool => wt p x)
    (fun x => num U x / (atom p m (res J x) / wt p (res J x) * num (kerOn U J) x))
    (fun x => (wp x).le) (fun x => by
      have := num_pos U x; have := num_pos (kerOn U J) x; have := ap (res J x); have := wq (res J x); positivity) ?_
  · have e : ∀ x : ι → Bool, wt p x * Real.log (num U x / (atom p m (res J x) / wt p (res J x) * num (kerOn U J) x)) =
        wt p x * Real.log (num U x) - wt p x * Real.log (atom p m (res J x) / wt p (res J x)) - wt p x * Real.log (num (kerOn U J) x) := by
      intro x
      have a := (num_pos U x).ne'; have b := (num_pos (kerOn U J) x).ne'
      have c : atom p m (res J x) / wt p (res J x) ≠ 0 := (div_pos (ap _) (wq _)).ne'
      rw [Real.log_div a (mul_ne_zero c b), Real.log_mul c b]; ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hg
    unfold meanLog
    change _ ≤ ∑ x : ι → Bool, wt p x * Real.log (atom p m (res J x) / wt p (res J x)) + _
    linarith
  · have e1 : ∀ x : ι → Bool, wt p x * (num U x / (atom p m (res J x) / wt p (res J x) * num (kerOn U J) x)) =
        ∑ y : ι → Bool, if dif y x ∈ U then wt p x * (wt p (res J x) / (atom p m (res J x) * num (kerOn U J) x)) else 0 := by
      intro x
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
      change _ = (num U x : ℝ) * _
      have := (num_pos (kerOn U J) x).ne'; have := (ap (res J x)).ne'; have := (wq (res J x)).ne'
      field_simp
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_filter]
    rw [Finset.sum_congr rfl (g := fun x => wt p y * (atom p m (res J y))⁻¹ * (wt p (res J x) * (num (kerOn U J) x : ℝ)⁻¹)) (fun x hx => by
      have hx := (mem_filter.1 hx).2
      rw [atom_congr (hlin x y hx), wt_eq p x, wt_eq p y, same_wgt h0 hx]
      ring)]
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_of_le_one_right (wp y).le ?_
    rw [inv_mul_le_iff₀ (ap _), mul_one]
    set C := univ.filter (fun x : ι → Bool => dif y x ∈ U) with hC
    obtain ⟨T, hT⟩ : ∃ T : Finset (↥J → Bool), T = univ.filter fun z : ↥J → Bool => lin m z = lin m (res J y) := ⟨_, rfl⟩
    have hmaps : ∀ x ∈ C, res J x ∈ T := fun x hx => by
      rw [hT]; exact mem_filter.2 ⟨mem_univ _, (hlin x y (mem_filter.1 hx).2).symm⟩
    have hat : atom p m (res J y) = ∑ z ∈ T, wt p z := by
      rw [hT]; unfold atom; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    rw [hat]
    refine le_trans (le_of_eq (Finset.sum_fiberwise_of_maps_to hmaps
      (fun x => wt p (res J x) * (num (kerOn U J) x : ℝ)⁻¹)).symm) ?_
    refine Finset.sum_le_sum fun z _ => ?_
    have e2 : ∀ x ∈ C.filter (fun x => res J x = z), num (kerOn U J) x = #(C.filter fun x => res J x = z) := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      have h1 := (mem_filter.1 h1).2
      rw [kerOn_num]
      congr 1; ext x'
      simp only [mem_filter, mem_univ, true_and, hC, h2]
      refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · exact dif_trans (dif_symm.1 h) h1
      · exact dif_trans h1 (dif_symm.1 h)
    rw [Finset.sum_congr rfl (g := fun _ => wt p z * (#(C.filter fun x => res J x = z) : ℝ)⁻¹) (fun x hx => by
      rw [e2 x hx, (mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
    by_cases hz : (#(C.filter fun x => res J x = z) : ℝ) = 0
    · rw [hz, zero_mul]; exact (wq z).le
    · rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]

/-! ### Values of a positive sum -/

lemma values_aux {H : Type} (l : H → ℝ) (hl : ∀ i, 0 < l i) (s : Finset H) :
    #s + 1 ≤ #(s.powerset.image fun A => ∑ i ∈ A, l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsub : insert (∑ i ∈ insert a s, l i) (s.powerset.image fun A => ∑ i ∈ A, l i) ⊆
        ((insert a s).powerset.image fun A => ∑ i ∈ A, l i) := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact mem_image.2 ⟨_, mem_powerset.2 le_rfl, rfl⟩
      · obtain ⟨A, hA, rfl⟩ := mem_image.1 hv
        exact mem_image.2 ⟨A, mem_powerset.2 ((mem_powerset.1 hA).trans (subset_insert _ _)), rfl⟩
    have hnot : (∑ i ∈ insert a s, l i) ∉ (s.powerset.image fun A => ∑ i ∈ A, l i) := by
      intro h
      obtain ⟨A, hA, h⟩ := mem_image.1 h
      rw [Finset.sum_insert ha] at h
      have := Finset.sum_le_sum_of_subset_of_nonneg (mem_powerset.1 hA) (f := l) (fun i _ _ => (hl i).le)
      have := hl a
      linarith
    have := Finset.card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    rw [card_insert_of_notMem ha]; omega

lemma lin_set {H : Type} [Fintype H] (l : H → ℝ) (A : Finset H) : lin l (fun i => decide (i ∈ A)) = ∑ i ∈ A, l i := by
  unfold lin; simp

lemma values_lower {H : Type} [Fintype H] (l : H → ℝ) (hl : ∀ i, 0 < l i) : Fintype.card H + 1 ≤ vals l := by
  unfold vals
  refine (values_aux l hl univ).trans (Finset.card_le_card ?_)
  intro v hv
  obtain ⟨A, _, rfl⟩ := mem_image.1 hv
  exact mem_image.2 ⟨_, mem_univ _, lin_set l A⟩

lemma values_more {H : Type} [Fintype H] (l : H → ℝ) (hl : ∀ i, 0 < l i) {i k : H} (hik : l k < l i) :
    Fintype.card H + 2 ≤ vals l := by
  unfold vals
  set T := ((univ.erase i).powerset.image fun A => ∑ i ∈ A, l i) with hT
  have h1 := values_aux l hl (univ.erase i)
  rw [card_erase_of_mem (mem_univ i), card_univ] at h1
  change _ ≤ #T at h1
  have hc : 0 < Fintype.card H := Fintype.card_pos_iff.2 ⟨i⟩
  set T' := T.image (fun v => l i + v) with hT'
  have h2 : #T' = #T := card_image_of_injective _ (add_right_injective _)
  have hge : ∀ v ∈ T', l i ≤ v := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    obtain ⟨A, _, rfl⟩ := mem_image.1 hw
    have := Finset.sum_nonneg (s := A) (f := l) (fun i _ => (hl i).le)
    linarith
  have h3 : l k ∉ T' := fun h => by have := hge _ h; linarith
  have h4 : (0 : ℝ) ∉ insert (l k) T' := by
    intro h
    rcases mem_insert.1 h with h | h
    · exact (hl k).ne h
    · have := hge _ h; have := hl i; linarith
  have h5 : insert 0 (insert (l k) T') ⊆ univ.image (lin l) := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_image.2 ⟨fun _ => false, mem_univ _, by simp [lin]⟩
    rcases mem_insert.1 hv with rfl | hv
    · refine mem_image.2 ⟨_, mem_univ _, (lin_set l {k}).trans (by simp)⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hw
      refine mem_image.2 ⟨_, mem_univ _, (lin_set l (insert i A)).trans ?_⟩
      rw [Finset.sum_insert]
      intro h; simpa using (mem_powerset.1 hA) h
  have := Finset.card_le_card h5
  rw [card_insert_of_notMem h4, card_insert_of_notMem h3, h2] at this
  omega

end BallsEnt
