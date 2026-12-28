module

public import Review.CliqueTopologyProof.SearchDefs
public import Review.CliqueTopologyProof.SearchState
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # The bound for the missing sum

If all missing points are comparable to at least `d` core points, then the missing sum is at most the
number `bound`. This is the second bound of the lemma on the search. -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open scoped Classical

/-! ## Values of the functions -/

lemma pick_true {α : Type} {x y : α} : pick true x y = x := rfl
lemma pick_false {α : Type} {x y : α} : pick false x y = y := rfl

lemma pick_eq {α : Type} (c : Bool) (x y : α) : pick c x y = if c = true then x else y := by
  cases c <;> rfl

lemma larger_eq (x y : ℕ) : larger x y = max x y := by
  rw [larger, pick_eq]
  by_cases h : x ≤ y
  · rw [ite_eq_left (by simpa using h), max_eq_right h]
  · rw [ite_eq_right (by simpa using h), max_eq_left (by omega)]

lemma fields_eq {α : Type*} (b : ℕ) (g : ℕ → ℕ) : ∀ (l : List α) (_ : l.Nodup) (k : ℕ),
    fields b g l.length k = pk b l (fun S => g (k + #S))
  | [], _, k => by rw [pk_nil, card_empty]; rfl
  | x :: l, h, k => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    rw [pk_cons]
    change fields b g l.length k + fields b g l.length (k+1) * 2^(b*2^l.length) = _
    rw [fields_eq b g l h, fields_eq b g l h, mul_comm]
    congr 2
    refine pk_congr fun S hS => ?_
    rw [sub_card hS hx]
    congr 1; omega

lemma rec_sum {α : Type} (f : α → ℕ) (l : List α) :
    (List.rec 0 (fun p _ ih => Nat.add (f p) ih) l : ℕ) = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

lemma range_sum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma land_ones (x y : ℕ) : Nat.land (2^x-1) (2^y-1) = 2^(min x y)-1 := by
  change (2^x-1) &&& (2^y-1) = _
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < x <;> by_cases h2 : i < y <;> simp [h1, h2]

lemma land_mask {x b : ℕ} (h : x < 2^b) : Nat.land x (2^b-1) = x := by
  change x &&& (2^b-1) = x
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

variable {α κ : Type*} {σ : Sys α κ} {K U b : ℕ} {l : List α}

/-- The numbers `v` and `u` of the search. -/
def vnum (σ : Sys α κ) (U b : ℕ) (l : List α) : ℕ := pk b l (fun S => if σ.AC S then 2^(U - σ.d S) else 0)
def unum (σ : Sys α κ) (b : ℕ) (l : List α) : ℕ := pk b l (fun S => if σ.AC S then 1 else 0)

/-- A sum of at most `2^7` numbers that are at most `2^U` is smaller than `2^b - 1`. -/
lemma small_sum (hb : U+8 ≤ b) (hl : l.length ≤ 7) (h : l.Nodup) {g : Finset α → ℕ} (hg : ∀ S ⊆ l.toFinset, g S ≤ 2^U) :
    ∑ S ∈ l.toFinset.powerset, g S < 2^b - 1 := by
  have h1 : ∑ S ∈ l.toFinset.powerset, g S ≤ #(l.toFinset.powerset) • 2^U :=
    sum_le_card_nsmul _ _ _ fun S hS => hg S (mem_powerset.mp hS)
  rw [card_powerset, List.toFinset_card_of_nodup h, smul_eq_mul, ← pow_add] at h1
  have h2 : 2^(l.length+U) ≤ 2^(U+7) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^(U+8) ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
  have h4 := Nat.two_pow_pos (U+6)
  have h5 : 2^(U+7) = 2^(U+6)*2 := pow_succ _ _
  rw [pow_succ] at h3
  omega

/-- The number of the search is the sum of the lemma. -/
theorem bound_eq (hb : U+8 ≤ b) (hl : l.length ≤ 7) (h : l.Nodup) (r d : ℕ) :
    bound (2^b-1) ((List.range r).map fun j => (r.choose (j+1), fields b (fun k => 2^(U-(k+j+1))-1) l.length 0))
      (unum σ b l) (Nat.sub (vnum σ U b l) (unum σ b l)) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub U d)) 1)
        (fields b (fun _ => 1) l.length 0)) =
    ∑ j ∈ range r, r.choose (j+1) *
      ∑ S ∈ l.toFinset.powerset, if σ.AC S then 2^(U - max (max (#S+(j+1)) (σ.d S)) d) else 0 := by
  have hub : 2^U < 2^b := Nat.pow_lt_pow_right (by decide) (by omega)
  have hub0 : 0 < 2^b := Nat.two_pow_pos b
  have le (x : ℕ) : 2^(U-x) ≤ 2^U := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have e1 : Nat.land (Nat.sub (vnum σ U b l) (unum σ b l)) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub U d)) 1)
      (fields b (fun _ => 1) l.length 0)) = pk b l (fun S => if σ.AC S then 2^(U - max (σ.d S) d) - 1 else 0) := by
    have e2 : Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub U d)) 1) (fields b (fun _ => 1) l.length 0) =
        pk b l (fun _ => 2^(U-d)-1) := by
      rw [fields_eq b _ l h]
      exact (pk_mul _).trans (pk_congr fun S _ => mul_one _)
    rw [e2, vnum, unum, pk_sub fun S _ => by split_ifs <;> simp [Nat.one_le_two_pow]]
    rw [pk_land]
    · refine pk_congr fun S _ => ?_
      split_ifs
      · rw [land_ones]; congr 2; omega
      · exact Nat.zero_and _
    · intro S _
      have := le (σ.d S)
      split_ifs <;> omega
    · intro S _
      have := le d
      omega
  rw [bound, CliqueMore.force_eq, e1]
  refine (rec_sum (fun p : ℕ × ℕ => Nat.mul p.1 (Nat.mod (Nat.add (Nat.land _ p.2) (unum σ b l)) (2^b-1))) _).trans ?_
  rw [List.map_map, range_sum]
  refine sum_congr rfl fun j _ => ?_
  refine congrArg (r.choose (j+1) * ·) ?_
  dsimp only
  rw [fields_eq b _ l h, pk_land, unum]
  · refine (congrArg (fun x => Nat.mod x (2^b-1)) (pk_add (l := l))).trans ?_
    rw [pk_mod h]
    · refine sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [land_ones]
        have : min (U - max (σ.d S) d) (U - (0+#S+j+1)) = U - max (max (#S+(j+1)) (σ.d S)) d := by omega
        rw [this]
        exact Nat.sub_add_cancel Nat.one_le_two_pow
      · exact (add_zero _).trans (Nat.zero_and _)
    · refine small_sum hb hl h fun S _ => ?_
      split_ifs
      · rw [land_ones]
        have := le (max (max (#S+(j+1)) (σ.d S)) d)
        have e : min (U - max (σ.d S) d) (U - (0+#S+j+1)) = U - max (max (#S+(j+1)) (σ.d S)) d := by omega
        rw [e, Nat.sub_add_cancel Nat.one_le_two_pow]
        exact this
      · exact ((add_zero _).trans (Nat.zero_and _)).trans_le (Nat.zero_le _)
  · intro S _
    have := le (max (σ.d S) d)
    split_ifs <;> omega
  · intro S _
    have := le (0+#S+j+1)
    omega

/-- The missing sum is at most the bound. -/
theorem rest_le (hK : σ.d σ.W ≤ K) (h : l.Nodup) (hl : ∀ p ∈ l, p ∈ σ.W) {r d E : ℕ} (hr : #σ.W = l.length + r)
    (hE : E * 2^K = 2^U * σ.rest K l) (hd : ∀ x ∈ σ.W, x ∉ l → d ≤ #(σ.near x)) :
    E ≤ ∑ j ∈ range r, r.choose (j+1) *
      ∑ S ∈ l.toFinset.powerset, if σ.AC S then 2^(U - max (max (#S+(j+1)) (σ.d S)) d) else 0 := by
  let G : Finset α × Finset α → ℕ := fun y => if #y.2 = 0 then 0 else
    if σ.AC y.1 then 2^(U - max (max (#y.1+#y.2) (σ.d y.1)) d) else 0
  have hlW : l.toFinset ⊆ σ.W := fun p hp => hl p (by simpa using hp)
  have card : #(σ.W \ l.toFinset) = r := by
    rw [card_sdiff_of_subset hlW, List.toFinset_card_of_nodup h, hr, Nat.add_sub_cancel_left]
  have h1 : 2^U * σ.rest K l ≤ 2^K * ∑ S ∈ σ.W.powerset \ l.toFinset.powerset, G (S ∩ l.toFinset, S \ l.toFinset) := by
    rw [Sys.rest, mul_sum, mul_sum]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨hS, hS'⟩ := mem_sdiff.mp hS
    rw [mem_powerset] at hS hS'
    by_cases ha : σ.AC S
    · obtain ⟨x, hx, hx'⟩ := not_subset.mp hS'
      have hx1 : x ∉ l := by simpa using hx'
      have ne : #(S \ l.toFinset) ≠ 0 := (card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩).ne'
      have hc : #(S ∩ l.toFinset) + #(S \ l.toFinset) = #S := card_inter_add_card_sdiff _ _
      have c1 : #(S ∩ l.toFinset) + #(S \ l.toFinset) ≤ σ.d S := hc.trans_le (σ.size S hS ha)
      have c2 : σ.d (S ∩ l.toFinset) ≤ σ.d S := Sys.d_mono inter_subset_left
      have c3 : d ≤ σ.d S := (hd x (hS hx) hx1).trans (by
        rw [← Sys.d_single]; exact Sys.d_mono (singleton_subset_iff.mpr hx))
      have c4 : σ.d S ≤ K := (Sys.d_mono hS).trans hK
      simp only [G, Sys.term, ne, ha, Sys.AC_mono inter_subset_left ha, ite_true, ite_false]
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp [Sys.term, ha]
  have h2 : ∑ S ∈ σ.W.powerset \ l.toFinset.powerset, G (S ∩ l.toFinset, S \ l.toFinset) ≤
      ∑ y ∈ l.toFinset.powerset ×ˢ (σ.W \ l.toFinset).powerset, G y := by
    rw [← sum_image (f := G) (g := fun S => (S ∩ l.toFinset, S \ l.toFinset))]
    · refine sum_le_sum_of_subset fun y hy => ?_
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_sdiff.mp hS).1) subset_rfl)⟩
    · intro S _ S' _ he
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      rw [← sdiff_union_inter S l.toFinset, ← sdiff_union_inter S' l.toFinset, e1, e2]
  have h3 : ∑ y ∈ l.toFinset.powerset ×ˢ (σ.W \ l.toFinset).powerset, G y = ∑ j ∈ range r, r.choose (j+1) *
      ∑ S ∈ l.toFinset.powerset, if σ.AC S then 2^(U - max (max (#S+(j+1)) (σ.d S)) d) else 0 := by
    rw [sum_product]
    simp_rw [mul_sum]
    rw [sum_comm (s := range r)]
    refine sum_congr rfl fun S _ => ?_
    have := sum_powerset_apply_card (x := σ.W \ l.toFinset) (fun k => if k = 0 then 0 else
      if σ.AC S then 2^(U - max (max (#S+k) (σ.d S)) d) else 0)
    refine this.trans ?_
    rw [card, sum_range_succ']
    simp
  refine Nat.le_of_mul_le_mul_right (?_ : _ * 2^K ≤ _ * 2^K) (Nat.two_pow_pos K)
  rw [hE, ← h3]
  exact h1.trans ((Nat.mul_le_mul_left _ h2).trans (mul_comm _ _).le)

/-- The first `d` for which the bound is too small. -/
lemma top_spec (F : ℕ) (L : Level) (u vu E : ℕ) : ∀ fuel d, d ≤ top F U L u vu E fuel d ∧
    (top F U L u vu E fuel d = d + fuel ∨ ¬E ≤ bound F L.caps u vu
      (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub U (top F U L u vu E fuel d))) 1) L.ones))
  | 0, d => ⟨le_rfl, .inl rfl⟩
  | fuel+1, d => by
    have e : top F U L u vu E (fuel+1) d = pick (Nat.ble E (bound F L.caps u vu
        (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub U d)) 1) L.ones))) (top F U L u vu E fuel (d+1)) d := by
      change pick _ (CliqueMore.force (Nat.succ d) (top F U L u vu E fuel)) d = _
      rw [CliqueMore.force_eq]
    rw [e, pick_eq]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := top_spec F L u vu E fuel (d+1)
      refine ⟨by omega, h2.imp_left fun h => by omega⟩
    · exact ⟨le_rfl, .inr fun h' => h (by simpa using h')⟩

end CliqueTopology.Search
