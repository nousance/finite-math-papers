module

public import Review.BinaryProductProof.CapacityDomain

@[expose] public section

/-! # Spanning subsets of the axes and a star

The pairs are the two core axes, and each leaf with its form. The index `i` stands for the core. -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module Polynomial
open scoped Classical

variable {r : ℕ} {F S : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}

def axis (l : Fin r) : Space r := Pi.single l 1

theorem axis_inj : Function.Injective (axis (r := r)) := fun k l e => by
  by_contra ne
  have := congrFun e k
  rw [axis, axis, Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
  norm_num at this

/-- The partner of the axis `l`, for `l = i` or `l ∈ K`. -/
def mate (i j : Fin r) (s : Space r) (l : Fin r) : Space r :=
  if l = i then axis j else leafNormal i j s l

/-- The pair conditions. -/
def Pairs (S : Finset (Space r)) (i j : Fin r) (s : Space r) (K : Finset (Fin r)) : Prop :=
  (∀ l ∉ insert i K, l ≠ j → axis l ∈ S) ∧ (∀ l ∈ insert i K, axis l ∈ S ∨ mate i j s l ∈ S) ∧
    ∃ l ∈ insert i K, axis l ∈ S ∧ mate i j s l ∈ S

namespace Star
variable (h : Star F i j s K)
include h

theorem mate_leaf {k : Fin r} (hk : k ∈ K) : mate i j s k = leafNormal i j s k :=
  ite_eq_right (h.out hk).1

theorem outside {l : Fin r} (hl : l ∈ insert i K) : l ≠ j := by
  rcases mem_insert.mp hl with rfl | hl
  · exact h.1
  · exact (h.out hl).2

/-- Pairing the members with a vector. -/
theorem member_cases (hS : S ⊆ axes r ∪ F) {v : Space r} (hv : v ∈ S) :
    (∃ l, v = axis l) ∨ ∃ k ∈ K, v = leafNormal i j s k := by
  rcases mem_union.mp (hS hv) with e | e
  · obtain ⟨l, e⟩ := mem_axes.mp e
    exact Or.inl ⟨l, e.symm⟩
  · exact Or.inr (h.mem.mp e)

omit h in
theorem dot_zero {k : Fin r} {x : Space r} (z : s i * x i + s j * x j + s k * x k = 0) :
    leafNormal i j s k ⬝ᵥ x = 0 := by
  rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g]
  · rw [leafForm_dot, z]
  · rw [neg_dotProduct, leafForm_dot, z, neg_zero]

omit h in
theorem axis_dot (l : Fin r) (x : Space r) : axis l ⬝ᵥ x = x l := single_one_dotProduct ..

/-- A nonzero vector orthogonal to all members excludes spanning. -/
theorem blocked (hS : S ⊆ axes r ∪ F) (sp : Spans S) {x : Space r} (nz : x ≠ 0)
    (a : ∀ l, axis l ∈ S → x l = 0)
    (b : ∀ k ∈ K, leafNormal i j s k ∈ S → s i * x i + s j * x j + s k * x k = 0) : False := by
  refine not_spans nz (fun v hv => ?_) sp
  rw [dotProduct_comm]
  rcases h.member_cases hS hv with ⟨l, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [axis_dot]; exact a l hv
  · exact dot_zero (b k hk hv)

theorem pairs_of_spans (hS : S ⊆ axes r ∪ F) (sp : Spans S) : Pairs S i j s K := by
  have hs := h.2.2.2.1
  have unit : ∀ l : Fin r, axis l ≠ 0 := fun l e => by
    have := congrFun e l
    rw [axis, Pi.single_eq_same] at this; norm_num at this
  have at_ : ∀ {l m : Fin r}, l ≠ m → axis m l = 0 := fun ne => Pi.single_eq_of_ne ne _
  refine ⟨fun l hl lj => ?_, fun l hl => ?_, ?_⟩
  · by_contra no
    have li : l ≠ i := fun e => hl (e ▸ mem_insert_self _ _)
    refine h.blocked hS sp (unit l) (fun m hm => at_ fun e => no (e ▸ hm)) fun k hk _ => ?_
    rw [at_ li.symm, at_ lj.symm, at_ (show k ≠ l from fun e => hl (e ▸ mem_insert_of_mem hk))]
    simp
  · by_contra! no
    rcases mem_insert.mp hl with rfl | hk
    · have no2 : axis j ∉ S := by have := no.2; rwa [mate, ite_eq_left rfl] at this
      refine h.blocked hS sp (x := Pi.single l (s l) - Pi.single j (s j)) (fun e => ?_) (fun m hm => ?_)
        fun k hk _ => ?_
      · have := congrFun e l
        rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.1] at this
        exact sign_ne_zero (hs l) (by simpa using this)
      · rw [Pi.sub_apply, Pi.single_eq_of_ne (show m ≠ l from fun e => no.1 (e ▸ hm)),
          Pi.single_eq_of_ne (show m ≠ j from fun e => no2 (e ▸ hm)), sub_zero]
      · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_same,
          Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.1.symm, Pi.single_eq_of_ne (h.out hk).1,
          Pi.single_eq_of_ne (h.out hk).2]
        linear_combination sign_square (hs l) - sign_square (hs j)
    · refine h.blocked hS sp (unit l) (fun m hm => at_ fun e => no.1 (e ▸ hm)) fun k hk' hk'' => ?_
      have kl : k ≠ l := fun e => no.2 (by rw [h.mate_leaf hk, ← e]; exact hk'')
      rw [at_ (h.out hk).1.symm, at_ (h.out hk).2.symm, at_ kl]
      simp
  · by_contra! no
    have core := no i (mem_insert_self _ _)
    rw [mate, ite_eq_left rfl] at core
    let x : Space r := fun l => if l = i then (if axis i ∈ S then 0 else s i) else
      if l = j then (if axis i ∈ S then s j else 0) else
      if l ∈ K ∧ axis l ∉ S then -s l else 0
    have xi : x i = if axis i ∈ S then 0 else s i := ite_eq_left rfl
    have xj : x j = if axis i ∈ S then s j else 0 := by
      simp only [x]; rw [ite_eq_right h.1.symm, ite_true]
    have sum : s i * x i + s j * x j = 1 := by
      rw [xi, xj]
      split
      · linear_combination sign_square (hs j)
      · linear_combination sign_square (hs i)
    have xl : ∀ l, l ≠ i → l ≠ j → x l = if l ∈ K ∧ axis l ∉ S then -s l else 0 := fun l a b => by
      simp only [x]; rw [ite_eq_right a, ite_eq_right b]
    refine h.blocked hS sp (x := x) (fun e => ?_) (fun l hl => ?_) fun k hk mem => ?_
    · rw [e] at sum; simp at sum
    · by_cases li : l = i
      · rw [li, xi, ite_eq_left (li ▸ hl)]
      · by_cases lj : l = j
        · rw [lj, xj, ite_eq_right fun a => core a (lj ▸ hl)]
        · rw [xl l li lj, ite_eq_right fun a => a.2 hl]
    · have : axis k ∉ S := fun a => no k (mem_insert_of_mem hk) a (by rwa [h.mate_leaf hk])
      rw [sum, xl k (h.out hk).1 (h.out hk).2, ite_eq_left ⟨hk, this⟩]
      linear_combination -sign_square (hs k)

theorem spans_of_pairs (p : Pairs S i j s K) : Spans S := by
  have hs := h.2.2.2.1
  obtain ⟨free, meets, l, hl, d1, d2⟩ := p
  let W := Submodule.span ℝ (S : Set (Space r))
  have inW : ∀ {v}, v ∈ S → v ∈ W := fun hv => Submodule.subset_span (mem_coe.mpr hv)
  let v0 : Space r := s i • axis i + s j • axis j
  have form : ∀ k, leafForm i j s k = v0 + s k • axis k := fun k => by
    simp only [v0, leafForm, axis, ← Pi.single_smul, smul_eq_mul, mul_one]
  have leaf : ∀ {k}, leafNormal i j s k ∈ W → v0 + s k • axis k ∈ W := fun {k} hk => by
    rw [← form]
    rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g] at hk
    · exact hk
    · simpa using W.neg_mem hk
  have unscale : ∀ {k}, s k • axis k ∈ W → axis k ∈ W := fun {k} hk =>
    (W.smul_mem_iff (sign_ne_zero (hs k))).mp hk
  have core : v0 ∈ W := by
    by_cases li : l = i
    · subst li
      rw [mate, ite_eq_left rfl] at d2
      exact W.add_mem (W.smul_mem _ (inW d1)) (W.smul_mem _ (inW d2))
    · rw [mate, ite_eq_right li] at d2
      have := W.sub_mem (leaf (inW d2)) (W.smul_mem (s l) (inW d1))
      rwa [add_sub_cancel_right] at this
  have pair : axis i ∈ W ∧ axis j ∈ W := by
    have m := meets i (mem_insert_self _ _)
    rw [mate, ite_eq_left rfl] at m
    rcases m with m | m
    · refine ⟨inW m, unscale ?_⟩
      have := W.sub_mem core (W.smul_mem (s i) (inW m))
      rwa [add_sub_cancel_left] at this
    · refine ⟨unscale ?_, inW m⟩
      have := W.sub_mem core (W.smul_mem (s j) (inW m))
      rwa [add_sub_cancel_right] at this
  have all : ∀ k, axis k ∈ W := by
    intro k
    by_cases ki : k = i
    · rw [ki]; exact pair.1
    by_cases kj : k = j
    · rw [kj]; exact pair.2
    by_cases kK : k ∈ K
    · rcases meets k (mem_insert_of_mem kK) with m | m
      · exact inW m
      · rw [h.mate_leaf kK] at m
        refine unscale ?_
        have := W.sub_mem (leaf (inW m)) core
        rwa [add_sub_cancel_left] at this
    · exact inW (free k (by simp [ki, kK]) kj)
  change W = ⊤
  rw [eq_top_iff, ← show Submodule.span ℝ (axes r : Set (Space r)) = ⊤ from axes_spans r]
  refine Submodule.span_le.mpr fun f hf => ?_
  obtain ⟨k, rfl⟩ := mem_axes.mp (mem_coe.mp hf)
  exact all k

theorem spans_iff (hS : S ⊆ axes r ∪ F) : Spans S ↔ Pairs S i j s K :=
  ⟨h.pairs_of_spans hS, h.spans_of_pairs⟩

theorem leaf_mem (hS : S ⊆ axes r ∪ F) {k : Fin r} (hk : k ∈ K) :
    (∃ f ∈ S, f ∈ F ∧ f k ≠ 0) ↔ leafNormal i j s k ∈ S := by
  constructor
  · rintro ⟨f, hf, hF, nz⟩
    obtain ⟨l, hl, rfl⟩ := h.mem.mp hF
    rwa [(h.normal_ne hl (h.out hk)).mp nz]
  · exact fun hf => ⟨_, hf, h.mem.mpr ⟨k, hk, rfl⟩, (h.normal_ne hk (h.out hk)).mpr rfl⟩

theorem subsets (hS : S ⊆ axes r ∪ F) :
    Spans S ↔ (∀ l ∉ K, l ≠ i → l ≠ j → Pi.single l 1 ∈ S) ∧
      (Pi.single i 1 ∈ S ∨ Pi.single j 1 ∈ S) ∧
      (∀ k ∈ K, Pi.single k 1 ∈ S ∨ ∃ f ∈ S, f ∈ F ∧ f k ≠ 0) ∧
      ((Pi.single i 1 ∈ S ∧ Pi.single j 1 ∈ S) ∨
        ∃ k ∈ K, Pi.single k 1 ∈ S ∧ ∃ f ∈ S, f ∈ F ∧ f k ≠ 0) := by
  have core : mate i j s i = Pi.single j 1 := ite_eq_left rfl
  have a : (∀ l ∉ insert i K, l ≠ j → axis l ∈ S) ↔ ∀ l ∉ K, l ≠ i → l ≠ j → Pi.single l 1 ∈ S := by
    simp only [mem_insert, not_or]
    exact ⟨fun g l a b c => g l ⟨b, a⟩ c, fun g l a c => g l a.2 a.1 c⟩
  rw [h.spans_iff hS, Pairs, a, forall_mem_insert, exists_mem_insert, core]
  refine and_congr Iff.rfl (and_assoc.trans (and_congr Iff.rfl (and_congr ?_ (or_congr Iff.rfl ?_))))
  · exact forall₂_congr fun k hk => by rw [h.leaf_mem hS hk, h.mate_leaf hk]; rfl
  · refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [h.leaf_mem hS hk, h.mate_leaf hk]; rfl

end Star
end SignProjection.Spanning
