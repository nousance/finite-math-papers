module

public import Review.BinaryProductProof.CapacityStar

@[expose] public section

/-! # The domain of a star -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical

variable {r : ℕ} {F : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}

theorem sign_square {x : ℝ} (h : IsSign x) : x * x = 1 := by rcases h with rfl | rfl <;> norm_num

/-- The form of the leaf `k`. -/
def leafForm (i j : Fin r) (s : Space r) (k : Fin r) : Space r :=
  Pi.single i (s i) + Pi.single j (s j) + Pi.single k (s k)

theorem leafForm_dot (k : Fin r) (x : Space r) :
    leafForm i j s k ⬝ᵥ x = s i * x i + s j * x j + s k * x k := by
  rw [leafForm, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]

/-- Its representative among the normal forms. -/
def leafNormal (i j : Fin r) (s : Space r) (k : Fin r) : Space r :=
  if Normal (leafForm i j s k) then leafForm i j s k else -leafForm i j s k

theorem leafNormal_cases (k : Fin r) :
    leafNormal i j s k = leafForm i j s k ∨ leafNormal i j s k = -leafForm i j s k := by
  unfold leafNormal; split
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace Star
variable (h : Star F i j s K)
include h

theorem out {k : Fin r} (hk : k ∈ K) : k ≠ i ∧ k ≠ j :=
  ⟨fun e => h.2.1 (e ▸ hk), fun e => h.2.2.1 (e ▸ hk)⟩

theorem at_i {k : Fin r} (hk : k ∈ K) : leafForm i j s k i = s i := by
  rw [leafForm, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.1,
    Pi.single_eq_of_ne (h.out hk).1.symm, add_zero, add_zero]

theorem at_j {k : Fin r} (hk : k ∈ K) : leafForm i j s k j = s j := by
  rw [leafForm, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.1.symm,
    Pi.single_eq_of_ne (h.out hk).2.symm, add_zero, zero_add]

omit h in
theorem at_leaf {k l : Fin r} (hl : l ≠ i ∧ l ≠ j) :
    leafForm i j s k l = if l = k then s k else 0 := by
  rw [leafForm, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hl.1, Pi.single_eq_of_ne hl.2, Pi.single_apply]
  simp

theorem normal {k : Fin r} (hk : k ∈ K) : Normal (leafNormal i j s k) := by
  unfold leafNormal; split
  · assumption
  · refine (normal_or fun e => ?_).resolve_left ‹_›
    have := congrFun e i
    rw [h.at_i hk] at this
    exact sign_ne_zero (h.2.2.2.1 i) this

theorem mem {f : Space r} : f ∈ F ↔ ∃ k ∈ K, f = leafNormal i j s k := by
  rw [h.2.2.2.2 f]
  constructor
  · rintro ⟨n, k, hk, e⟩
    refine ⟨k, hk, n.eq_of_neg (h.normal hk) ?_⟩
    change f = leafForm i j s k ∨ f = -leafForm i j s k at e
    rcases e with e | e <;> rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;>
      rw [e, g] <;> simp
  · rintro ⟨k, hk, rfl⟩
    exact ⟨h.normal hk, k, hk, leafNormal_cases k⟩

theorem normal_ne {k l : Fin r} (hk : k ∈ K) (hl : l ≠ i ∧ l ≠ j) :
    leafNormal i j s k l ≠ 0 ↔ l = k := by
  have sg := sign_ne_zero (h.2.2.2.1 k)
  rcases leafNormal_cases (i := i) (j := j) (s := s) k with e | e <;> rw [e]
  · rw [at_leaf hl]
    by_cases c : l = k <;> simp [c, sg]
  · rw [Pi.neg_apply, at_leaf hl]
    by_cases c : l = k <;> simp [c, sg]

theorem normal_inj {k l : Fin r} (hk : k ∈ K) (hl : l ∈ K) (e : leafNormal i j s k = leafNormal i j s l) :
    k = l := by
  rw [← h.normal_ne hl (h.out hk), ← e]
  exact (h.normal_ne hk (h.out hk)).mpr rfl

theorem not_axis {k : Fin r} (hk : k ∈ K) (l : Fin r) : Pi.single l 1 ≠ leafNormal i j s k := by
  intro e
  have a : leafNormal i j s k i ≠ 0 := by
    rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g]
    · rw [h.at_i hk]; exact sign_ne_zero (h.2.2.2.1 i)
    · rw [Pi.neg_apply, h.at_i hk]; exact neg_ne_zero.mpr (sign_ne_zero (h.2.2.2.1 i))
  have b : leafNormal i j s k j ≠ 0 := by
    rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g]
    · rw [h.at_j hk]; exact sign_ne_zero (h.2.2.2.1 j)
    · rw [Pi.neg_apply, h.at_j hk]; exact neg_ne_zero.mpr (sign_ne_zero (h.2.2.2.1 j))
  rw [← e] at a b
  have one : ∀ {m : Fin r}, (Pi.single l 1 : Space r) m ≠ 0 → m = l := fun {m} g => by
    by_contra ne
    exact g (Pi.single_eq_of_ne ne _)
  exact h.1 ((one a).trans (one b).symm)

theorem card_eq : #F = #K := by
  rw [show F = K.image (leafNormal i j s) by
    ext f; rw [h.mem, mem_image]; simp only [eq_comm]]
  exact card_image_of_injOn fun k hk l hl e => h.normal_inj (mem_coe.mp hk) (mem_coe.mp hl) e

theorem card_le : #K + 2 ≤ r := by
  have := card_le_card (subset_univ (insert i (insert j K)))
  rwa [card_insert_of_notMem (by simp [h.1, h.2.1]), card_insert_of_notMem h.2.2.1, card_univ,
    Fintype.card_fin] at this

omit h in
theorem sign_normal {k : Fin r} {x : Space r} :
    IsSign (leafNormal i j s k ⬝ᵥ x) ↔ IsSign (s i * x i + s j * x j + s k * x k) := by
  rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g]
  · rw [leafForm_dot]
  · rw [neg_dotProduct, isSign_neg, leafForm_dot]

theorem two : 2 ≤ r := by have := h.card_le; omega

/-- The two parts of the domain. -/
def Main (i j : Fin r) (s x : Space r) : Prop := x i = -(s i * s j) * x j

def Slice (i j : Fin r) (s : Space r) (K : Finset (Fin r)) (x : Space r) : Prop :=
  ∀ k ∈ insert j K, x k = (if k = j then s i * s j else -(s i * s k)) * x i

omit h in
theorem parts_iff {a b c x y z : ℝ} (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hx : IsSign x)
    (hy : IsSign y) (hz : IsSign z) (no : ¬ x = -(a*b)*y) : IsSign (a*x+b*y+c*z) ↔ z = -(a*c)*x := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | (norm_num at no; done) | norm_num [IsSign]

omit h in
theorem main_sign {a b c x y z : ℝ} (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hy : IsSign y)
    (hz : IsSign z) (yes : x = -(a*b)*y) : IsSign (a*x+b*y+c*z) := by
  have : a*x+b*y+c*z = c*z := by rw [yes]; linear_combination (-(b*y)) * sign_square ha
  rw [this]; exact hc.prod hz

omit h in
theorem other_part {a b x y : ℝ} (ha : IsSign a) (hb : IsSign b) (hx : IsSign x) (hy : IsSign y) :
    ¬ x = -(a*b)*y ↔ y = (a*b)*x := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem mem_domain {x : Space r} (hx : ∀ k, IsSign (x k)) :
    (∀ f ∈ F, IsSign (f ⬝ᵥ x)) ↔ Main i j s x ∨ Slice i j s K x := by
  have hs := h.2.2.2.1
  have all : (∀ f ∈ F, IsSign (f ⬝ᵥ x)) ↔ ∀ k ∈ K, IsSign (s i * x i + s j * x j + s k * x k) := by
    constructor
    · intro g k hk
      exact sign_normal.mp (g _ (h.mem.mpr ⟨k, hk, rfl⟩))
    · intro g f hf
      obtain ⟨k, hk, rfl⟩ := h.mem.mp hf
      exact sign_normal.mpr (g k hk)
  rw [all]
  by_cases m : Main i j s x
  · exact ⟨fun _ => Or.inl m, fun _ k _ => main_sign (hs i) (hs j) (hs k) (hx j) (hx k) m⟩
  · have leaf : ∀ k ∈ K, (IsSign (s i * x i + s j * x j + s k * x k) ↔ x k = -(s i * s k) * x i) :=
      fun k _ => parts_iff (hs i) (hs j) (hs k) (hx i) (hx j) (hx k) m
    constructor
    · intro g
      refine Or.inr fun k hk => ?_
      by_cases kj : k = j
      · subst kj
        rw [ite_eq_left rfl]
        exact (other_part (hs i) (hs k) (hx i) (hx k)).mp m
      · rw [ite_eq_right kj]
        have hk := (mem_insert.mp hk).resolve_left kj
        exact (leaf k hk).mp (g k hk)
    · rintro (g | g) k hk
      · exact (m g).elim
      · have := g k (mem_insert_of_mem hk)
        rw [ite_eq_right (h.out hk).2] at this
        exact (leaf k hk).mpr this

omit h in
/-- Every prescribed ratio to `x i` halves the cube. -/
theorem ratios_card (c : Space r) (hc : ∀ k, IsSign (c k)) (M : Finset (Fin r)) (hi : i ∉ M) :
    2^#M * #((cube (Fin r)).filter fun x => ∀ k ∈ M, x k = c k * x i) = 2^r := by
  induction M using Finset.induction_on with
  | empty => simp [card_cube]
  | insert k M hk ih =>
    have hi' : i ∉ M := fun e => hi (mem_insert_of_mem e)
    have ik : i ≠ k := fun e => hi (e ▸ mem_insert_self _ _)
    rw [card_insert_of_notMem hk, pow_succ, ← ih hi', mul_assoc]
    congr 1
    let H := (cube (Fin r)).filter fun x => ∀ k ∈ M, x k = c k * x i
    have e : (cube (Fin r)).filter (fun x => ∀ l ∈ insert k M, x l = c l * x i) =
        H.filter fun x => x k = c k * x i := by
      ext x
      simp only [H, mem_filter, forall_mem_insert]
      tauto
    rw [e]
    refine toggle (B := {k}) (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨turn_mem _ h1, fun l hl => ?_⟩
      have lk : l ≠ k := fun e => hk (e ▸ hl)
      simpa only [turn, mem_singleton, lk, ik, ite_false] using h2 l hl
    · have h := mem_cube.mp (mem_filter.mp hv).1
      simp only [turn, mem_singleton, ik, ite_false, ite_true]
      exact other_sign (h k) ((hc k).prod (h i))

theorem domain_card : 2^(#F+1) * #(domain F) = 2^(r-1) * (2^#F + 1) := by
  have hs := h.2.2.2.1
  have r1 : 1 ≤ r := by have := h.two; omega
  have twice : #((cube (Fin r)).filter fun x => ∀ f ∈ F, IsSign (f ⬝ᵥ x)) = 2 * #(domain F) :=
    card_half r1 _ fun x g f hf => by rw [dotProduct_neg]; exact (g f hf).opp
  let c : Space r := fun k => if k = j then s i * s j else -(s i * s k)
  have hc : ∀ k, IsSign (c k) := fun k => by
    simp only [c]; split
    · exact (hs i).prod (hs j)
    · exact ((hs i).prod (hs k)).opp
  have slice := ratios_card (i := i) c hc (insert j K) (by simp [h.1, h.2.1])
  have main := side_card h.1 ((hs i).prod (hs j)).opp
  rw [card_cube, Fintype.card_fin] at main
  have split : (cube (Fin r)).filter (fun x => ∀ f ∈ F, IsSign (f ⬝ᵥ x)) =
      side i j (-(s i * s j)) ∪ (cube (Fin r)).filter fun x => ∀ k ∈ insert j K, x k = c k * x i := by
    ext x
    rw [side, mem_union, mem_filter, mem_filter, mem_filter, ← and_or_left]
    refine and_congr_right fun hx => ?_
    exact h.mem_domain (mem_cube.mp hx)
  have disj : Disjoint (side i j (-(s i * s j)))
      ((cube (Fin r)).filter fun x => ∀ k ∈ insert j K, x k = c k * x i) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    have g := (mem_filter.mp hy).2 j (mem_insert_self _ _)
    simp only [c, ite_true] at g
    have hx := mem_cube.mp hx
    exact (other_part (hs i) (hs j) (hx i) (hx j)).mpr g e
  rw [split, card_union_of_disjoint disj] at twice
  rw [card_insert_of_notMem h.2.2.1, ← h.card_eq] at slice
  have two : 2^r = 2 * 2^(r-1) := by rw [← pow_succ', show r-1+1 = r by omega]
  rw [two] at main slice
  set A := #(side i j (-(s i * s j)))
  set B := #((cube (Fin r)).filter fun x => ∀ k ∈ insert j K, x k = c k * x i)
  have a : A = 2^(r-1) := by omega
  have e : 2 * (2^(#F+1) * #(domain F)) = 2 * (2^(r-1) * (2^#F + 1)) := by
    calc 2 * (2^(#F+1) * #(domain F)) = 2^(#F+1) * (2 * #(domain F)) := by ring
      _ = 2^(#F+1) * A + 2^(#F+1) * B := by rw [← twice]; ring
      _ = 2^(#F+1) * 2^(r-1) + 2 * 2^(r-1) := by rw [a, slice]
      _ = _ := by rw [pow_succ]; ring
  omega

theorem domain_large : 2^(r-1) < 2 * #(domain F) := by
  have e := h.domain_card
  have pos : 0 < 2^(r-1) := by positivity
  by_contra no
  have := Nat.mul_le_mul_left (2^#F) (not_lt.mp no)
  rw [pow_succ] at e
  nlinarith only [this, e, pos]

theorem domain_spans : Spans (domain F) := by
  have l := h.domain_large
  by_contra no
  have mem : domain F ∈ ((domain F).powersetCard #(domain F)).filter fun P => ¬ Spans P :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_rfl, rfl⟩, no⟩
  rw [deficient h.two (by omega) F] at mem
  obtain ⟨p, hp, hP⟩ := mem_biUnion.mp mem
  have := card_le_card (mem_powersetCard.mp hP).1
  rw [slice_card h.two (mem_full.mp hp).1] at this
  omega

theorem family : F ∈ families r := by
  refine ⟨fun f hf => ?_, h.domain_spans⟩
  obtain ⟨k, hk, rfl⟩ := h.mem.mp hf
  refine ⟨h.normal hk, fun e => ?_⟩
  obtain ⟨l, e⟩ := mem_axes.mp e
  exact h.not_axis hk l e

theorem swap : Star F j i s K :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1, fun f => by
    rw [h.2.2.2.2 f]
    simp only [add_comm (Pi.single j (s j) : Space r)]⟩

theorem halves_eq (ht : 2 ≤ #F) : halves F = 1 := by
  wlog lt : i < j generalizing i j
  · exact this h.swap (lt_of_le_of_ne (not_lt.mp lt) h.1.symm)
  have hs := h.2.2.2.1
  change #(full F) = 1
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (1 : ℝ) else -1) = -(s i * s j) := by
    rcases ((hs i).prod (hs j)).opp with e | e
    · exact ⟨true, by rw [e]; rfl⟩
    · exact ⟨false, by rw [e]; rfl⟩
  refine card_eq_one.mpr ⟨(i, j, b), eq_singleton_iff_unique_mem.mpr ⟨mem_full.mpr ⟨lt, ?_⟩, fun p hp => ?_⟩⟩
  · intro x hx
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    simp only [hb] at e
    exact mem_filter.mpr ⟨hx, (h.mem_domain (mem_half.mp hx).1).mpr (Or.inl e)⟩
  · by_contra ne
    have hq : slice (i, j, b) ⊆ domain F := by
      intro x hx
      obtain ⟨hx, e⟩ := mem_filter.mp hx
      simp only [hb] at e
      exact mem_filter.mpr ⟨hx, (h.mem_domain (mem_half.mp hx).1).mpr (Or.inl e)⟩
    obtain ⟨lp, hp⟩ := mem_full.mp hp
    have inter := slice_inter h.two lp (q := (i, j, b)) lt ne
    have a := slice_card h.two lp
    have c := slice_card h.two (p := (i, j, b)) lt
    have u := card_le_card (union_subset hp hq)
    have e := card_union_add_card_inter (slice p) (slice (i, j, b))
    rw [show slice p ∩ slice (i, j, b) = (slice p).filter fun x => x ∈ slice (i, j, b) by
      rw [filter_mem_eq_inter]] at e
    have d := h.domain_card
    have even : 2 ∣ 2^(r-1) := dvd_pow_self 2 (by have := h.two; omega)
    have pos : 0 < 2^(r-1) := by positivity
    have large : 4 ≤ 2^#F := by
      calc 4 = 2^2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ht
    -- the domain has at most five eighths of the half-cube
    have small : 8 * #(domain F) ≤ 5 * 2^(r-1) := by
      rw [pow_succ] at d
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^#F by positivity)
      nlinarith only [d, Nat.mul_le_mul_left (2^(r-1)) large]
    omega

end Star
end SignProjection.Spanning
