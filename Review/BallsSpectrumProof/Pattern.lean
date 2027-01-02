module

public import Review.BallsSpectrumProof.Marks
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Evaluating a finite pattern -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc
open scoped Classical

variable {r a b : ℕ}

def nbhd (G : Finset (Fin a × Fin b)) (U : Finset (Fin a)) : Finset (Fin b) := {j | ∃ i ∈ U, (i, j) ∈ G}

/-- Unordered families of k disjoint nonempty groups. -/
def families (a k : ℕ) : Finset (Finset (Finset (Fin a))) :=
  {F | #F = k ∧ (∀ U ∈ F, U.Nonempty) ∧ (F : Set (Finset (Fin a))).PairwiseDisjoint id}

def letter : Option (Fin r) → Fin r → ℕ
  | none => 0
  | some l => Pi.single l 1

lemma letter_inj : Function.Injective (letter (r := r)) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · have := congrFun h l'; simp [letter] at this
  · have := congrFun h l; simp [letter] at this
  · rw [single_inj h]

lemma letter_mem (x : Fin r → ℕ) : x ∈ A r ↔ ∃ c, letter c = x := by
  simp only [A, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some l, rfl⟩
  · rintro ⟨_ | l, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨l, rfl⟩

/-- The rows with letter l. -/
def group (c : Fin a → Option (Fin r)) (l : Fin r) : Finset (Fin a) := {i | c i = some l}

def parts (c : Fin a → Option (Fin r)) : Finset (Finset (Fin a)) := (univ.image (group c)).erase ∅

lemma group_disj (c : Fin a → Option (Fin r)) {l l' : Fin r} (h : l ≠ l') : Disjoint (group c l) (group c l') := by
  rw [disjoint_left]; intro i h1 h2
  have h1 := (mem_filter.mp h1).2; have h2 := (mem_filter.mp h2).2
  rw [h1] at h2; exact h (Option.some_injective _ h2)

lemma sum_parts (c : Fin a → Option (Fin r)) (G : Finset (Fin a × Fin b)) :
    ∑ l, #(nbhd G (group c l)) = ∑ U ∈ parts c, #(nbhd G U) := by
  have e0 : #(nbhd G (∅ : Finset (Fin a))) = 0 := by simp [nbhd]
  have e1 : parts c = (univ.filter fun l => group c l ≠ ∅).image (group c) := by
    ext U; simp only [parts, mem_erase, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨h, l, rfl⟩; exact ⟨l, h, rfl⟩
    · rintro ⟨l, h, rfl⟩; exact ⟨h, l, rfl⟩
  rw [e1, sum_image, sum_filter_of_ne]
  · intro l _ h h'; rw [h'] at h; exact h e0
  · intro l hl l' _ h
    by_contra ne
    have := group_disj c ne
    rw [← h, disjoint_self] at this
    exact (mem_filter.mp hl).2 this

/-- The probability for given row letters. -/
lemma cube_columns (c : Fin a → Option (Fin r)) (G : Finset (Fin a × Fin b)) :
    ∏ j, (#{y ∈ Q r | ∀ i, (j, i) ∈ swp G → y ⬝ᵥ letter (c i) = 0} : ℝ) =
      (2 ^ r) ^ b * (1 / 2) ^ ∑ U ∈ parts c, #(nbhd G U) := by
  let K (j : Fin b) : Finset (Fin r) := {l | j ∈ nbhd G (group c l)}
  have e j : (#{y ∈ Q r | ∀ i, (j, i) ∈ swp G → y ⬝ᵥ letter (c i) = 0} : ℝ) = 2 ^ r * (1 / 2) ^ #(K j) := by
    have : {y ∈ Q r | ∀ i, (j, i) ∈ swp G → y ⬝ᵥ letter (c i) = 0} = {y ∈ Q r | ∀ l ∈ K j, y l = 0} := by
      refine filter_congr fun y _ => ⟨fun h l hl => ?_, fun h i hi => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (mem_filter.mp (mem_filter.mp hl).2).2
        have := h i (mem_swp.mpr h2)
        rw [(mem_filter.mp h1).2] at this; simpa [letter] using this
      · rcases hc : c i with _ | l
        · simp [letter]
        · have := h l (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, i, mem_filter.mpr ⟨mem_univ _, hc⟩, mem_swp.mp hi⟩⟩)
          simpa [letter] using this
    have hK : #(K j) ≤ r := by simpa using card_le_univ (K j)
    rw [this, vanish]; push_cast
    rw [div_pow, one_pow, mul_one_div, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hK]
  simp_rw [e]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← sum_parts]
  congr 2
  simp only [K, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_filter]; congr 1; ext j; simp

/-- Name the groups. -/
def named (F : Finset (Finset (Fin a))) (g : F ↪ Fin r) (i : Fin a) : Option (Fin r) :=
  if h : ∃ U : F, i ∈ U.1 then some (g h.choose) else none

lemma named_some {F : Finset (Finset (Fin a))} (d : (F : Set (Finset (Fin a))).PairwiseDisjoint id) (g : F ↪ Fin r)
    {i : Fin a} (U : F) (hi : i ∈ U.1) : named F g i = some (g U) := by
  have h : ∃ U : F, i ∈ U.1 := ⟨U, hi⟩
  unfold named; rw [dif_pos h]
  have : h.choose = U := by
    by_contra c
    exact disjoint_left.mp (d h.choose.2 U.2 fun e => c (Subtype.ext e)) h.choose_spec hi
  rw [this]

lemma group_named {F : Finset (Finset (Fin a))} (d : (F : Set (Finset (Fin a))).PairwiseDisjoint id) (g : F ↪ Fin r)
    (U : F) : group (named F g) (g U) = U.1 := by
  ext i; simp only [group, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases c : ∃ V : F, i ∈ V.1
    · obtain ⟨V, hV⟩ := c
      rw [named_some d g V hV] at h
      rw [← g.injective (Option.some_injective _ h)]; exact hV
    · unfold named at h; rw [dif_neg c] at h; simp at h
  · intro h; exact named_some d g U h

lemma fiber {F : Finset (Finset (Fin a))} (ne : ∀ U ∈ F, U.Nonempty) (d : (F : Set (Finset (Fin a))).PairwiseDisjoint id) :
    #{c : Fin a → Option (Fin r) | parts c = F} = r.descFactorial #F := by
  have inj : Function.Injective (named (r := r) F) := by
    intro g g' h
    ext U : 1
    obtain ⟨i, hi⟩ := ne U.1 U.2
    have := congrFun h i
    rw [named_some d g U hi, named_some d g' U hi] at this
    exact Option.some_injective _ this
  have : ({c : Fin a → Option (Fin r) | parts c = F} : Finset _) = univ.image (named F) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl
      have ex : ∀ U : parts c, ∃ l, group c l = U.1 := fun U => by
        obtain ⟨-, h⟩ := mem_erase.mp U.2
        obtain ⟨l, -, h⟩ := mem_image.mp h; exact ⟨l, h⟩
      choose g hg using ex
      refine ⟨⟨g, fun U V h => Subtype.ext (by rw [← hg, ← hg, h])⟩, ?_⟩
      funext i
      rcases hc : c i with _ | l
      · unfold named; rw [dif_neg]
        rintro ⟨U, hU⟩
        rw [← hg U] at hU
        rw [(mem_filter.mp hU).2] at hc; simp at hc
      · have mi : i ∈ group c l := mem_filter.mpr ⟨mem_univ _, hc⟩
        have m : group c l ∈ parts c := mem_erase.mpr ⟨ne_empty_of_mem mi, mem_image_of_mem _ (mem_univ _)⟩
        rw [named_some d _ ⟨_, m⟩ mi]
        have : g ⟨_, m⟩ = l := by
          by_contra cc
          have := group_disj c cc
          rw [hg] at this
          exact disjoint_left.mp this mi mi
        exact congrArg some this
    · rintro ⟨g, rfl⟩
      ext U
      simp only [parts, mem_erase, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h, l, rfl⟩
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
        have h2 := (mem_filter.mp hi).2
        by_cases c : ∃ V : F, i ∈ V.1
        · obtain ⟨V, hV⟩ := c
          rw [named_some d g V hV] at h2
          rw [← Option.some_injective _ h2, group_named d]; exact V.2
        · unfold named at h2; rw [dif_neg c] at h2; simp at h2
      · intro h
        exact ⟨(ne U h).ne_empty, g ⟨U, h⟩, group_named d g ⟨U, h⟩⟩
  rw [this, card_image_of_injective _ inj, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

lemma card_family {F : Finset (Finset (Fin a))} (ne : ∀ U ∈ F, U.Nonempty)
    (d : (F : Set (Finset (Fin a))).PairwiseDisjoint id) : #F ≤ a := by
  calc #F = ∑ U ∈ F, 1 := by simp
    _ ≤ ∑ U ∈ F, #U := sum_le_sum fun U hU => card_pos.mpr (ne U hU)
    _ = #(F.biUnion id) := (card_biUnion d).symm
    _ ≤ a := by simpa using card_le_univ (F.biUnion id)

lemma parts_good (c : Fin a → Option (Fin r)) : (∀ U ∈ parts c, U.Nonempty) ∧
    (parts c : Set (Finset (Fin a))).PairwiseDisjoint id := by
  refine ⟨fun U h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1, fun U hU V hV h => ?_⟩
  obtain ⟨l, -, rfl⟩ := mem_image.mp (mem_erase.mp (mem_coe.mp hU)).2
  obtain ⟨l', -, rfl⟩ := mem_image.mp (mem_erase.mp (mem_coe.mp hV)).2
  exact group_disj c fun e => h (by rw [e])

/-- The displayed sum of Section 5.1. -/
theorem finite_sum (G : Finset (Fin a × Fin b)) : compatible (A r) (Q r) G =
    1 / ((r : ℝ) + 1) ^ a * ∑ k ∈ range (min a r + 1), (r.descFactorial k : ℝ) *
      ∑ F ∈ families a k, (1 / 2) ^ ∑ U ∈ F, #(nbhd G U) := by
  have h1 : compatible (A r) (Q r) G = (W (fun _ : Fin a => A r) (fun _ : Fin b => Q r) G : ℝ) /
      ((#(A r) : ℝ) ^ a * (#(Q r) : ℝ) ^ b) := rfl
  let w (F : Finset (Finset (Fin a))) : ℝ := (1 / 2) ^ ∑ U ∈ F, #(nbhd G U)
  have h2 : (W (fun _ : Fin a => A r) (fun _ : Fin b => Q r) G : ℝ) =
      (2 ^ r) ^ b * ∑ c : Fin a → Option (Fin r), w (parts c) := by
    rw [W_swap, W_rows, mul_sum]
    push_cast
    symm
    refine sum_bij (fun c _ i => letter (c i)) (fun c _ => Fintype.mem_piFinset.mpr fun i => (letter_mem _).mpr ⟨_, rfl⟩)
      (fun c _ c' _ h => funext fun i => letter_inj (congrFun h i)) (fun q hq => ?_) fun c _ => (cube_columns c G).symm
    choose c hc using fun i => (letter_mem _).mp (Fintype.mem_piFinset.mp hq i)
    exact ⟨c, mem_univ _, funext hc⟩
  have h3 : ∑ c : Fin a → Option (Fin r), w (parts c) = ∑ k ∈ range (min a r + 1), (r.descFactorial k : ℝ) *
      ∑ F ∈ families a k, w F := by
    let ℱ : Finset (Finset (Finset (Fin a))) := {F | (∀ U ∈ F, U.Nonempty) ∧ (F : Set (Finset (Fin a))).PairwiseDisjoint id}
    have s1 : ∑ c : Fin a → Option (Fin r), w (parts c) = ∑ F ∈ ℱ, (r.descFactorial #F : ℝ) * w F := by
      rw [← sum_fiberwise_of_maps_to (t := ℱ) (g := parts) fun c _ => mem_filter.mpr ⟨mem_univ _, parts_good c⟩]
      refine sum_congr rfl fun F hF => ?_
      have hF := (mem_filter.mp hF).2
      rw [sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2], sum_const, fiber hF.1 hF.2, nsmul_eq_mul]
    have s2 : ∑ F ∈ ℱ, (r.descFactorial #F : ℝ) * w F = ∑ F ∈ ℱ.filter (#· ≤ r), (r.descFactorial #F : ℝ) * w F := by
      symm; refine sum_filter_of_ne fun F _ h => ?_
      by_contra c
      rw [Nat.descFactorial_of_lt (by omega)] at h; simp at h
    rw [s1, s2, ← sum_fiberwise_of_maps_to (t := range (min a r + 1)) (g := card) fun F hF => ?_]
    · refine sum_congr rfl fun k hk => ?_
      have : (ℱ.filter (#· ≤ r)).filter (fun F => #F = k) = families a k := by
        ext F; simp only [ℱ, families, mem_filter, mem_univ, true_and]
        have := mem_range.mp hk
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1⟩
        · rintro ⟨h3, h1⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      rw [this, mul_sum]
      exact sum_congr rfl fun F hF => by rw [(mem_filter.mp hF).2.1]
    · obtain ⟨h1, h2⟩ := mem_filter.mp hF
      have h1 := (mem_filter.mp h1).2
      have := card_family h1.1 h1.2
      exact mem_range.mpr (by omega)
  rw [h1, h2, h3, card_A, card_Q]
  push_cast
  field_simp
  rfl

/-- Deleting lines outright: e and f list the unmarked rows and columns. -/
theorem delete {S T : Finset (Fin r → ℕ)} (h : Alph S T) (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b))
    {a' b' : ℕ} (e : Fin a' → Fin a) (f : Fin b' → Fin b) (he : Function.Injective e) (hf : Function.Injective f)
    (re : ∀ i, i ∉ R ↔ ∃ i', e i' = i) (rf : ∀ j, j ∉ C ↔ ∃ j', f j' = j) :
    mc S T G R C = (1 / (#S : ℝ)) ^ #R * (1 / (#T : ℝ)) ^ #C *
      compatible S T (univ.filter fun p : Fin a' × Fin b' => (e p.1, f p.2) ∈ G) := by
  have : rest G R C = place (univ.filter fun p : Fin a' × Fin b' => (e p.1, f p.2) ∈ G) e f := by
    ext ⟨i, j⟩
    simp only [mem_rest, re, rf, place, mem_image, mem_filter, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, ⟨i', rfl⟩, j', rfl⟩; exact ⟨i', j', h, rfl, rfl⟩
    · rintro ⟨i', j', h, rfl, rfl⟩; exact ⟨h, ⟨i', rfl⟩, j', rfl⟩
  rw [price h, this, compat_place h _ he hf]

/-- Sets of vertices containing no edge. -/
def indep (G : Finset (Fin a × Fin b)) : Finset (Finset (Fin a) × Finset (Fin b)) :=
  {s | ∀ e ∈ G, ¬ (e.1 ∈ s.1 ∧ e.2 ∈ s.2)}

theorem radius_one (G : Finset (Fin a × Fin b)) : P 1 G = #(indep G) / 2 ^ (a + b) := by
  have two (x : Fin 1 → ℕ) : x ∈ A 1 ↔ x 0 = 0 ∨ x 0 = 1 := by
    simp only [A, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact .inl rfl
      · right; rw [Subsingleton.elim l 0]; simp
    · rintro (h | h)
      · left; funext l; rw [Subsingleton.elim l 0, h]; rfl
      · refine .inr ⟨0, ?_⟩; funext l; rw [Subsingleton.elim l 0, h]; simp
  have eq : A 1 = Q 1 := by
    ext x; rw [two]; simp [Q, Fintype.mem_piFinset]
  have key : #{p ∈ Fintype.piFinset (fun _ : Fin a => A 1) ×ˢ Fintype.piFinset (fun _ : Fin b => A 1) |
      ∀ e ∈ G, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} = #(indep G) := by
    let g : (Finset (Fin a) × Finset (Fin b)) → (Fin a → Fin 1 → ℕ) × (Fin b → Fin 1 → ℕ) := fun s =>
      (fun i _ => if i ∈ s.1 then 1 else 0, fun j _ => if j ∈ s.2 then 1 else 0)
    symm
    refine card_bij (fun s _ => g s) (fun s hs => ?_) (fun s _ t _ h => ?_) fun p hp => ?_
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, fun e he => ?_⟩
      · rw [Fintype.mem_piFinset]; intro i; rw [two]; simp only [g]; split_ifs <;> simp
      · rw [Fintype.mem_piFinset]; intro i; rw [two]; simp only [g]; split_ifs <;> simp
      · have := (mem_filter.mp hs).2 e he
        simp only [g, dotProduct, univ_unique, sum_singleton]
        by_cases c1 : e.1 ∈ s.1
        · by_cases c2 : e.2 ∈ s.2
          · exact absurd ⟨c1, c2⟩ this
          · simp [c2]
        · simp [c1]
    · refine Prod.ext ?_ ?_
      · ext i; have := congrFun (congrFun (congrArg Prod.fst h) i) 0; simp only [g] at this
        by_cases c1 : i ∈ s.1 <;> by_cases c2 : i ∈ t.1 <;> simp [c1, c2] at this ⊢
      · ext i; have := congrFun (congrFun (congrArg Prod.snd h) i) 0; simp only [g] at this
        by_cases c1 : i ∈ s.2 <;> by_cases c2 : i ∈ t.2 <;> simp [c1, c2] at this ⊢
    · obtain ⟨h1, h2⟩ := mem_filter.mp hp
      obtain ⟨h1, h3⟩ := mem_product.mp h1
      rw [Fintype.mem_piFinset] at h1 h3
      refine ⟨(({i | p.1 i 0 = 1} : Finset (Fin a)), ({j | p.2 j 0 = 1} : Finset (Fin b))), mem_filter.mpr ⟨mem_univ _, fun e he c => ?_⟩, Prod.ext ?_ ?_⟩
      · have := h2 e he
        rw [dotProduct, univ_unique, sum_singleton] at this
        rw [show (default : Fin 1) = 0 from rfl, (mem_filter.mp c.1).2, (mem_filter.mp c.2).2] at this
        simp at this
      · funext i l; rw [Subsingleton.elim l 0]
        rcases (two _).mp (h1 i) with h | h <;> simp [g, h]
      · funext i l; rw [Subsingleton.elim l 0]
        rcases (two _).mp (h3 i) with h | h <;> simp [g, h]
  unfold P compatible
  rw [← eq, key, card_A, pow_add]
  norm_num

end BallsSpec
