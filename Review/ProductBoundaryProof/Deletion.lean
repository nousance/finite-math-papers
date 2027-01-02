module

public import Review.ProductBoundaryProof.Supports

@[expose] public section

/-! # How many columns may be omitted -/

noncomputable section
namespace SignProjection.Boundary

open Set SignProjection.Front SignProjection.Reconstruct SignProjection.Quota
open scoped Classical

/-! ## Words without universal vertices -/

theorem mem_cube_family (n : ℕ) {D : Finset ℕ} :
    D ∈ family (List.replicate n false) ↔ D ⊆ Finset.range n := by
  rw [family, mem_cliqueSets, List.length_replicate]
  refine and_iff_left_of_imp fun s v hv u hu ne => ⟨ne, fun k => ?_⟩
  have k : (List.replicate n false)[max v u]? = some true := k.2
  rw [List.getElem?_replicate] at k
  split_ifs at k; simp at k

theorem cube_card (n : ℕ) : (family (List.replicate n false)).card = 2^n := by
  have : family (List.replicate n false) = (Finset.range n).powerset := by
    ext D; rw [mem_cube_family, Finset.mem_powerset]
  rw [this, Finset.card_powerset, Finset.card_range]

/-- One of the functions `0`, `1`, `x_j`, `1 - x_j`, the constants for `j = n`. -/
def half (n j : ℕ) (z : Bool) : Finset (Finset ℕ) :=
  (family (List.replicate n false)).filter fun D => (decide (j ∈ D) ^^ z) = true

def cross (n j : ℕ) (z : Bool) : Finset (Finset ℕ) :=
  half n j z ∪ (family (List.replicate n false) \ half n j z).image (insert n)

theorem mem_cross {n j : ℕ} {z : Bool} {D : Finset ℕ} (hD : D ⊆ Finset.range n) :
    (D ∈ cross n j z ↔ (decide (j ∈ D) ^^ z) = true) ∧
      (insert n D ∈ cross n j z ↔ ¬ (decide (j ∈ D) ^^ z) = true) := by
  have nD : n ∉ D := fun k => Finset.notMem_range_self (hD k)
  have fD := (mem_cube_family n).2 hD
  constructor
  · rw [cross, Finset.mem_union, half, Finset.mem_filter]
    constructor
    · rintro (k | k)
      · exact k.2
      · obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 k
        exact absurd (Finset.mem_insert_self _ _) nD
    · exact fun k => .inl ⟨fD, k⟩
  · rw [cross, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (k | ⟨C, hC, e⟩)
      · have := (mem_cube_family n).1 (Finset.mem_filter.1 k).1 (Finset.mem_insert_self _ _)
        exact absurd this Finset.notMem_range_self
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hC
        have nC : n ∉ C := fun k => Finset.notMem_range_self ((mem_cube_family n).1 h1 k)
        have : C = D := by rw [← Finset.erase_insert nC, e, Finset.erase_insert nD]
        subst this
        exact fun k => h2 (Finset.mem_filter.2 ⟨h1, k⟩)
    · intro k
      exact .inr ⟨D, Finset.mem_sdiff.2 ⟨fD, fun q => k (Finset.mem_filter.1 q).2⟩, rfl⟩

/-- An affine function with two opposite values on the cube. -/
theorem two_values {n : ℕ} {c : Affine} {g : ℝ} (hg : g ≠ 0)
    (h : ∀ D ⊆ Finset.range n, eval c D = 0 ∨ eval c D = g) :
    ∃ j ≤ n, ∃ z : Bool, ∀ D ⊆ Finset.range n,
      (eval c D ≠ 0 ↔ (decide (j ∈ D) ^^ z) = true) := by
  have h0 : c.1 = 0 ∨ c.1 = g := by simpa [eval] using h ∅ (Finset.empty_subset _)
  have h1 (i : ℕ) (hi : i < n) : c.1 + c.2 i = 0 ∨ c.1 + c.2 i = g := by
    simpa [eval] using h {i} (by simpa using hi)
  have h2 (i j : ℕ) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
      c.1 + (c.2 i + c.2 j) = 0 ∨ c.1 + (c.2 i + c.2 j) = g := by
    have := h {i, j} (by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simpa)
    rwa [eval, Finset.sum_pair ne] at this
  have sum (D : Finset ℕ) {t : ℝ} (j : ℕ) (hj : c.2 j = t) (o : ∀ i ∈ D, i ≠ j → c.2 i = 0) :
      eval c D = c.1 + if j ∈ D then t else 0 := by
    rw [eval]
    congr 1
    split_ifs with k
    · rw [Finset.sum_eq_single_of_mem j k o, hj]
    · exact Finset.sum_eq_zero fun i hi => o i hi fun e => k (e ▸ hi)
  by_cases all : ∀ i < n, c.2 i = 0
  · have v : ∀ D ⊆ Finset.range n, eval c D = c.1 := fun D hD => by
      rw [eval, Finset.sum_eq_zero fun i hi => all i (Finset.mem_range.1 (hD hi)), add_zero]
    have out : ∀ D ⊆ Finset.range n, n ∉ D := fun D hD k => Finset.notMem_range_self (hD k)
    rcases h0 with k | k
    · exact ⟨n, le_rfl, false, fun D hD => by rw [v D hD, k]; simp [out D hD]⟩
    · exact ⟨n, le_rfl, true, fun D hD => by rw [v D hD, k]; simp [out D hD, hg]⟩
  · push Not at all
    obtain ⟨j, hj, nz⟩ := all
    have only : ∀ i < n, i ≠ j → c.2 i = 0 := by
      intro i hi ne
      by_contra ni
      have a := h1 i hi
      have b := h1 j hj
      have p := h2 i j hi hj ne
      rcases h0 with k | k
      · rw [k, zero_add] at a b p
        have a := a.resolve_left ni
        have b := b.resolve_left nz
        rw [a, b] at p
        rcases p with p | p
        · exact hg (by linarith)
        · exact hg (by linarith)
      · have a := a.resolve_right fun z => ni (by linarith)
        have b := b.resolve_right fun z => nz (by linarith)
        rcases p with p | p
        · exact hg (by linarith)
        · exact hg (by linarith)
    have value : ∀ D ⊆ Finset.range n, eval c D = c.1 + if j ∈ D then c.2 j else 0 :=
      fun D hD => sum D j rfl fun i hi ne => only i (Finset.mem_range.1 (hD hi)) ne
    rcases h0 with k | k
    · refine ⟨j, hj.le, false, fun D hD => ?_⟩
      rw [value D hD, k, zero_add]
      by_cases q : j ∈ D <;> simp [q, nz]
    · refine ⟨j, hj.le, true, fun D hD => ?_⟩
      have b := (h1 j hj).resolve_right fun z => nz (by linarith)
      rw [value D hD]
      by_cases q : j ∈ D
      · simp only [q, if_true, decide_true]; simp [b]
      · simp only [q, if_false, decide_false, add_zero, k]; simp [hg]

theorem least_cube (n : ℕ) : Least (List.replicate (n+1) false) (2^n) ((n+1)*(n+2)) := by
  induction n with
  | zero =>
    refine ⟨fun c hc => Finset.card_pos.2 (support_nonempty hc), ?_⟩
    have fam : ∀ D : Finset ℕ, D ∈ family (List.replicate (0+1) false) ↔ D = ∅ ∨ D = {0} := by
      intro D
      rw [mem_cube_family, Finset.range_one, Finset.subset_singleton_iff]
    have : smallest (List.replicate (0+1) false) (2^0) = {{∅}, {{0}}} := by
      ext A
      rw [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨card, c, -, rfl⟩
        obtain ⟨D, hD⟩ := Finset.card_eq_one.1 card
        have := (fam D).1 (support_sub _ c (hD ▸ Finset.mem_singleton_self D))
        rw [hD]
        rcases this with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · rintro (rfl | rfl)
        · refine ⟨rfl, (1, fun _ => -1), .inl one_ne_zero, ?_⟩
          ext D
          rw [support, Finset.mem_filter, fam, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, k⟩
            · rfl
            · simp [eval] at k
          · rintro rfl; simp [eval]
        · refine ⟨rfl, (0, fun _ => 1), .inr ⟨0, by simp, one_ne_zero⟩, ?_⟩
          ext D
          rw [support, Finset.mem_filter, fam, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, k⟩
            · simp [eval] at k
            · rfl
          · rintro rfl; simp [eval]
    rw [this, ncard_pair]
    intro e
    have := Finset.singleton_injective e
    exact absurd this.symm (Finset.singleton_ne_empty 0)
  | succ n ih =>
    set w := List.replicate (n+1) false with hw
    have lw : w.length = n+1 := by simp [hw]
    have e : List.replicate (n+1+1) false = w ++ [false] := List.replicate_succ'
    have card : (family w).card = 2 * 2^n := by rw [hw, cube_card, pow_succ]; ring
    have sub : ∀ D ⊆ Finset.range (n+1), D ∈ family w := fun D hD => (mem_cube_family _).2 hD
    rw [e, pow_succ']
    have low : ∀ c, NonZero (w ++ [false]).length c →
        2 * 2^n ≤ (support (w ++ [false]) c).card := by
      intro c nz
      by_cases z : c.2 w.length = 0
      · rw [support_lift z, lift_card (support_sub w c)]
        refine Nat.mul_le_mul_left 2 (ih.1 c ?_)
        rcases nz with y | ⟨i, hi, y⟩
        · exact .inl y
        · refine .inr ⟨i, ?_, y⟩
          rw [List.length_append, List.length_singleton] at hi
          have : i ≠ w.length := by rintro rfl; exact y z
          omega
      · have := (support_large z).1; omega
    refine ⟨low, ?_⟩
    let B : Finset (Finset (Finset ℕ)) :=
      ((Finset.range (n+2)) ×ˢ (Finset.univ : Finset Bool)).image fun p => cross (n+1) p.1 p.2
    have cB : B.card = 2 * (n+2) := by
      rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
      · simp [mul_comm]
      · rintro ⟨j, z⟩ hj ⟨j', z'⟩ hj' q
        have q : cross (n+1) j z = cross (n+1) j' z' := q
        have a := (mem_cross (j := j) (z := z) (Finset.empty_subset (Finset.range (n+1)))).1
        rw [q, (mem_cross (Finset.empty_subset _)).1] at a
        have zz : z = z' := by
          simpa using (Bool.eq_iff_iff.2 a).symm
        subst zz
        have key : ∀ i < n+1, (decide (j ∈ ({i} : Finset ℕ)) ^^ z) =
            (decide (j' ∈ ({i} : Finset ℕ)) ^^ z) := by
          intro i hi
          have s : ({i} : Finset ℕ) ⊆ Finset.range (n+1) := by simpa using hi
          have a := (mem_cross (j := j) (z := z) s).1
          rw [q, (mem_cross s).1] at a
          exact (Bool.eq_iff_iff.2 a).symm
        have hj := (Finset.mem_product.1 (Finset.mem_coe.1 hj)).1
        have hj' := (Finset.mem_product.1 (Finset.mem_coe.1 hj')).1
        rw [Finset.mem_range] at hj hj'
        have : j = j' := by
          by_contra ne
          by_cases k : j < n+1
          · have := key j k
            simp [Ne.symm ne] at this
          · have := key j' (by omega)
            simp [ne] at this
        rw [this]
    have eq : smallest (w ++ [false]) (2 * 2^n) = lift w.length '' smallest w (2^n) ∪ B := by
      rw [lift_smallest]
      ext A
      rw [mem_union]
      constructor
      · rintro ⟨ca, c, nz, rfl⟩
        by_cases z : c.2 w.length = 0
        · exact .inl ⟨ca, c, nz, z, rfl⟩
        · right
          have dich := (support_large z).2 (by rw [ca, card])
          obtain ⟨j, hj, t, ht⟩ := two_values (n := n+1) (c := c) (neg_ne_zero.2 z)
            fun D hD => dich D (sub D hD)
          refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(j, t), by
            simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]; omega, ?_⟩)
          ext D
          by_cases k : n+1 ∈ D
          · obtain ⟨C, hC, rfl⟩ : ∃ C, n+1 ∉ C ∧ insert (n+1) C = D :=
              ⟨D.erase (n+1), Finset.notMem_erase _ _, Finset.insert_erase k⟩
            by_cases s : C ⊆ Finset.range (n+1)
            · change _ ∈ cross (n+1) j t ↔ _
              rw [(mem_cross s).2, ← ht C s, not_not, support, Finset.mem_filter,
                family_isolated, ← lw, eval_insert (sub C s)]
              have d := dich C (sub C s)
              constructor
              · intro q
                rw [q]
                exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (sub C s)), by
                  rwa [zero_add]⟩
              · rintro ⟨-, q⟩
                exact d.resolve_right fun r => q (by rw [r]; ring)
            · refine iff_of_false (fun q => s ?_) fun q => s ?_
              · have q : insert (n+1) C ∈ cross (n+1) j t := q
                rcases Finset.mem_union.1 q with q | q
                · have := (mem_cube_family _).1 (Finset.mem_filter.1 q).1 (Finset.mem_insert_self _ _)
                  exact absurd this Finset.notMem_range_self
                · obtain ⟨C', hC', e'⟩ := Finset.mem_image.1 q
                  have f := (mem_cube_family _).1 (Finset.mem_sdiff.1 hC').1
                  have : C' = C := by
                    rw [← Finset.erase_insert (fun k => Finset.notMem_range_self (f k)), e',
                      Finset.erase_insert hC]
                  rwa [← this]
              · have q := support_sub _ _ q
                intro i hi
                have := family_sub q (Finset.mem_insert_of_mem hi)
                rw [List.length_append, List.length_singleton, lw] at this
                have : i ≠ n+1 := by rintro rfl; exact hC hi
                rw [Finset.mem_range]; omega
          · by_cases s : D ⊆ Finset.range (n+1)
            · change _ ∈ cross (n+1) j t ↔ _
              rw [(mem_cross s).1, ← ht D s, support, Finset.mem_filter, family_isolated]
              exact ⟨fun q => ⟨Finset.mem_union_left _ (sub D s), q⟩, fun q => q.2⟩
            · refine iff_of_false (fun q => s ?_) fun q => s ?_
              · have q : D ∈ cross (n+1) j t := q
                rcases Finset.mem_union.1 q with q | q
                · exact (mem_cube_family _).1 (Finset.mem_filter.1 q).1
                · obtain ⟨C', -, rfl⟩ := Finset.mem_image.1 q
                  exact absurd (Finset.mem_insert_self _ _) k
              · have q := support_sub _ _ q
                intro i hi
                have := family_sub q hi
                rw [List.length_append, List.length_singleton, lw] at this
                have : i ≠ n+1 := by rintro rfl; exact k hi
                rw [Finset.mem_range]; omega
      · rintro (⟨ca, c, nz, -, rfl⟩ | hA)
        · exact ⟨ca, c, nz, rfl⟩
        · obtain ⟨⟨j, z⟩, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
          have hj := (Finset.mem_product.1 hj).1
          rw [Finset.mem_range] at hj
          change _ ∈ smallest _ _
          let c : Affine := (if z = true then 1 else 0, fun i =>
            if i = n+1 then -1 else if i = j then (if z = true then -1 else 1) else 0)
          have val : ∀ D ⊆ Finset.range (n+1), eval c D =
              if (decide (j ∈ D) ^^ z) = true then 1 else 0 := by
            intro D hD
            have o : ∀ i ∈ D, i ≠ n+1 := fun i hi => by
              have := Finset.mem_range.1 (hD hi); omega
            have : ∑ i ∈ D, c.2 i = if j ∈ D then (if z = true then (-1 : ℝ) else 1) else 0 := by
              rw [← Finset.sum_ite_eq' D j (fun _ => if z = true then (-1 : ℝ) else 1)]
              exact Finset.sum_congr rfl fun i hi => if_neg (o i hi)
            rw [eval, this]
            change (if z = true then (1 : ℝ) else 0) + _ = _
            cases z <;> by_cases k : j ∈ D <;> simp [k]
          have new : c.2 w.length = -1 := by
            change (if w.length = n+1 then (-1 : ℝ) else _) = _; rw [if_pos lw]
          have supp : support (w ++ [false]) c = cross (n+1) j z := by
            ext D
            by_cases k : n+1 ∈ D
            · obtain ⟨C, hC, rfl⟩ : ∃ C, n+1 ∉ C ∧ insert (n+1) C = D :=
                ⟨D.erase (n+1), Finset.notMem_erase _ _, Finset.insert_erase k⟩
              rw [support, Finset.mem_filter]
              by_cases s : C ⊆ Finset.range (n+1)
              · rw [(mem_cross s).2]
                have m : insert (n+1) C ∈ family (w ++ [false]) := by
                  rw [family_isolated, lw]
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (sub C s))
                rw [and_iff_right m, ← lw, eval_insert (sub C s), new, val C s]
                split_ifs with q <;> simp [q]
              · refine iff_of_false (fun q => s ?_) fun q => s ?_
                · intro i hi
                  have := family_sub q.1 (Finset.mem_insert_of_mem hi)
                  rw [List.length_append, List.length_singleton, lw] at this
                  have : i ≠ n+1 := by rintro rfl; exact hC hi
                  rw [Finset.mem_range]; omega
                · rcases Finset.mem_union.1 q with q | q
                  · have := (mem_cube_family _).1 (Finset.mem_filter.1 q).1 (Finset.mem_insert_self _ _)
                    exact absurd this Finset.notMem_range_self
                  · obtain ⟨C', hC', e'⟩ := Finset.mem_image.1 q
                    have f := (mem_cube_family _).1 (Finset.mem_sdiff.1 hC').1
                    have : C' = C := by
                      rw [← Finset.erase_insert (fun k => Finset.notMem_range_self (f k)), e',
                        Finset.erase_insert hC]
                    rwa [← this]
            · rw [support, Finset.mem_filter]
              by_cases s : D ⊆ Finset.range (n+1)
              · rw [(mem_cross s).1, family_isolated, and_iff_right (Finset.mem_union_left _ (sub D s)),
                  val D s]
                split_ifs with q <;> simp [q]
              · refine iff_of_false (fun q => s ?_) fun q => s ?_
                · intro i hi
                  have := family_sub q.1 hi
                  rw [List.length_append, List.length_singleton, lw] at this
                  have : i ≠ n+1 := by rintro rfl; exact k hi
                  rw [Finset.mem_range]; omega
                · rcases Finset.mem_union.1 q with q | q
                  · exact (mem_cube_family _).1 (Finset.mem_filter.1 q).1
                  · obtain ⟨C', -, rfl⟩ := Finset.mem_image.1 q
                    exact absurd (Finset.mem_insert_self _ _) k
          refine ⟨?_, c, .inr ⟨w.length, by simp, by rw [new]; norm_num⟩, supp⟩
          have hs : half (n+1) j z ⊆ family w := Finset.filter_subset _ _
          rw [cross, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, ← card,
            Finset.card_sdiff_of_subset hs]
          · have := Finset.card_le_card hs
            change (half (n+1) j z).card + ((family w).card - _) = _
            change (half (n+1) j z).card ≤ _ at this
            omega
          · intro D hD D' hD' e
            rw [← lw] at e
            exact insert_inj (Finset.mem_sdiff.1 hD).1 (Finset.mem_sdiff.1 hD').1 e
          · rw [Finset.disjoint_left]
            intro D hD k
            obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 k
            have := (mem_cube_family _).1 (hs hD) (Finset.mem_insert_self _ _)
            exact Finset.notMem_range_self this
    have disj : Disjoint (lift w.length '' smallest w (2^n)) (B : Set (Finset (Finset ℕ))) := by
      rw [disjoint_left]
      rintro _ ⟨A, ⟨-, c, -, rfl⟩, rfl⟩ hB
      obtain ⟨⟨j, z⟩, -, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
      have e : cross (n+1) j z = lift w.length (support w c) := e
      have h1 := (mem_lift (support_sub w c) (sub ∅ (Finset.empty_subset _)))
      have h2 := mem_cross (j := j) (z := z) (Finset.empty_subset (Finset.range (n+1)))
      rw [← e, lw] at h1
      have := h1.1.trans h1.2.symm
      rw [h2.1, h2.2] at this
      tauto
    rw [eq, ncard_union_eq disj ((smallest_finite w _).image _) B.finite_toSet,
      (lift_injOn _).ncard_image, ih.2, ncard_coe_finset, cB]
    ring

end SignProjection.Boundary
