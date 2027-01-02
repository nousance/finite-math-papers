module

public import Review.CorankLowProof.Graph
public import Review.CorankLowProof.PairFamily

@[expose] public section

/-! # The graph with one vertex joined to all others -/

noncomputable section
namespace CorankLow

open Finset Matrix
open FiniteMath.Verification.ProductSplit (Stable Clique)
open scoped Classical

variable {m n h : ℕ}

def basePair (h : ℕ) : Fin h × Bool ≃ Fin (2*h) := Fintype.equivFinOfCardEq (by simp [mul_comm])

/-- One arrangement of the pairs. -/
def base (h : ℕ) : Pairing h := (basePair h, fun a => ((basePair h).symm a).2)

/-- The clique with the given vertex outside the centre. -/
def slot (z : Fin h) (x : Fin h × Bool) : Finset (Fin h) :=
  (if x.1 = z then ∅ else {x.1}) ∪ if x.2 then {z} else ∅

theorem slot_clique (hh : 0 < h) (E : Fin 1 → Fin h → Bool) (D : Clique (std 1 E)) :
    ∃ x, D.1 = slot ⟨0, hh⟩ x := by
  set z : Fin h := ⟨0, hh⟩ with hzd
  have pos {j : Fin h} (hj : j ≠ z) : 1 ≤ j.val := by
    by_contra no
    exact hj (Fin.ext (by change j.val = 0; omega))
  obtain ⟨D, cl⟩ := D
  have one {i j : Fin h} (hi : i ∈ D) (hj : j ∈ D) (iz : i ≠ z) (jz : j ≠ z) : i = j := by
    by_contra ne
    obtain ⟨-, c | ⟨-, c, -⟩ | ⟨-, c, -⟩⟩ := cl i hi j hj ne
    · have := pos iz; omega
    · have := pos iz; omega
    · have := pos jz; omega
  by_cases e : ∃ i ∈ D, i ≠ z
  · obtain ⟨i, hi, iz⟩ := e
    refine ⟨(i, decide (z ∈ D)), ?_⟩
    ext j
    by_cases hz : z ∈ D
    · simp only [slot, iz, ite_false, hz, decide_true, ite_true, mem_union, mem_singleton]
      constructor
      · intro hj
        by_cases jz : j = z
        · exact Or.inr jz
        · exact Or.inl (one hj hi jz iz)
      · rintro (rfl | rfl) <;> assumption
    · simp only [slot, iz, ite_false, hz, decide_false, union_empty, mem_singleton,
        Bool.false_eq_true]
      constructor
      · intro hj
        exact one hj hi (fun q => hz (q ▸ hj)) iz
      · rintro rfl; assumption
  · push Not at e
    refine ⟨(z, decide (z ∈ D)), ?_⟩
    ext j
    by_cases hz : z ∈ D
    · simp only [slot, hz, decide_true, ite_true, empty_union, mem_singleton]
      exact ⟨e j, fun q => q ▸ hz⟩
    · simp only [slot, hz, decide_false, ite_true, empty_union, Bool.false_eq_true, ite_false,
        notMem_empty, iff_false]
      exact fun hj => hz (e j hj ▸ hj)

theorem star (hh : 0 < h) {E : Fin 1 → Fin h → Bool} (hE : ∀ j : Fin h, 1 ≤ j.val → E 0 j = true)
    {x : Rows m n} (hx : Built x (bd (std 1 E))) :
    ∃ (ψ : Fin n → Fin (2*h)) (t : Fin n → Bool) (V : Fin (2*h) → Fin m → Bool),
      tr x = build ψ t V ∧ ∀ i, tr V i ∈ All (base h) := by
  set z : Fin h := ⟨0, hh⟩ with hzd
  obtain ⟨f, g, s, t, hx⟩ := hx
  choose φ hφ using slot_clique hh E
  refine ⟨fun j => basePair h (φ (g j)), t, fun p i => xor (s i)
    (!(decide (Disjoint (f i).1 (slot z ((basePair h).symm p))))), ?_, fun i => ?_⟩
  · funext j i
    change x i j = xor (t j) (xor (s i) (!(decide (Disjoint (f i).1
      (slot z ((basePair h).symm (basePair h (φ (g j)))))))))
    rw [hx, Equiv.symm_apply_apply, ← hφ, bd_apply]
    generalize (!(decide (Disjoint (f i).1 (g j).1))) = w
    cases s i <;> cases t j <;> cases w <;> rfl
  · obtain ⟨R, hR⟩ : ∃ R, (f i).1 = R := ⟨_, rfl⟩
    have st := (f i).2
    rw [hR] at st
    by_cases hz : z ∈ R
    · have eR : R = {z} := by
        ext j
        rw [mem_singleton]
        refine ⟨fun hj => ?_, fun q => q ▸ hz⟩
        by_contra ne
        have p : 1 ≤ j.val := by
          by_contra no
          exact ne (Fin.ext (by change j.val = 0; omega))
        exact st z hz j hj ⟨fun q => ne q.symm, Or.inr (Or.inl ⟨p, Nat.one_pos, hE j p⟩)⟩
      refine mem_union_right _ (mem_Exc.2 ⟨s i, funext fun p => ?_⟩)
      change xor (s i) (!(decide (Disjoint (f i).1 (slot z ((basePair h).symm p))))) =
        xor (s i) ((basePair h).symm p).2
      rw [hR]
      generalize (basePair h).symm p = y
      obtain ⟨k, b⟩ := y
      dsimp only
      have key : Disjoint R (slot z (k, b)) ↔ b = false := by
        rw [eR, disjoint_singleton_left]
        cases b
        · by_cases kz : k = z
          · simp [slot, kz]
          · simp [slot, kz, Ne.symm kz]
        · simp [slot]
      simp only [key]
      cases b <;> simp
    · refine mem_union_left _ (mem_Ord.2 fun k => ?_)
      have key (b : Bool) : Disjoint (f i).1 (slot z (k, b)) ↔ Disjoint R (if k = z then ∅ else {k}) := by
        rw [hR]
        dsimp only [slot]
        rw [disjoint_union_right]
        cases b
        · simp
        · simp [hz]
      change xor ((basePair h).symm (basePair h (k, true))).2
          (xor (s i) (!(decide (Disjoint (f i).1 (slot z ((basePair h).symm (basePair h (k, true)))))))) =
        !(xor ((basePair h).symm (basePair h (k, false))).2
          (xor (s i) (!(decide (Disjoint (f i).1 (slot z ((basePair h).symm (basePair h (k, false)))))))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [key]
      cases s i <;> simp

/-- Arrays with fewer rows types than slots. -/
def Miss (h n m : ℕ) : Finset (Rows n m) := univ.filter fun y =>
  ∃ (ψ : Fin n → Fin (2*h)) (t : Fin n → Bool) (V : Fin (2*h) → Fin m → Bool),
    ¬ Function.Surjective ψ ∧ y = build ψ t V ∧ ∀ i, tr V i ∈ All (base h)

theorem star_cases (hh : 0 < h) {E : Fin 1 → Fin h → Bool}
    (hE : ∀ j : Fin h, 1 ≤ j.val → E 0 j = true) {x : Rows m n} (hx : Built x (bd (std 1 E)))
    (rk : (mat x).rank = h + 1) : tr x ∈ famJ h n m ∨ tr x ∈ Miss h n m := by
  obtain ⟨ψ, t, V, e, all⟩ := star hh hE hx
  by_cases sur : Function.Surjective ψ
  · refine Or.inl (mem_fam.2 ⟨ψ, t, V, mem_filter.2 ⟨mem_univ _, base h, all, ?_⟩, sur, e⟩)
    by_contra! no
    have le : colSpan V ≤ spanOf (Ord (base h)) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact mem_spanOf ((mem_union.1 (all i)).resolve_right (no i)))
    have := Submodule.finrank_mono le
    rw [Ord_finrank, ← rank_cols] at this
    have q := rank_build_le ψ t V
    rw [← e, rank_tr, rk] at q
    omega
  · exact Or.inr (mem_filter.2 ⟨mem_univ _, ψ, t, V, sur, e, all⟩)

theorem not_onto (t a : ℕ) :
    #(univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f) ≤ a * (a-1)^t := by
  have hsub : (univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f) ⊆
      univ.biUnion fun j : Fin a => Fintype.piFinset fun _ : Fin t => univ.erase j := by
    intro f hf
    have := (mem_filter.mp hf).2
    unfold Function.Surjective at this
    push Not at this
    obtain ⟨j, hj⟩ := this
    exact mem_biUnion.mpr ⟨j, mem_univ _, Fintype.mem_piFinset.mpr fun i =>
      mem_erase.mpr ⟨hj i, mem_univ _⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans_eq ?_)
  simp [Fintype.card_piFinset, card_erase_of_mem]

theorem Miss_card (hh : 0 < h) : #(Miss h n m) ≤ 2*h * (2*h-1)^n * (2^n * (2^h+2)^m) := by
  let S := (univ.filter fun f : Fin n → Fin (2*h) => ¬ Function.Surjective f) ×ˢ
    ((univ : Finset (Fin n → Bool)) ×ˢ
      (univ.filter fun V : Fin (2*h) → Fin m → Bool => ∀ i, tr V i ∈ All (base h)))
  have sub : Miss h n m ⊆ S.image fun z => build z.1 z.2.1 z.2.2 := by
    intro y hy
    obtain ⟨ψ, t, V, ns, e, all⟩ := (mem_filter.1 hy).2
    exact mem_image.2 ⟨(ψ, t, V), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ns⟩,
      mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, all⟩⟩⟩, e.symm⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product, card_product]
  refine Nat.mul_le_mul (not_onto _ _) (Nat.mul_le_mul (by simp) (le_of_eq ?_))
  have e := cols_card (n := m) fun C => ∀ j, C j ∈ All (base h)
  have q := lists_card (n := m) (All (base h))
  rw [All_card hh] at q
  rw [← q]
  convert e

end CorankLow
