module

public import Review.ExpansionLinkProof.Support
public import Review.ExpansionProof.LinkTopTriple

@[expose] public section

/-! # Block sizes and labelled pairs -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSupport

open Finset Module
open scoped Classical
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.Expansion.Sixth.Triples

variable {m k t : ℕ}

/-- Choose an order on `r` blocks of size two and on the two labels of each. -/
theorem order_pairs (f : Fin m → Fin t) (P : Finset (Fin t)) (r : ℕ) (hr : P.card = r)
    (h2 : ∀ j ∈ P, (univ.filter fun i => f i = j).card = 2) :
    ∃ e : Fin r × Bool ↪ Fin m, (∀ a b, f (e (a, b)) ∈ P) ∧
      ∀ i j, i ≠ j → ((f i = f j ∧ f i ∈ P) ↔ ∃ a b, i = e (a, b) ∧ j = e (a, !b)) := by
  have hc (j : P) : ∃ u v, u ≠ v ∧ (univ.filter fun i => f i = j) = {u, v} :=
    card_eq_two.mp (h2 j j.property)
  choose u v huv he using hc
  let q : Fin r ≃ P := (P.equivFinOfCardEq hr).symm
  have hu (j : P) : f (u j) = j := by
    have : u j ∈ univ.filter fun i => f i = j := by rw [he]; simp
    simpa using this
  have hv (j : P) : f (v j) = j := by
    have : v j ∈ univ.filter fun i => f i = j := by rw [he]; simp
    simpa using this
  let g : Fin r × Bool → Fin m := fun z => if z.2 then u (q z.1) else v (q z.1)
  have hg (z) : f (g z) = q z.1 := by
    unfold g
    split
    · exact hu _
    · exact hv _
  have hi : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hac : a = c := q.injective (Subtype.ext ((hg (a, b)).symm.trans ((congrArg f h).trans (hg (c, d)))))
    subst c
    cases b <;> cases d <;> simp only [g] at h
    · rfl
    · exact absurd h.symm (huv _)
    · exact absurd h (huv _)
    · rfl
  refine ⟨⟨g, hi⟩, fun a b => ?_, fun i j hij => ⟨?_, ?_⟩⟩
  · change f (g (a, b)) ∈ P
    rw [hg]
    exact (q a).property
  · rintro ⟨hf, hP⟩
    let a := q.symm ⟨f i, hP⟩
    have ha : ((q a : P) : Fin t) = f i := by simp [a]
    have hmi : i ∈ ({u (q a), v (q a)} : Finset (Fin m)) := by
      rw [← he, mem_filter]
      exact ⟨mem_univ _, ha.symm⟩
    have hmj : j ∈ ({u (q a), v (q a)} : Finset (Fin m)) := by
      rw [← he, mem_filter]
      exact ⟨mem_univ _, hf.symm.trans ha.symm⟩
    simp only [mem_insert, mem_singleton] at hmi hmj
    change ∃ a b, i = g (a, b) ∧ j = g (a, !b)
    rcases hmi with h | h <;> rcases hmj with h' | h'
    · exact absurd (h.trans h'.symm) hij
    · exact ⟨a, true, h, h'⟩
    · exact ⟨a, false, h, h'⟩
    · exact absurd (h.trans h'.symm) hij
  · rintro ⟨a, b, rfl, rfl⟩
    change f (g (a, b)) = f (g (a, !b)) ∧ f (g (a, b)) ∈ P
    rw [hg, hg]
    exact ⟨rfl, (q a).property⟩

theorem same_block (C : Core.SignedCopy m t) (i j : Fin m) :
    Same C.space i j ↔ C.block i = C.block j := by
  have hb : (Partition.least C) ∈ Partition.partitions m t := Partition.least_mem C
  obtain ⟨hl, hi, hc⟩ := Partition.mem_partitions.mp hb
  let S : SignedPartition m := ⟨Partition.least C, Partition.relative C, hl, hi,
    Partition.mem_orientations.mp (Partition.relative_mem C)⟩
  have hS : S.space = C.space := by
    rw [← Partition.canonical C]
    ext x
    rw [Partition.mem_space, mem_space]
    rfl
  rw [← hS, same_iff]
  constructor
  · intro h
    rw [← Partition.block_least C i, ← Partition.block_least C j]
    exact congrArg C.block h
  · exact fun h => Partition.least_of_block C h

theorem active_iff_same (C : Core.SignedCopy m t) (i : Fin m) :
    i ∈ active C.space ↔ ∃ j ≠ i, Same C.space i j := by
  have h : i ∈ active C.space ↔ i ∈ Boundary.Expansion.active C.space := Iff.rfl
  rw [h, Sixth.Triples.active_iff, size_eq, ← Nat.lt_iff_add_one_le, one_lt_card_iff]
  simp only [mem_filter, mem_univ, true_and, same_block]
  constructor
  · rintro ⟨a, b, ha, hb, hn⟩
    by_cases h : a = i
    · exact ⟨b, fun hb' => hn (h.trans hb'.symm), hb.symm⟩
    · exact ⟨a, h, ha.symm⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨i, j, rfl, h.symm, hj.symm⟩

/-- The number of active labels exceeds the number of nonsingleton blocks by the codimension. -/
theorem active_count (C : Core.SignedCopy m t) (hd : t + k = m) :
    (active C.space).card = (nonsingletons C).card + k := by
  have h := sum_add_sum_compl (nonsingletons C) C.size
  have h₁ : ∑ j ∈ (nonsingletons C)ᶜ, C.size j = (nonsingletons C)ᶜ.card * 1 :=
    sum_const_nat fun j hj => size_of_singleton C j (mem_compl.mp hj)
  have h₂ : (nonsingletons C).card ≤ t := by simpa using card_le_univ (nonsingletons C)
  rw [h₁, card_compl, Fintype.card_fin, mul_one, sum_size] at h
  have h₃ : (active C.space).card = ∑ j ∈ nonsingletons C, C.size j := card_active C
  omega

theorem active_of_pairs {V : Space m} (hV : Maximal k V) (h : Pairs k V) :
    (active V).card = 2*k := by
  obtain ⟨t, C, hd, rfl⟩ := Partition.mem_family.mp (maximal_iff_family.mp hV)
  obtain ⟨e, he⟩ := h
  have ha : active C.space = univ.image e := by
    ext i
    rw [active_iff_same, mem_image]
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨a, b, rfl, -⟩ := (he i j hj.symm).mp h
      exact ⟨_, mem_univ _, rfl⟩
    · rintro ⟨⟨a, b⟩, -, rfl⟩
      have hn : e (a, b) ≠ e (a, !b) := fun h => by simpa using e.injective h
      exact ⟨e (a, !b), hn.symm, (he _ _ hn).mpr ⟨a, b, rfl, rfl⟩⟩
  rw [ha, card_image_of_injective _ e.injective, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

theorem pairs_of_active {V : Space m} (hV : Maximal k V) (h : (active V).card = 2*k) :
    Pairs k V := by
  obtain ⟨t, C, hd, rfl⟩ := Partition.mem_family.mp (maximal_iff_family.mp hV)
  have hn : (nonsingletons C).card = k := by have := active_count C hd; omega
  have h₃ : (active C.space).card = ∑ j ∈ nonsingletons C, C.size j := card_active C
  have hs : ∑ j ∈ nonsingletons C, 2 = ∑ j ∈ nonsingletons C, C.size j := by
    rw [sum_const, smul_eq_mul, hn, ← h₃, h, mul_comm]
  have h2 := (sum_eq_sum_iff_of_le fun j hj => (mem_nonsingletons C j).mp hj).mp hs
  obtain ⟨e, -, he⟩ := order_pairs C.block (nonsingletons C) k hn
    (fun j hj => by rw [← size_eq]; exact (h2 j hj).symm)
  refine ⟨e, fun i j hij => ?_⟩
  rw [← he i j hij, same_block]
  refine ⟨fun hb => ⟨hb, ?_⟩, And.left⟩
  rw [mem_nonsingletons, size_eq, ← Nat.lt_iff_add_one_le, one_lt_card_iff]
  exact ⟨i, j, by simp, by simp [hb], hij⟩

end FiniteMath.Verification.ExpansionLinkSupport
end
