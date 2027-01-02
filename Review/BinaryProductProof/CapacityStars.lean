module

public import Review.BinaryProductProof.CapacityDomain

@[expose] public section

/-! # The number of stars with `n` leaves

A star with at least two leaves determines its core, its leaves and the relative signs. -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module
open scoped Classical

variable {r n : ℕ} {F : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}

namespace Star
variable (h : Star F i j s K)
include h

theorem core_iff (two : 2 ≤ #F) {l : Fin r} : (∀ f ∈ F, f l ≠ 0) ↔ l = i ∨ l = j := by
  have value : ∀ {k l}, k ∈ K → leafForm i j s k l ≠ 0 → leafNormal i j s k l ≠ 0 := fun {k l} _ nz => by
    rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g]
    · exact nz
    · exact neg_ne_zero.mpr nz
  constructor
  · intro all
    by_contra no
    have no := not_or.mp no
    rw [h.card_eq] at two
    obtain ⟨k, hk, k', hk', ne⟩ := one_lt_card.mp (show 1 < #K by omega)
    have a := (h.normal_ne hk no).mp (all _ (h.mem.mpr ⟨k, hk, rfl⟩))
    have b := (h.normal_ne hk' no).mp (all _ (h.mem.mpr ⟨k', hk', rfl⟩))
    exact ne (a.symm.trans b)
  · intro e f hf
    obtain ⟨k, hk, rfl⟩ := h.mem.mp hf
    rcases e with rfl | rfl
    · exact value hk (by rw [h.at_i hk]; exact sign_ne_zero (h.2.2.2.1 l))
    · exact value hk (by rw [h.at_j hk]; exact sign_ne_zero (h.2.2.2.1 l))

theorem leaf_iff {l : Fin r} (hl : l ≠ i ∧ l ≠ j) : l ∈ K ↔ ∃ f ∈ F, f l ≠ 0 := by
  constructor
  · exact fun hk => ⟨_, h.mem.mpr ⟨l, hk, rfl⟩, (h.normal_ne hk hl).mpr rfl⟩
  · rintro ⟨f, hf, nz⟩
    obtain ⟨k, hk, rfl⟩ := h.mem.mp hf
    rwa [(h.normal_ne hk hl).mp nz]

theorem product {f : Space r} (hf : f ∈ F) {l : Fin r} (hl : l ≠ i) (nz : f l ≠ 0) :
    f i * f l = s i * s l := by
  obtain ⟨k, hk, rfl⟩ := h.mem.mp hf
  have e : leafForm i j s k l = s l := by
    by_cases lj : l = j
    · rw [lj, h.at_j hk]
    · rw [(h.normal_ne hk ⟨hl, lj⟩).mp nz, at_leaf (h.out hk), ite_eq_left rfl]
  rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;> rw [g]
  · rw [h.at_i hk, e]
  · rw [Pi.neg_apply, Pi.neg_apply, h.at_i hk, e, neg_mul_neg]

theorem unique {i' j' : Fin r} {s' : Space r} {K' : Finset (Fin r)} (h' : Star F i' j' s' K')
    (two : 2 ≤ #F) (lt : i < j) (lt' : i' < j') (one : s i = 1) (one' : s' i' = 1) :
    i = i' ∧ j = j' ∧ K = K' ∧ ∀ l ∈ insert j K, s l = s' l := by
  have a : ∀ l, l = i ∨ l = j ↔ l = i' ∨ l = j' := fun l => (h.core_iff two).symm.trans (h'.core_iff two)
  have ii : i = i' := by
    rcases (a i).mp (Or.inl rfl) with e | e
    · exact e
    · rcases (a i').mpr (Or.inl rfl) with e' | e'
      · exact e'.symm
      · rw [e, ← e'] at lt; exact absurd lt lt'.asymm
  subst ii
  have jj : j = j' := ((a j).mp (Or.inr rfl)).resolve_left h.1.symm
  subst jj
  have kk : K = K' := by
    ext l
    by_cases e : l = i ∨ l = j
    · rcases e with rfl | rfl
      · exact ⟨fun g => (h.2.1 g).elim, fun g => (h'.2.1 g).elim⟩
      · exact ⟨fun g => (h.2.2.1 g).elim, fun g => (h'.2.2.1 g).elim⟩
    · rw [h.leaf_iff (not_or.mp e), h'.leaf_iff (not_or.mp e)]
  refine ⟨rfl, rfl, kk, fun l hl => ?_⟩
  have li : l ≠ i := by
    rcases mem_insert.mp hl with rfl | hl
    · exact h.1.symm
    · exact (h.out hl).1
  obtain ⟨f, hf, nz⟩ : ∃ f ∈ F, f l ≠ 0 := by
    rcases mem_insert.mp hl with rfl | hl
    · obtain ⟨f, hf⟩ := card_pos.mp (show 0 < #F by omega)
      exact ⟨f, hf, (h.core_iff two).mpr (Or.inr rfl) f hf⟩
    · exact (h.leaf_iff (h.out hl)).mp hl
  have x := h.product hf li nz
  have y := h'.product hf li nz
  rw [one, one_mul] at x
  rw [one', one_mul] at y
  rw [← x, ← y]

end Star

/-- Signs that are negative exactly on `N`. -/
def sg (N : Finset (Fin r)) : Space r := fun l => if l ∈ N then -1 else 1

theorem sg_sign (N : Finset (Fin r)) (l : Fin r) : IsSign (sg N l) := by
  unfold sg; split
  · exact Or.inr rfl
  · exact Or.inl rfl

def make (i j : Fin r) (K N : Finset (Fin r)) : Finset (Space r) := K.image (leafNormal i j (sg N))

theorem star_make {N : Finset (Fin r)} (ij : i ≠ j) (hi : i ∉ K) (hj : j ∉ K) :
    Star (make i j K N) i j (sg N) K := by
  have normal : ∀ k ∈ K, Normal (leafNormal i j (sg N) k) := by
    intro k hk
    have ki : k ≠ i := fun e => hi (e ▸ hk)
    unfold leafNormal; split
    · assumption
    · refine (normal_or fun e => ?_).resolve_left ‹_›
      have := congrFun e i
      rw [leafForm, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ij,
        Pi.single_eq_of_ne ki.symm, add_zero, add_zero] at this
      exact sign_ne_zero (sg_sign N i) this
  refine ⟨ij, hi, hj, sg_sign N, fun f => ?_⟩
  rw [make, mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨normal k hk, k, hk, leafNormal_cases k⟩
  · rintro ⟨nf, k, hk, e⟩
    refine ⟨k, hk, ((normal k hk).eq_of_neg nf ?_)⟩
    change f = leafForm i j (sg N) k ∨ f = -leafForm i j (sg N) k at e
    rcases e with e | e <;> rcases leafNormal_cases (i := i) (j := j) (s := sg N) k with g | g <;>
      rw [e, g] <;> simp

/-- Every star has a description with `i < j` and `s i = 1`. -/
theorem Star.exists_make (h : Star F i j s K) : ∃ i j K N, i < j ∧ i ∉ K ∧ j ∉ K ∧ N ⊆ insert j K ∧
    F = make i j K N := by
  wlog lt : i < j generalizing i j
  · exact this h.swap (lt_of_le_of_ne (not_lt.mp lt) h.1.symm)
  have hs := h.2.2.2.1
  let N := (insert j K).filter fun l => s i * s l = -1
  have value : ∀ l ∈ insert j K, sg N l = s i * s l := by
    intro l hl
    unfold sg
    split
    · rename_i g
      exact (mem_filter.mp g).2.symm
    · rename_i g
      exact (((hs i).prod (hs l)).resolve_right fun e => g (mem_filter.mpr ⟨hl, e⟩)).symm
  have at_i : sg N i = s i * s i := by
    rw [sign_square (hs i), sg, ite_eq_right]
    intro e
    rcases mem_insert.mp (mem_filter.mp e).1 with e | e
    · exact h.1 e
    · exact h.2.1 e
  have scaled : ∀ k ∈ K, leafForm i j (sg N) k = s i • leafForm i j s k := by
    intro k hk
    rw [leafForm, leafForm, at_i, value j (mem_insert_self _ _), value k (mem_insert_of_mem hk), smul_add,
      smul_add, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_smul]
    simp only [smul_eq_mul]
  have m := star_make (N := N) h.1 h.2.1 h.2.2.1
  refine ⟨i, j, K, N, lt, h.2.1, h.2.2.1, filter_subset _ _, ?_⟩
  ext f
  rw [h.mem, m.mem]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have : leafNormal i j s k = leafNormal i j (sg N) k := by
    refine (h.normal hk).eq_of_neg (m.normal hk) ?_
    have e := scaled k hk
    rcases leafNormal_cases (i := i) (j := j) (s := s) k with g | g <;>
      rcases leafNormal_cases (i := i) (j := j) (s := sg N) k with g' | g' <;> rw [g, g', e] <;>
      rcases hs i with a | a <;> rw [a] <;> simp
  rw [this]

/-- The stars with `n` leaves. -/
def stars (r n : ℕ) : Finset (Finset (Space r)) :=
  (families_finite r).toFinset.filter fun F => #F = n ∧ ∃ i j s K, Star F i j s K

theorem mem_stars : F ∈ stars r n ↔ #F = n ∧ ∃ i j s K, Star F i j s K := by
  rw [stars, mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨-, i, j, s, K, h⟩ := h; exact h.family, h⟩⟩

theorem ordered_pairs (r : ℕ) : #{p : Fin r × Fin r | p.1 < p.2} = r.choose 2 := by
  have e : #{p : Fin r × Fin r | p.1 < p.2} = ∑ j : Fin r, #(Iio j) := by
    rw [card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter]
    congr 1
    ext i; simp
  rw [e, Nat.choose_two_right, ← sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i)]
  exact sum_congr rfl fun j _ => Fin.card_Iio j

theorem stars_card (hn : 2 ≤ n) : #(stars r n) = 2^(n+1) * r.choose 2 * (r-2).choose n := by
  let Q : Finset (Σ _ : Fin r × Fin r, Σ _ : Finset (Fin r), Finset (Fin r)) :=
    (univ.filter fun p : Fin r × Fin r => p.1 < p.2).sigma fun p =>
      ((univ \ {p.1, p.2}).powersetCard n).sigma fun K => (insert p.2 K).powerset
  have parts : ∀ {p : Fin r × Fin r} {K : Finset (Fin r)}, K ∈ (univ \ {p.1, p.2}).powersetCard n →
      p.1 ∉ K ∧ p.2 ∉ K ∧ #K = n := by
    intro p K hK
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hK
    exact ⟨fun e => by simpa using sub e, fun e => by simpa using sub e, card⟩
  have count : #Q = 2^(n+1) * r.choose 2 * (r-2).choose n := by
    rw [card_sigma, sum_congr rfl (g := fun _ => (r-2).choose n * 2^(n+1)), sum_const, ordered_pairs, smul_eq_mul]
    · ring
    · intro p hp
      have ne := (mem_filter.mp hp).2.ne
      rw [card_sigma, sum_congr rfl (g := fun _ => 2^(n+1)), sum_const, card_powersetCard, smul_eq_mul,
        card_sdiff_of_subset (subset_univ _), card_pair ne, card_univ, Fintype.card_fin]
      intro K hK
      obtain ⟨-, b, c⟩ := parts hK
      rw [card_powerset, card_insert_of_notMem b, c]
  rw [← count]
  symm
  refine card_nbij (fun q => make q.1.1 q.1.2 q.2.1 q.2.2) ?_ ?_ ?_
  · rintro ⟨p, K, N⟩ hq
    obtain ⟨hp, hq⟩ := mem_sigma.mp (mem_coe.mp hq)
    obtain ⟨hK, hN⟩ := mem_sigma.mp hq
    obtain ⟨a, b, c⟩ := parts hK
    have st := star_make (N := N) (mem_filter.mp hp).2.ne a b
    exact mem_coe.mpr (mem_stars.mpr ⟨st.card_eq.trans c, _, _, _, _, st⟩)
  · rintro ⟨⟨i, j⟩, K, N⟩ hq ⟨⟨i', j'⟩, K', N'⟩ hq' e
    obtain ⟨hp, hq⟩ := mem_sigma.mp (mem_coe.mp hq)
    obtain ⟨hK, hN⟩ := mem_sigma.mp hq
    obtain ⟨a, b, c⟩ := parts hK
    obtain ⟨hp', hq'⟩ := mem_sigma.mp (mem_coe.mp hq')
    obtain ⟨hK', hN'⟩ := mem_sigma.mp hq'
    obtain ⟨a', b', c'⟩ := parts hK'
    have lt : i < j := (mem_filter.mp hp).2
    have lt' : i' < j' := (mem_filter.mp hp').2
    have hN : N ⊆ insert j K := mem_powerset.mp hN
    have hN' : N' ⊆ insert j' K' := mem_powerset.mp hN'
    have st := star_make (N := N) lt.ne a b
    have st' := star_make (N := N') lt'.ne a' b'
    have e : make i j K N = make i' j' K' N' := e
    have one : ∀ {i j : Fin r} {K N : Finset (Fin r)}, i ≠ j → i ∉ K → N ⊆ insert j K → sg N i = 1 := by
      intro i j K N ij hi hN
      refine ite_eq_right fun g => ?_
      rcases mem_insert.mp (hN g) with g | g
      · exact ij g
      · exact hi g
    rw [← e] at st'
    obtain ⟨rfl, rfl, rfl, same⟩ := st.unique st' (by rw [st.card_eq]; exact c.symm ▸ hn) lt lt'
      (one lt.ne a hN) (one lt'.ne a' hN')
    have : N = N' := by
      ext l
      have key : ∀ l ∈ insert j K, l ∈ N ↔ l ∈ N' := by
        intro l hl
        have g := same l hl
        unfold sg at g
        by_cases x : l ∈ N <;> by_cases y : l ∈ N' <;> simp only [x, y, ite_true, ite_false] at g ⊢ <;>
          norm_num at g
      exact ⟨fun g => (key l (hN g)).mp g, fun g => (key l (mem_powerset.mp hN' g)).mpr g⟩
    rw [this]
  · intro F hF
    obtain ⟨card, i, j, s, K, st⟩ := mem_stars.mp (mem_coe.mp hF)
    obtain ⟨i, j, K, N, lt, a, b, hN, rfl⟩ := st.exists_make
    have c := (star_make (N := N) lt.ne a b).card_eq
    refine ⟨⟨(i, j), K, N⟩, mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt⟩, mem_sigma.mpr
      ⟨mem_powersetCard.mpr ⟨fun l hl => ?_, c.symm.trans card⟩, mem_powerset.mpr hN⟩⟩), rfl⟩
    refine mem_sdiff.mpr ⟨mem_univ l, fun e => ?_⟩
    rcases mem_insert.mp e with e | e
    · have e : l = i := e
      exact a (e ▸ hl)
    · have e : l = j := mem_singleton.mp e
      exact b (e ▸ hl)

end SignProjection.Spanning
