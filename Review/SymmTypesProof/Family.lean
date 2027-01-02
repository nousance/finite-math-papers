module

public import Review.SymmTypesProof.Core

@[expose] public section

/-! # Many cores with controlled rank and counts -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

variable {L : Finset ℂ}

/-- Free positions of the core. -/
def fr (N a g : ℕ) : Finset (ℕ × ℕ) := (prs N).filter fun e => e.1 < a ∧ e.2 < g

theorem group_card {a b N u : ℕ} (hb : 0 < b) : ((range N).filter fun i => gr a b i = u).card ≤ b := by
  by_cases hu : u ≤ a / b
  · refine (card_le_card (t := Ico (u*b) (u*b+b)) fun i hi => ?_).trans (by simp)
    have h := (mem_filter.1 hi).2
    have ha : i < a := gr_active.1 (h.trans_le hu)
    simp only [gr, ha, ite_true] at h
    rw [mem_Ico, ← h]
    have := Nat.div_add_mod i b
    have := Nat.mod_lt i hb
    have e : i / b * b = b * (i / b) := mul_comm _ _
    omega
  · refine (card_le_card (t := Ico (a + (u - a/b - 1)*b) (a + (u - a/b - 1)*b+b)) fun i hi => ?_).trans (by simp)
    have h := (mem_filter.1 hi).2
    have ha : ¬ i < a := fun h' => hu (h ▸ gr_active.2 h')
    simp only [gr, ha, ite_false] at h
    have h2 : u - a/b - 1 = (i-a)/b := by omega
    rw [mem_Ico, h2]
    have := Nat.div_add_mod (i-a) b
    have := Nat.mod_lt (i-a) hb
    have e : (i-a) / b * b = b * ((i-a) / b) := mul_comm _ _
    omega

theorem interior_card {a b N : ℕ} (hb : 0 < b) : ((prs N).filter fun e => gr a b e.1 = gr a b e.2).card ≤ N*b := by
  have h : ((prs N).filter fun e => gr a b e.1 = gr a b e.2) ⊆
      (range N).biUnion fun j => ((range N).filter fun i => gr a b i = gr a b j).image fun i => (i, j) := by
    rintro ⟨i, j⟩ he
    simp only [mem_filter, mem_prs] at he
    exact mem_biUnion.2 ⟨j, mem_range.2 he.1.2, mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), he.2⟩, rfl⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ b fun j _ => card_image_le.trans (group_card hb)).trans ?_))
  simp

theorem core_family (hL : 2 ≤ L.card) (k : Kind) (h0 : k = .alternating → (0:ℂ) ∈ L) {N a g b ρ D : ℕ} (hb : 0 < b)
    (h : g = a ∨ (g = N ∧ 2*a ≤ N)) (hg : g ≤ N) (δ₀ : ℂ) (hδ₀ : k.diag L δ₀)
    (γ : ℕ → ℕ → ↥L) (δ : ℕ → ℂ) (hδ : ∀ i < b, k.diag L (δ i)) (hγ : (tab k b γ δ).rank ≤ ρ)
    (y m : ↥L → ℕ) (hy : ∑ l, y l + N ≤ (fr N a g).card)
    (hq : ∀ l, y l + (D + ((fr N a g).card - ∑ l, y l) + N*b) ≤ m l)
    (ht : N.choose 2 + L.card * ((D + ((fr N a g).card - ∑ l, y l) + N*b) + b*b) ≤ ∑ l, m l) :
    ∃ A ⊆ prs N, A.card = ∑ l, y l ∧ ∀ α : ↥A → ↥L, (∀ l, occ α l = y l) → ∃ (ω : ℕ → ℕ → ↥L) (δ' : ℕ → ℂ),
      (∀ e : ↥A, ω e.1.1 e.1.2 = α e) ∧ (∀ i < N, k.diag L (δ' i)) ∧
      min g (2*a) ≤ (tab k N ω δ').rank + (N/b+2)*(ρ+1) + 3 ∧ (tab k N ω δ').rank ≤ min g (2*a) + (N/b+2)*(ρ+1) ∧
      ∀ l, cnt N ω l + D ≤ m l := by
  have hag : a ≤ g := by omega
  have haN : a ≤ N := by omega
  haveI : Nonempty ↥L := by
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < L.card by omega); exact ⟨⟨c, hc⟩⟩
  set U := (fr N a g).card - ∑ l, y l with hU
  -- letters on the rectangles between groups
  let w : ℕ × ℕ → ℕ := fun u => ((prs N).filter fun e => ¬ (e.1 < a ∧ e.2 < g) ∧ gr a b e.1 ≠ gr a b e.2 ∧ gr a b e.1 = u.1 ∧ gr a b e.2 = u.2).card
  let I : Finset (ℕ × ℕ) := range (N/b+2) ×ˢ range (N/b+2)
  have wb : ∀ u ∈ I, w u ≤ b*b := by
    intro u _
    refine (card_le_card (t := ((range N).filter fun i => gr a b i = u.1) ×ˢ ((range N).filter fun i => gr a b i = u.2)) fun e he => ?_).trans ?_
    · simp only [mem_filter, mem_prs, mem_product, mem_range] at he ⊢
      exact ⟨⟨by omega, he.2.2.2.1⟩, he.1.2, he.2.2.2.2⟩
    · rw [card_product]; exact Nat.mul_le_mul (group_card hb) (group_card hb)
  have fibre : ∀ φ : ℕ × ℕ → ↥L, ∀ l, ∑ u ∈ I with φ u = l, w u =
      ((prs N).filter fun e => ¬ (e.1 < a ∧ e.2 < g) ∧ gr a b e.1 ≠ gr a b e.2 ∧ φ (gr a b e.1, gr a b e.2) = l).card := by
    intro φ l
    rw [card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => (gr a b e.1, gr a b e.2)) (t := I.filter fun u => φ u = l)]
    · refine sum_congr rfl fun u hu => ?_
      simp only [w, filter_filter]
      congr 1
      refine filter_congr fun e _ => ?_
      have := (mem_filter.1 hu).2
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have e : (gr a b e.1, gr a b e.2) = u := Prod.ext h3 h4
        exact ⟨⟨h1, h2, by rw [e]; exact this⟩, e⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, h2, congrArg Prod.fst h4, congrArg Prod.snd h4⟩
    · intro e he
      have he := mem_filter.1 (mem_coe.1 he)
      have hp := mem_prs.1 he.1
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (gr_bound haN (by omega)), mem_range.2 (gr_bound haN hp.2)⟩, he.2.2.2⟩)
  have total : ∑ u ∈ I, w u + (fr N a g).card ≤ N.choose 2 := by
    have h1 : ∑ u ∈ I, w u = ((prs N).filter fun e => ¬ (e.1 < a ∧ e.2 < g) ∧ gr a b e.1 ≠ gr a b e.2).card := by
      rw [card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => (gr a b e.1, gr a b e.2)) (t := I)]
      · refine sum_congr rfl fun u hu => ?_
        simp only [w, filter_filter]
        congr 1
        refine filter_congr fun e _ => ?_
        rw [Prod.ext_iff]; tauto
      · intro e he
        have hp := mem_prs.1 (mem_filter.1 (mem_coe.1 he)).1
        exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (gr_bound haN (by omega)), mem_range.2 (gr_bound haN hp.2)⟩)
    rw [h1, ← prs_card, fr, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_left]
      intro e h1 h2
      exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).2
  obtain ⟨φ, hφ⟩ := greedy I w (b*b) (D + U + N*b) wb (fun l => m l - y l) (fun l => by have := hq l; omega) (by
    have h1 : ∑ l, (m l - y l) + ∑ l, y l = ∑ l, m l := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => Nat.sub_add_cancel (by have := hq l; omega)
    rw [Fintype.card_coe]
    omega) (by rw [Fintype.card_coe]; omega)
  let c : ℕ → ℕ → ↥L := fun u v => φ (u, v)
  -- the fixed set of positions that repair the rank
  obtain ⟨Y, hY, split⟩ := core_split k hb hag (by omega) haN δ₀ γ δ hγ c
  obtain ⟨x₀, hx₀⟩ := part_witness hL k h0 hg h δ₀ hδ₀
  let ex : (Fin N × Fin N → ↥L) → ℕ → ℕ → ↥L := fun x i j => if h : i < N ∧ j < N then x (⟨i, h.1⟩, ⟨j, h.2⟩) else Classical.arbitrary _
  let T : (Fin N × Fin N → ↥L) → Matrix (Fin N) (Fin N) ℂ := fun x => tab k N (corel a g b γ c (ex x)) (cored a b δ₀ δ)
  have local_ : ∀ i j : Fin N, ∃ s : Finset (Fin N × Fin N), s.card ≤ 1 ∧ DependsOn (fun x => corel a g b γ c (ex x) i j) (s : Set (Fin N × Fin N)) := by
    intro i j
    refine ⟨{(i, j)}, by simp, fun x y hxy => ?_⟩
    have h1 : x (i, j) = y (i, j) := hxy _ (by simp)
    simp only [corel, ex, i.2, j.2, and_self, dite_true, Fin.eta, h1]
  obtain ⟨s, _, _, hs, hrep⟩ := FiniteMath.Verification.SymmetricRepair.repair_rank (B := fun _ => ↥L) T (fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · obtain ⟨s, h1, h2⟩ := local_ i j
        exact ⟨s, h1, fun x y hxy => by simp only [T, tab, mat, of_apply, h, ite_true]; exact congrArg _ (h2 hxy)⟩
      · exact ⟨∅, by simp, fun x y _ => by subst h; simp only [T, tab, mat, of_apply, lt_irrefl, ite_false]⟩
      · obtain ⟨s, h1, h2⟩ := local_ j i
        exact ⟨s, h1, fun x y hxy => by simp only [T, tab, mat, of_apply, h, h.not_gt, ite_true, ite_false]; exact congrArg (fun t : ↥L => k.sign * (t:ℂ)) (h2 hxy)⟩)
    (fun e => x₀ e.1 e.2)
  have up : ∀ x, (T x).rank ≤ min g (2*a) + (N/b+2)*(ρ+1) := fun x => by
    simp only [T]; rw [split]; exact (rank_add _ _).trans (Nat.add_le_add (part_rank k hag hg δ₀ _) hY)
  have low : min g (2*a) ≤ (T fun e => x₀ e.1 e.2).rank + (N/b+2)*(ρ+1) + 3 := by
    have e1 : part k N a g δ₀ (ex fun e => x₀ e.1 e.2) = part k N a g δ₀ x₀ := by
      ext i j; simp only [part, of_apply, ex, i.2, j.2, and_self, dite_true]
    have e2 : part k N a g δ₀ x₀ = T (fun e => x₀ e.1 e.2) + -Y := by
      simp only [T]; rw [split, e1]; abel
    have e3 : (-Y).rank ≤ Y.rank := by
      have : -Y = (-(1 : Matrix (Fin N) (Fin N) ℂ)) * Y := by rw [Matrix.neg_mul, Matrix.one_mul]
      rw [this]; exact rank_mul_le_right _ _
    have := rank_add (T fun e => x₀ e.1 e.2) (-Y)
    rw [← e2] at this
    omega
  have hs' : s.card ≤ N := hs.trans ((rank_le_card_width _).trans (by simp))
  let S : Finset (ℕ × ℕ) := s.image fun e => (e.1.1, e.2.1)
  obtain ⟨A, hA1, hA2⟩ := exists_subset_card_eq (s := fr N a g \ S) (n := ∑ l, y l) (by
    have h1 := le_card_sdiff S (fr N a g)
    have h2 : S.card ≤ s.card := card_image_le
    omega)
  have hAf : A ⊆ fr N a g := hA1.trans sdiff_subset
  refine ⟨A, hAf.trans (filter_subset _ _), hA2, fun α hα => ?_⟩
  obtain ⟨z, hz, -, hzr⟩ := hrep fun e => if h : (e.1.1, e.2.1) ∈ A then α ⟨_, h⟩ else Classical.arbitrary _
  have onA : ∀ e : ↥A, corel a g b γ c (ex z) e.1.1 e.1.2 = α e := by
    intro e
    have h1 := mem_filter.1 (hAf e.2)
    have h2 := mem_prs.1 h1.1
    have h3 : e.1.1 < N := by omega
    have h4 : ((⟨e.1.1, h3⟩, ⟨e.1.2, h2.2⟩) : Fin N × Fin N) ∉ s := fun h => (mem_sdiff.1 (hA1 e.2)).2 (mem_image.2 ⟨_, h, rfl⟩)
    have h5 := hz _ h4
    simp only [corel, h1.2, and_self, ite_true, ex, h3, h2.2, dite_true, h5]
    rw [dite_eq_left (show (e.1.1, e.1.2) ∈ A from e.2)]
  refine ⟨corel a g b γ c (ex z), cored a b δ₀ δ, onA, fun i _ => ?_, low.trans (by have : _ ≤ (T z).rank := hzr; change _ ≤ (T z).rank + _ + _; omega), up z, fun l => ?_⟩
  · unfold cored
    split
    · exact hδ₀
    · exact hδ _ (Nat.mod_lt _ hb)
  · have cover : ((prs N).filter fun e => corel a g b γ c (ex z) e.1 e.2 = l) ⊆
        (((univ.filter fun e => α e = l).image Subtype.val ∪ (fr N a g \ A)) ∪ ((prs N).filter fun e => gr a b e.1 = gr a b e.2)) ∪
        ((prs N).filter fun e => ¬ (e.1 < a ∧ e.2 < g) ∧ gr a b e.1 ≠ gr a b e.2 ∧ φ (gr a b e.1, gr a b e.2) = l) := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      by_cases hf : e.1 < a ∧ e.2 < g
      · refine mem_union_left _ (mem_union_left _ ?_)
        by_cases hA : e ∈ A
        · exact mem_union_left _ (mem_image.2 ⟨⟨e, hA⟩, mem_filter.2 ⟨mem_univ _, by rw [← onA]; exact h2⟩, rfl⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨h1, hf⟩, hA⟩)
      · by_cases hgr : gr a b e.1 = gr a b e.2
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h1, hgr⟩))
        · refine mem_union_right _ (mem_filter.2 ⟨h1, hf, hgr, ?_⟩)
          simpa only [corel, hf, ite_false, bgl, hgr, c] using h2
    have c1 : ((univ.filter fun e => α e = l).image Subtype.val).card ≤ y l := by
      refine card_image_le.trans ?_
      have h5 := (hα l).le
      unfold occ at h5
      convert h5
    have c2 : (fr N a g \ A).card = U := by rw [card_sdiff_of_subset hAf, hA2]
    have c3 := interior_card (a := a) (N := N) hb
    have c4 : ((prs N).filter fun e => ¬ (e.1 < a ∧ e.2 < g) ∧ gr a b e.1 ≠ gr a b e.2 ∧ φ (gr a b e.1, gr a b e.2) = l).card +
        (D + U + N*b) ≤ m l - y l := by
      rw [← fibre]
      convert hφ l
    have key := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c1 c2.le)) c3)) le_rfl))
    have e : cnt N (corel a g b γ c (ex z)) l = ((prs N).filter fun e => corel a g b γ c (ex z) e.1 e.2 = l).card := by
      unfold cnt; congr!
    rw [e]
    have q := hq l
    have := Nat.sub_add_cancel (show y l ≤ m l by omega)
    refine (Nat.add_le_add_right key D).trans ?_
    omega

end FiniteMath.SymmTypes
