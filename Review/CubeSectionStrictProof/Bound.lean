module

public import Review.CubeSectionStrictProof.Main
public import Review.CubeSectionStrictProof.Digits
public import Review.CubeSectionExtraProof.Tests
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
/-! # Bounding the dimension at which a density is attained -/

noncomputable section
namespace CubeStrict
open Finset
open scoped Classical

/-- A property of the part of a set inside `W`. -/
lemma count_local {ι : Type*} [Fintype ι] (W : Finset ι) (P : Finset ι → Prop)
    (hP : ∀ x y, x ∩ W = y ∩ W → (P x ↔ P y)) :
    #(univ.filter P) = #(W.powerset.filter P) * 2^(Fintype.card ι - #W) := by
  rw [card_filter, CubeRate.sum_split_univ Wᶜ, compl_compl, card_filter, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  have h : ∀ y ∈ Wᶜ.powerset, (P (z ∪ y) ↔ P z) := by
    intro y hy
    apply hP
    ext i
    have : i ∈ y → i ∉ W := fun h => mem_compl.mp (mem_powerset.mp hy h)
    simp only [mem_inter, mem_union]; tauto
  rw [sum_congr rfl fun y hy => by rw [if_congr (h y hy) rfl rfl], sum_const, card_powerset, card_compl,
    smul_eq_mul, mul_comm]

/-- Transport along an embedding: the count on the big set. -/
lemma count_map {κ ι : Type*} [Fintype κ] [Fintype ι] (σ : κ ↪ ι) (A : Finset (Finset ι))
    (B : Finset (Finset κ)) (hP : ∀ x y, x ∩ univ.map σ = y ∩ univ.map σ → (x ∈ A ↔ y ∈ A))
    (hQ : ∀ x, x.map σ ∈ A ↔ x ∈ B) :
    #A = #B * 2^(Fintype.card ι - Fintype.card κ) := by
  have h := count_local (univ.map σ) (· ∈ A) hP
  rw [card_map, card_univ] at h
  have h1 : (univ.filter fun x => x ∈ A) = A := by ext x; simp
  have h2 : #(((univ.map σ).powerset).filter fun x => x ∈ A) = #B := by
    symm
    refine card_bij (fun x _ => x.map σ) ?_ (fun x _ y _ h => map_injective _ h) ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_powerset.mpr (map_subset_map.mpr (subset_univ x)), (hQ x).mpr hx⟩
    · intro z hz
      obtain ⟨hz, hp⟩ := mem_filter.mp hz
      obtain ⟨x, -, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hz)
      exact ⟨x, (hQ x).mp hp, rfl⟩
  rw [← h2]
  refine (congrArg card ?_).trans (h.trans ?_)
  · ext x; simp
  · congr!

/-- The bound on the number of relevant inputs. -/
def dimBound (α : ℝ) : ℕ := controls α + 2^controls α * (stop α + 2^controls α)

variable {α : ℝ}

/-- Sizes of sections: the same density in every dimension from the bound on. -/
theorem sections_at (h₀ : 0 < α) {H₀ E : ℕ} (hα : 4 < α^2 * (4 + (H₀+1))) (hE : Cut α E (2^H₀))
    {k q : ℕ} (hq : q ∈ CubeSections.linearSizes k) (h : (q:ℝ) = α * 2^k) {N : ℕ}
    (hN : H₀ + 2^H₀ * (E + 2^H₀) ≤ N) :
    ∃ q' ∈ CubeSections.linearSizes N, (q':ℝ) = α * 2^N := by
  have hpos := CubeSections.linear_pos hq
  obtain ⟨n, V, o, hV, rfl⟩ := CubeSections.linear_subset k hq
  obtain ⟨I, _, coord, e, he, hI⟩ := CubeSections.project V
  obtain ⟨a, b, eq⟩ := CubeSections.coordinates V o coord e he
  have hs : sols a b univ = CubeSections.solutions univ a b := by
    ext x
    rw [mem_sols, CubeSections.mem_solutions]
    simp [pass, CubeSections.accepts, CubeSections.bit]
  rw [eq, ← hs] at h hpos
  have hk : Fintype.card I = k := hI.trans hV
  rw [← hk] at h
  obtain ⟨W, hW, hd⟩ := determined h₀ hα hE univ h
  let a' : Fin n → W → ℝ := fun j i => a j i
  have hc := count_map (Function.Embedding.subtype (· ∈ W)) (sols a b univ)
    (CubeSections.solutions univ a' b)
    (fun x y hxy => hd x y (by
      have h1 : (univ.map (Function.Embedding.subtype (· ∈ W))) = W := by ext; simp
      rw [h1] at hxy; exact hxy))
    (fun x => by
      rw [hs, CubeSections.mem_solutions, CubeSections.mem_solutions]
      simp only [subset_univ, true_and, CubeSections.accepts, sum_map, a', Function.Embedding.subtype_apply])
  rw [Fintype.card_coe] at hc
  have hWk : #W ≤ Fintype.card I := card_le_univ W
  have hpos' : 0 < #(CubeSections.solutions univ a' b) := by
    rw [hc] at hpos; exact Nat.pos_of_mul_pos_right hpos
  have h2 := CubeSections.of_affine a' b
  rw [Fintype.card_coe] at h2
  have h3 := CubeSections.pad (CubeSections.linear_of_pos h2 hpos') (N - #W)
  rw [Nat.add_sub_cancel' (hW.trans hN)] at h3
  refine ⟨_, h3, ?_⟩
  rw [hc] at h
  push_cast at h ⊢
  have e1 : (2:ℝ)^(Fintype.card I) = 2^(#W) * 2^(Fintype.card I - #W) := by
    rw [← pow_add, Nat.add_sub_cancel' hWk]
  have e2 : (2:ℝ)^N = 2^(#W) * 2^(N - #W) := by
    rw [← pow_add, Nat.add_sub_cancel' (hW.trans hN)]
  rw [e1, ← mul_assoc] at h
  have := mul_right_cancel₀ (by positivity) h
  rw [e2, this]; ring

/-- The independent sets. -/
def indep {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun S => G.IsIndepSet (S : Set V)

lemma mem_indep {V : Type*} [Fintype V] {G : SimpleGraph V} {x : Finset V} :
    x ∈ indep G ↔ G.IsIndepSet (x : Set V) := by simp [indep]

/-- Adding isolated vertices. -/
lemma indep_map {κ ι : Type*} [Fintype κ] [Fintype ι] (σ : κ ↪ ι) (G : SimpleGraph κ) :
    #(indep (G.map σ)) = #(indep G) * 2^(Fintype.card ι - Fintype.card κ) := by
  have h : ∀ x : Finset ι, (G.map σ).IsIndepSet (x : Set ι) ↔ ∀ u v, G.Adj u v → σ u ∈ x → σ v ∉ x := by
    intro x
    constructor
    · intro h u v huv hu hv
      exact h hu hv (by simpa using huv.ne) ((SimpleGraph.map_adj _ _ _ _).mpr ⟨u, v, huv, rfl, rfl⟩)
    · intro h p hp q hq _ hpq
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hpq
      exact h u v huv hp hq
  refine count_map σ _ _ ?_ ?_
  · intro x y hxy
    rw [mem_indep, mem_indep, h, h]
    have : ∀ u, σ u ∈ x ↔ σ u ∈ y := fun u => by
      have := congrArg (σ u ∈ ·) hxy
      simpa using this
    simp only [this]
  · intro x
    rw [mem_indep, mem_indep, h]
    simp only [mem_map' σ]
    constructor
    · intro h u hu v hv _ huv; exact h u v huv hu hv
    · intro h u v huv hu hv; exact h hu hv huv.ne huv

theorem graphs_at (h₀ : 0 < α) {H₀ E : ℕ} (hα : 4 < α^2 * (4 + (H₀+1))) (hE : Cut α E (2^H₀))
    {k : ℕ} (G : SimpleGraph (Fin k)) (h : (#(indep G):ℝ) = α * 2^k) {N : ℕ}
    (hN : H₀ + 2^H₀ * (E + 2^H₀) ≤ N) : ∃ G' : SimpleGraph (Fin N), (#(indep G'):ℝ) = α * 2^N := by
  -- the tests of the edges
  let a : Fin k × Fin k → Fin k → ℝ := fun p i => if G.Adj p.1 p.2 ∧ (i = p.1 ∨ i = p.2) then 1 else 0
  have hs : ∀ x, x ∈ sols a 0 univ ↔ x ∈ indep G := by
    intro x
    rw [mem_sols, mem_indep]
    have hsum : ∀ p : Fin k × Fin k, G.Adj p.1 p.2 → ∑ i ∈ x, a p i =
        (if p.1 ∈ x then 1 else 0) + (if p.2 ∈ x then 1 else 0) := by
      intro p hp
      have h1 : ∀ i, a p i = (if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0) := by
        intro i
        have := hp.ne
        by_cases h1 : i = p.1 <;> by_cases h2 : i = p.2 <;> simp_all [a]
      simp_rw [h1]
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    constructor
    · intro h u hu v hv _ huv
      have := h (u, v) (mem_univ _)
      unfold pass at this
      rw [hsum _ huv, ite_eq_left (mem_coe.mp hu), ite_eq_left (mem_coe.mp hv)] at this
      norm_num at this
    · intro h p _
      unfold pass
      by_cases hp : G.Adj p.1 p.2
      · rw [hsum _ hp]
        by_cases h1 : p.1 ∈ x <;> by_cases h2 : p.2 ∈ x
        · exact absurd hp (h h1 h2 hp.ne)
        all_goals simp [h1, h2]
      · left; simp [a, hp]
  have hs' : sols a 0 univ = indep G := by ext x; exact hs x
  rw [← hs'] at h
  have hk : k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
  obtain ⟨W, hW, hd⟩ := determined h₀ hα hE univ (b := 0) (by rw [Fintype.card_fin]; exact h)
  -- a vertex with a neighbour is in `W`
  have hv : ∀ u v, G.Adj u v → u ∈ W := by
    intro u v huv
    by_contra hu
    have h1 : ({v} : Finset (Fin k)) ∈ sols a 0 univ := (hs _).mpr (by simp [indep, SimpleGraph.IsIndepSet])
    have h2 := (hd {v} {u, v} (by
      ext i; simp only [mem_inter, mem_singleton, mem_insert]
      constructor
      · tauto
      · rintro ⟨rfl | h, h'⟩
        · exact absurd h' hu
        · exact ⟨h, h'⟩)).mp h1
    have h3 := mem_indep.mp ((hs _).mp h2)
    exact h3 (by simp : u ∈ (({u, v} : Finset (Fin k)) : Set (Fin k))) (by simp) huv.ne huv
  let σ : W ↪ Fin k := Function.Embedding.subtype (· ∈ W)
  have hG : (G.comap σ).map σ = G := by
    ext u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨p, q, hpq, rfl, rfl⟩; exact hpq
    · intro huv; exact ⟨⟨u, hv u v huv⟩, ⟨v, hv v u huv.symm⟩, huv, rfl, rfl⟩
  have hc := indep_map σ (G.comap σ)
  rw [hG, Fintype.card_fin, Fintype.card_coe] at hc
  have hWN : #W ≤ N := hW.trans hN
  have hWk : #W ≤ k := by simpa using card_le_univ W
  let τ : W ↪ Fin N := W.equivFin.toEmbedding.trans (Fin.castLEEmb hWN)
  refine ⟨(G.comap σ).map τ, ?_⟩
  have hc' := indep_map τ (G.comap σ)
  rw [Fintype.card_fin, Fintype.card_coe] at hc'
  rw [hs', hc] at h
  rw [hc']
  push_cast at h ⊢
  have e1 : (2:ℝ)^k = 2^(#W) * 2^(k - #W) := by rw [← pow_add, Nat.add_sub_cancel' hWk]
  have e2 : (2:ℝ)^N = 2^(#W) * 2^(N - #W) := by rw [← pow_add, Nat.add_sub_cancel' hWN]
  rw [e1, ← mul_assoc] at h
  have := mul_right_cancel₀ (by positivity) h
  rw [e2, this]; ring

end CubeStrict
