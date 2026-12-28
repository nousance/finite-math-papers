module

public import Review.CubeSectionRateProof.Decode

@[expose] public section
/-! # The description of the retained count -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- Values of `r+1` functions at `r+1` points. -/
abbrev B3 (r : ℕ) := Fin (r+1) → Fin (r+1) → Fin 3

/-- The parts of a description. -/
structure Key (h r Δ d g B : ℕ) where
  k1 : Fin ((h+1)^3) → Finset (Fin h)
  k2 : Fin r → Fin (h+1) → Fin 3
  k3 : B3 r
  k4 : Fin Δ → Fin (r+1) → Fin 3
  k5 : Fin (g+(h+1)) → (Fin g ⊕ Option (Fin h)) → Fin (2*B+1)
  k6 : Fin d → Fin g → ℤ
  k7 : Fin d × B3 r → ℕ
  k8 : (Fin Δ → Fin 3) → Fin d × Fin 3 → ℕ

variable {s h r n Δ d g B : ℕ}

/-- The columns of generators, constant and controls. -/
def Gv (D : Core s h r n) (γ : Fin g → Fin s → ℚ) : Fin g ⊕ Option (Fin h) → Fin s → ℚ :=
  Sum.elim γ fun o => o.elim D.c₀ D.c

/-- The coefficients of the vector equation at `x`, `y`. -/
def cv (A : Fin d → Fin g → ℤ) (ω : Fin n → Fin d) (x : Finset (Fin h)) (y : Finset (Fin n)) :
    Fin g ⊕ Option (Fin h) → ℤ :=
  Sum.elim (fun l => ∑ e ∈ y, A (ω e) l) fun o => o.elim 1 fun i => if i ∈ x then 1 else 0

/-- `κ` describes `D` at scale `Q`. -/
structure Desc (D : Core s h r n) (Q : ℕ) (κ : Key h r Δ d g B) where
  ω : Fin n → Fin d
  γ : Fin g → Fin s → ℚ
  gq : Fin (r+1) → Fn h
  φ : Fin Δ → Fn h
  Mk : Finset (Fin n)
  b : Fin n → Fin (r+1) → Fn h
  h1 : κ.k1 = pts (W1 h * W1 h * W1 h) D.F ((h+1)^3)
  h2 : ∀ j i, κ.k2 j i = tri (D.u j (pts (W1 h) D.F (h+1) i))
  h3 : ∀ i, gq i ∈ D.Wu ∧ ∀ x ∈ D.F, Tri (gq i x)
  h3' : ∀ x ∈ D.F, x ∈ D.FQ Q ↔ ∀ i, gq i x = 0
  h3k : ∀ i k, κ.k3 i k = tri (gq i (D.rd k))
  h4 : ∀ i, φ i ∈ D.Wu ∧ ∀ x ∈ D.F, Tri (φ i x)
  h4k : ∀ i k, κ.k4 i k = tri (φ i (D.rd k))
  hw : ∀ e, D.w e = ∑ l, (κ.k6 (ω e) l : ℚ) • γ l
  hB : ∀ (y : Finset (Fin n)) (l : Fin g), |∑ e ∈ y, κ.k6 (ω e) l| ≤ B
  hB1 : 1 ≤ B
  h5 : ∀ v : Fin g ⊕ Option (Fin h) → ℤ, (∀ i, |v i| ≤ B) →
    (∑ i, (v i : ℚ) • Gv D γ i = 0 ↔
      (fun i => (v i : ℚ)) ∈ Submodule.span ℚ (Set.range fun k i => ((κ.k5 k i : ℕ) : ℚ) - B))
  h6 : ∀ e, (∀ i, b e i ∈ D.Wu ∧ ∀ x ∈ D.F, Tri (b e i x)) ∧
      ∀ x ∈ D.F, (D.st e x = 1 ↔ ∃ i, b e i x = 1) ∧ (D.st e x = 2 ↔ ∃ i, b e i x = -1)
  h7 : ∀ j β, κ.k7 (j, β) = #(Mk.filter fun e => ω e = j ∧ (fun i k => tri (b e i (D.rd k))) = β)
  h8 : ∀ x ∈ D.FQ Q, ∀ j τ, κ.k8 (fun i => tri (φ i x)) (j, τ) =
    #(Mkᶜ.filter fun e => ω e = j ∧ D.st e x = τ)

lemma equation_iff (D : Core s h r n) (γ : Fin g → Fin s → ℚ) (A : Fin d → Fin g → ℤ)
    (ω : Fin n → Fin d) (hw : ∀ e, D.w e = ∑ l, (A (ω e) l : ℚ) • γ l)
    (x : Finset (Fin h)) (y : Finset (Fin n)) :
    D.c₀ + ∑ i ∈ x, D.c i + ∑ e ∈ y, D.w e = ∑ i, (cv A ω x y i : ℚ) • Gv D γ i := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [cv, Gv, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Int.cast_one,
    one_smul]
  have h1 : ∑ i, ((if i ∈ x then (1:ℤ) else 0 : ℤ) : ℚ) • D.c i = ∑ i ∈ x, D.c i := by
    rw [← sum_subset (subset_univ x) (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]
  have h2 : ∑ l, ((∑ e ∈ y, A (ω e) l : ℤ) : ℚ) • γ l = ∑ e ∈ y, D.w e := by
    simp_rw [hw, Int.cast_sum, sum_smul]
    rw [sum_comm]
  rw [h1, h2]
  abel

lemma cv_le {A : Fin d → Fin g → ℤ} {ω : Fin n → Fin d}
    (hB : ∀ (y : Finset (Fin n)) (l : Fin g), |∑ e ∈ y, A (ω e) l| ≤ B) (hB1 : 1 ≤ B)
    (x : Finset (Fin h)) (y : Finset (Fin n)) (i) : |cv A ω x y i| ≤ B := by
  rcases i with l | o
  · exact hB y l
  · rcases o with _ | i
    · simpa [cv] using hB1
    · simp only [cv, Sum.elim_inr, Option.elim_some]
      split_ifs <;> simp [hB1]

/-- Two data with the same description have the same retained count. -/
theorem Desc.unique {D D' : Core s h r n} {Q : ℕ} {κ : Key h r Δ d g B} (E : Desc D Q κ)
    (E' : Desc D' Q κ) (hne : D.F.Nonempty) (hne' : D'.F.Nonempty) : D.aQ Q = D'.aQ Q := by
  -- feasible settings
  have hcl : ∀ {D₁ D₂ : Core s h r n} (_ : D₁.F.Nonempty) (_ : D₂.F.Nonempty)
      (_ : pts (W1 h * W1 h * W1 h) D₁.F ((h+1)^3) = pts (W1 h * W1 h * W1 h) D₂.F ((h+1)^3)),
      D₁.F ⊆ D₂.F := by
    intro D₁ D₂ h₁ h₂ hp x hx
    obtain ⟨R, hR, hF⟩ := D₂.hF
    rw [hF]
    intro f hf
    refine pts_det h₁ (finrank_W3 h) (hR hf) (zero_mem _) (fun i => ?_) x hx
    rw [hp]
    exact (hF _).mp (pts_mem h₂ (finrank_W3 h) i) f hf
  have hF : D.F = D'.F :=
    Subset.antisymm (hcl hne hne' (E.h1.symm.trans E'.h1)) (hcl hne' hne (E'.h1.symm.trans E.h1))
  -- chosen shifts
  have hu : ∀ j, ∀ x ∈ D.F, D.u j x = D'.u j x := by
    intro j
    refine pts_det hne (finrank_W1 h) (D.hu j) (D'.hu j) fun i => ?_
    have hi := pts_mem hne (finrank_W1 h) i
    refine tri_inj (D.hu1 j _ hi) (D'.hu1 j _ (hF ▸ hi)) ?_
    have h1 := E.h2 j i
    have h2 := E'.h2 j i
    rw [← h1, h2, hF]
  have hW := Core.Wc_eq hF hu
  -- retained settings
  have hgq : ∀ i, ∀ x ∈ D.F, E.gq i x = E'.gq i x := fun i =>
    Core.agree hne hF hW (E.h3 i).1 (E'.h3 i).1 (E.h3 i).2 (E'.h3 i).2
      fun k => (E.h3k i k).symm.trans (E'.h3k i k)
  have hFQ : D.FQ Q = D'.FQ Q := by
    ext x
    by_cases hx : x ∈ D.F
    · rw [E.h3' x hx, E'.h3' x (hF ▸ hx)]
      exact forall_congr' fun i => by rw [hgq i x hx]
    · exact iff_of_false (fun h => hx (mem_filter.mp h).1) (fun h => hx (hF ▸ (mem_filter.mp h).1))
  have hφ : ∀ i, ∀ x ∈ D.F, E.φ i x = E'.φ i x := fun i =>
    Core.agree hne hF hW (E.h4 i).1 (E'.h4 i).1 (E.h4 i).2 (E'.h4 i).2
      fun k => (E.h4k i k).symm.trans (E'.h4k i k)
  -- equal codes of bits give equal states
  have hst : ∀ {D₁ D₂ : Core s h r n} (E₁ : Desc D₁ Q κ) (E₂ : Desc D₂ Q κ) (_ : D₁.F.Nonempty)
      (_ : D₁.F = D₂.F) (_ : D₁.Wc = D₂.Wc) (e e' : Fin n)
      (_ : (fun i k => tri (E₁.b e i (D₁.rd k))) = fun i k => tri (E₂.b e' i (D₂.rd k))),
      ∀ x ∈ D₁.F, D₁.st e x = D₂.st e' x := by
    intro D₁ D₂ E₁ E₂ h₁ h₂ h₃ e e' hc x hx
    have hb : ∀ i, E₁.b e i x = E₂.b e' i x := fun i =>
      Core.agree h₁ h₂ h₃ ((E₁.h6 e).1 i).1 ((E₂.h6 e').1 i).1 ((E₁.h6 e).1 i).2 ((E₂.h6 e').1 i).2
        (fun k => congrFun (congrFun hc i) k) x hx
    apply fin3_ext
    · rw [((E₁.h6 e).2 x hx).1, ((E₂.h6 e').2 x (h₂ ▸ hx)).1]
      exact exists_congr fun i => by rw [hb i]
    · rw [((E₁.h6 e).2 x hx).2, ((E₂.h6 e').2 x (h₂ ▸ hx)).2]
      exact exists_congr fun i => by rw [hb i]
  unfold Core.aQ
  rw [← hFQ]
  refine sum_congr rfl fun x hxQ => ?_
  have hx : x ∈ D.F := (mem_filter.mp hxQ).1
  have hx' : x ∈ D'.F := hF ▸ hx
  -- joint counts of weights and states
  have hm : ∀ j τ, #(E.Mk.filter fun e => E.ω e = j ∧ D.st e x = τ) =
      #(E'.Mk.filter fun e => E'.ω e = j ∧ D'.st e x = τ) := by
    intro j τ
    have hsplit : ∀ {D₁ : Core s h r n} (E₁ : Desc D₁ Q κ),
        #(E₁.Mk.filter fun e => E₁.ω e = j ∧ D₁.st e x = τ) = ∑ β : B3 r,
        #((E₁.Mk.filter fun e => E₁.ω e = j ∧ D₁.st e x = τ).filter
          fun e => (fun i k => tri (E₁.b e i (D₁.rd k))) = β) := by
      intro D₁ E₁
      exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [hsplit E, hsplit E']
    refine sum_congr rfl fun β _ => ?_
    have hk := (E.h7 j β).symm.trans (E'.h7 j β)
    set S := E.Mk.filter fun e => E.ω e = j ∧ (fun i k => tri (E.b e i (D.rd k))) = β with hS
    set S' := E'.Mk.filter fun e => E'.ω e = j ∧ (fun i k => tri (E'.b e i (D'.rd k))) = β with hS'
    have e1 : ((E.Mk.filter fun e => E.ω e = j ∧ D.st e x = τ).filter
          fun e => (fun i k => tri (E.b e i (D.rd k))) = β) = S.filter fun e => D.st e x = τ := by
      ext e; simp only [hS, mem_filter]; tauto
    have e2 : ((E'.Mk.filter fun e => E'.ω e = j ∧ D'.st e x = τ).filter
          fun e => (fun i k => tri (E'.b e i (D'.rd k))) = β) = S'.filter fun e => D'.st e x = τ := by
      ext e; simp only [hS', mem_filter]; tauto
    rw [e1, e2]
    by_cases hSe : S.Nonempty
    · obtain ⟨e₀, he₀⟩ := hSe
      have he₀' := (mem_filter.mp he₀).2.2
      have a1 : ∀ e ∈ S, D.st e x = D.st e₀ x := fun e he =>
        hst E E hne rfl rfl e e₀ ((mem_filter.mp he).2.2.trans he₀'.symm) x hx
      have a2 : ∀ e ∈ S', D'.st e x = D.st e₀ x := fun e he =>
        (hst E E' hne hF hW e₀ e (he₀'.trans (mem_filter.mp he).2.2.symm) x hx).symm
      by_cases hτ : D.st e₀ x = τ
      · rw [filter_true_of_mem fun e he => (a1 e he).trans hτ,
          filter_true_of_mem fun e he => (a2 e he).trans hτ, hk]
      · rw [filter_false_of_mem fun e he h => hτ ((a1 e he).symm.trans h),
          filter_false_of_mem fun e he h => hτ ((a2 e he).symm.trans h)]
    · have hSe' : ¬ S'.Nonempty := by
        rw [← card_pos] at hSe ⊢; omega
      rw [not_nonempty_iff_eq_empty.mp hSe, not_nonempty_iff_eq_empty.mp hSe']
      simp
  have hun : ∀ j τ, #(E.Mkᶜ.filter fun e => E.ω e = j ∧ D.st e x = τ) =
      #(E'.Mkᶜ.filter fun e => E'.ω e = j ∧ D'.st e x = τ) := by
    intro j τ
    rw [← E.h8 x hxQ j τ, ← E'.h8 x (hFQ ▸ hxQ) j τ]
    congr 1
    funext i
    rw [hφ i x hx]
  obtain ⟨π, hπ⟩ := exists_perm (fun e => (E.ω e, D.st e x)) (fun e => (E'.ω e, D'.st e x)) (by
    rintro ⟨j, τ⟩
    have hs : ∀ (M : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p], #(univ.filter p) =
        #(M.filter p) + #(Mᶜ.filter p) := by
      intro M p _
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
        union_compl]
    simp only [Prod.mk.injEq]
    rw [hs E.Mk, hs E'.Mk]
    have h9 := congrArg₂ (· + ·) (hm j τ) (hun j τ)
    convert h9)
  have hω : ∀ e, E'.ω (π e) = E.ω e := fun e => congrArg Prod.fst (hπ e)
  have hs : ∀ e, D'.st (π e) x = D.st e x := fun e => congrArg Prod.snd (hπ e)
  refine card_bij (fun y _ => y.map π.toEmbedding) ?_ (fun y _ z _ h => map_injective _ h) ?_
  all_goals
    have hiff : ∀ y : Finset (Fin n), y.map π.toEmbedding ∈ D'.fibre x ↔ y ∈ D.fibre x := by
      intro y
      rw [D.mem_fibre hx, D'.mem_fibre hx']
      refine and_congr ?_ ?_
      · rw [← π.forall_congr_right]
        refine forall_congr' fun e => ?_
        rw [hs e]
        have : π e ∈ y.map π.toEmbedding ↔ e ∈ y := mem_map' π.toEmbedding
        rw [this]
      · rw [equation_iff D E.γ κ.k6 E.ω E.hw, equation_iff D' E'.γ κ.k6 E'.ω E'.hw,
          E.h5 _ (cv_le E.hB E.hB1 x y), E'.h5 _ (cv_le E'.hB E'.hB1 x _)]
        have : cv κ.k6 E'.ω x (y.map π.toEmbedding) = cv κ.k6 E.ω x y := by
          unfold cv
          congr 1
          funext l
          rw [sum_map]
          exact sum_congr rfl fun e _ => by rw [← hω e]; rfl
        rw [this]
  · intro y hy; exact (hiff y).mpr hy
  · intro z hz
    refine ⟨z.map π.symm.toEmbedding, ?_, ?_⟩
    · rw [← hiff, map_map]
      convert hz
      ext e; simp
    · rw [map_map]; ext e; simp

end CubeRate
