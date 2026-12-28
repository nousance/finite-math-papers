module

public import Review.CubeSectionRateProof.Key

@[expose] public section
/-! # Every normal form has a short description -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

variable {s h r n Δ d g B : ℕ}

/-- The relations with small coefficients are described by a few of them. -/
lemma exists_relations (B : ℕ) {G : Type*} [AddCommGroup G] [Module ℚ G]
    (Γ : Fin g ⊕ Option (Fin h) → G) :
    ∃ k5 : Fin (g+(h+1)) → (Fin g ⊕ Option (Fin h)) → Fin (2*B+1),
      ∀ v : Fin g ⊕ Option (Fin h) → ℤ, (∀ i, |v i| ≤ B) →
        (∑ i, (v i : ℚ) • Γ i = 0 ↔
          (fun i => (v i : ℚ)) ∈ Submodule.span ℚ (Set.range fun k i => ((k5 k i : ℕ) : ℚ) - B)) := by
  let S : Set (Fin g ⊕ Option (Fin h) → ℚ) :=
    {c | ∃ v : Fin g ⊕ Option (Fin h) → ℤ, (∀ i, |v i| ≤ B) ∧ ∑ i, (v i : ℚ) • Γ i = 0 ∧
      c = fun i => (v i : ℚ)}
  obtain ⟨a, ha, hsp⟩ := gens S (N := g+(h+1)) ((Submodule.finrank_le _).trans (by simp))
  have ha' : ∀ k, ∃ v : Fin g ⊕ Option (Fin h) → ℤ, (∀ i, |v i| ≤ B) ∧ ∑ i, (v i : ℚ) • Γ i = 0 ∧
      a k = fun i => (v i : ℚ) := by
    intro k
    rcases ha k with h0 | h0
    · exact ⟨0, by simp, by simp, by rw [h0]; funext i; simp⟩
    · exact h0
  choose v hv1 hv2 hv3 using ha'
  have hr : ∀ k i, (((⟨(v k i + B).toNat, by
      have := abs_le.mp (hv1 k i); omega⟩ : Fin (2*B+1)) : ℕ) : ℚ) - B = v k i := by
    intro k i
    have := abs_le.mp (hv1 k i)
    have h1 : (((v k i + B).toNat : ℕ) : ℤ) = v k i + B := Int.toNat_of_nonneg (by omega)
    have h2 : (((v k i + B).toNat : ℕ) : ℚ) = (v k i : ℚ) + B := by exact_mod_cast h1
    change (((v k i + B).toNat : ℕ) : ℚ) - B = _
    rw [h2]; ring
  refine ⟨fun k i => ⟨(v k i + B).toNat, by have := abs_le.mp (hv1 k i); omega⟩, fun u hu => ?_⟩
  simp_rw [hr]
  have hra : (Set.range fun k i => (v k i : ℚ)) = Set.range a := by
    congr 1; funext k; exact (hv3 k).symm
  rw [hra]
  constructor
  · intro h0; exact hsp ⟨u, hu, h0, rfl⟩
  · intro hm
    let L : (Fin g ⊕ Option (Fin h) → ℚ) →ₗ[ℚ] G := Fintype.linearCombination ℚ Γ
    have h1 : Submodule.span ℚ (Set.range a) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change L (a k) = 0
      rw [hv3 k]
      simpa [L, Fintype.linearCombination_apply] using hv2 k
    have := h1 hm
    simpa [L, Fintype.linearCombination_apply] using this

/-- Descriptions with bounded parts. -/
def Small (𝒜 : Finset (Fin d → Fin g → ℤ)) (T n : ℕ) (κ : Key h r Δ d g B) : Prop :=
  κ.k6 ∈ 𝒜 ∧ ∑ p, κ.k7 p ≤ T ∧ ∀ t, ∑ p, κ.k8 t p ≤ n

theorem exists_desc (D : Core s h r n) {q Q : ℕ} (hq : q ≤ Q) (hΔ : D.dimU q ≤ D.dimU Q + Δ)
    (A : Fin d → Fin g → ℤ) (𝒜 : Finset (Fin d → Fin g → ℤ)) (hA : A ∈ 𝒜) (ω : Fin n → Fin d)
    (γ : Fin g → Fin s → ℚ) (hw : ∀ e, D.w e = ∑ l, (A (ω e) l : ℚ) • γ l)
    (hB : ∀ (y : Finset (Fin n)) (l : Fin g), |∑ e ∈ y, A (ω e) l| ≤ B) (hB1 : 1 ≤ B) :
    ∃ κ : Key h r Δ d g B, Small 𝒜 ((r+1)*q) n κ ∧ Nonempty (Desc D Q κ) := by
  obtain ⟨Mk, φ, hMk, hφ, hcl⟩ := D.anatomy hq hΔ
  choose b hb using D.st_gens
  obtain ⟨gq, hgq, hsp⟩ := gens (D.U Q) (N := r+1) (D.dimU_le Q)
  obtain ⟨k5, hk5⟩ := exists_relations B (Gv D γ)
  let k7 : Fin d × B3 r → ℕ := fun p =>
    #(Mk.filter fun e => ω e = p.1 ∧ (fun i k => tri (b e i (D.rd k))) = p.2)
  let k8 : (Fin Δ → Fin 3) → Fin d × Fin 3 → ℕ := fun t p =>
    if hx : ∃ x ∈ D.FQ Q, (fun i => tri (φ i x)) = t then
      #(Mkᶜ.filter fun e => ω e = p.1 ∧ D.st e hx.choose = p.2) else 0
  have hgq' : ∀ i, gq i ∈ D.Wu ∧ ∀ x ∈ D.F, Tri (gq i x) := by
    intro i
    rcases hgq i with h0 | h0
    · rw [h0]; exact ⟨zero_mem _, fun x _ => Or.inl rfl⟩
    · exact ⟨D.U_sub Q h0, fun x hx => D.hSh1 _ _ h0.1.choose_spec x hx⟩
  refine ⟨⟨pts (W1 h * W1 h * W1 h) D.F ((h+1)^3), fun j i => tri (D.u j (pts (W1 h) D.F (h+1) i)),
    fun i k => tri (gq i (D.rd k)), fun i k => tri (φ i (D.rd k)), k5, A, k7, k8⟩,
    ⟨hA, ?_, ?_⟩, ⟨⟨ω, γ, gq, φ, Mk, b, rfl, fun _ _ => rfl, hgq', ?_, fun _ _ => rfl, hφ,
      fun _ _ => rfl, hw, hB, hB1, hk5, hb, fun _ _ => rfl, ?_⟩⟩⟩
  · change ∑ p, k7 p ≤ _
    refine le_trans (le_of_eq ?_) hMk
    rw [card_eq_sum_card_fiberwise (f := fun e => (ω e, fun i k => tri (b e i (D.rd k))))
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun p _ => ?_
    simp only [k7, Prod.ext_iff]
  · intro t
    change ∑ p, k8 t p ≤ n
    by_cases hx : ∃ x ∈ D.FQ Q, (fun i => tri (φ i x)) = t
    · have h1 : ∀ p, k8 t p = #(Mkᶜ.filter fun e => ω e = p.1 ∧ D.st e hx.choose = p.2) := by
        intro p; simp only [k8]; rw [dite_eq_left hx]
      simp_rw [h1]
      have h2 : #Mkᶜ ≤ n := (card_le_univ _).trans (by simp)
      refine le_trans (le_of_eq ?_) h2
      rw [card_eq_sum_card_fiberwise (s := Mkᶜ) (f := fun e => (ω e, D.st e hx.choose))
        (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun p _ => ?_
      simp only [Prod.ext_iff]
    · rw [sum_eq_zero fun p _ => by simp only [k8]; rw [dite_eq_right hx]]
      exact Nat.zero_le _
  · intro x hx
    constructor
    · intro hxQ i
      rcases hgq i with h0 | h0
      · rw [h0]; rfl
      · exact (mem_filter.mp hxQ).2 _ h0
    · intro h0
      refine mem_filter.mpr ⟨hx, fun f hf => ?_⟩
      have h1 : Submodule.span ℚ (Set.range gq) ≤
          LinearMap.ker (LinearMap.proj x : (Fn h) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact h0 i
      exact h1 (hsp hf)
  · intro x hx j τ
    have hxe : ∃ y ∈ D.FQ Q, (fun i => tri (φ i y)) = fun i => tri (φ i x) := ⟨x, hx, rfl⟩
    change k8 _ (j, τ) = _
    simp only [k8]
    rw [dite_eq_left hxe]
    have hy := hxe.choose_spec
    set y := hxe.choose
    have hφe : ∀ i, φ i y = φ i x := fun i =>
      tri_inj ((hφ i).2 y (mem_filter.mp hy.1).1) ((hφ i).2 x (mem_filter.mp hx).1)
        (congrFun hy.2 i)
    congr 1
    refine filter_congr fun e he => ?_
    have he' : e ∉ Mk := mem_compl.mp he
    have hs : D.st e y = D.st e x := by
      apply fin3_ext
      · rw [(D.st_iff y (mem_filter.mp hy.1).1 e).1, (D.st_iff x (mem_filter.mp hx).1 e).1]
        exact exists_congr fun f => and_congr_right fun hf => by
          rw [hcl e he' f hf y hy.1 x hx hφe]
      · rw [(D.st_iff y (mem_filter.mp hy.1).1 e).2, (D.st_iff x (mem_filter.mp hx).1 e).2]
        exact exists_congr fun f => and_congr_right fun hf => by
          rw [hcl e he' f hf y hy.1 x hx hφe]
    rw [hs]

end CubeRate
