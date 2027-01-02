module

public import Review.ExpansionSuppMoreProof.BoundsBasic
public import Review.ExpansionSuppMoreProof.Count
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # Placing a plane of relations on other rows -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.B

open Module Finset
open scoped Classical

variable {m n s : ℕ} {ρ δ : ℝ}

/-- Words on m labels from words on the image of e and on its complement. -/
def split (e : Fin s ↪ Fin m) (α : Type) :
    (Fin m → α) ≃ (Fin s → α) × ({k // k ∉ Set.range e} → α) :=
  ((((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))).arrowCongr (Equiv.refl α)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ α)

theorem split_fst (e : Fin s ↪ Fin m) (α : Type) (y : Fin m → α) : (split e α y).1 = y ∘ e := rfl

theorem split_snd (e : Fin s ↪ Fin m) (α : Type) (y : Fin m → α) : (split e α y).2 = fun k => y k.val := rfl

/-- A function of the coordinates `e i` has the same mean under the two product laws. -/
theorem marginal (e : Fin s ↪ Fin m) {w : Fin 3 → ℝ} (hw : ∑ a, w a = 1) (F : (Fin s → Fin 3) → ℝ) :
    ∑ y : Fin m → Fin 3, F (y ∘ e) * ∏ i, w (y i) = ∑ z : Fin s → Fin 3, F z * ∏ i, w (z i) := by
  have h : ∀ y : Fin m → Fin 3, ∏ i, w (y i) = (∏ i, w (y (e i))) * ∏ k : {k // k ∉ Set.range e}, w (y k) := by
    intro y
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) fun i => w (y i)]
    refine congrArg₂ (· * ·) ?_ rfl
    have := Fintype.prod_equiv (Equiv.ofInjective e e.injective) (fun i => w (y (e i)))
      (fun k => w (y k)) fun i => rfl
    rw [this]
    refine prod_congr ?_ fun _ _ => rfl
    ext
    simp
  rw [Fintype.sum_equiv (split e (Fin 3)) _
    (fun p => (F p.1 * ∏ i, w (p.1 i)) * ∏ k, w (p.2 k)) fun y => by
      rw [h y, split_fst, split_snd, mul_assoc]
      rfl, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  change ∑ v : {k // k ∉ Set.range e} → Fin 3, (F z * ∏ i, w (z i)) * ∏ k, w (v k) = _
  rw [← mul_sum, ← Fintype.prod_sum fun (_ : {k // k ∉ Set.range e}) a => w a]
  simp [hw]

def extend (e : Fin s ↪ Fin m) : (Fin s → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Function.ExtendByZero.linearMap ℝ ℝ e

theorem extend_apply (e : Fin s ↪ Fin m) (u : Fin s → ℝ) (i : Fin s) : extend e u (e i) = u i :=
  e.injective.extend_apply u 0 i

theorem extend_off (e : Fin s ↪ Fin m) (u : Fin s → ℝ) {k : Fin m} (hk : k ∉ Set.range e) :
    extend e u k = 0 := Function.extend_apply' _ _ _ hk

theorem extend_injective (e : Fin s ↪ Fin m) : Function.Injective (extend e) := by
  intro u v h
  funext i
  rw [← extend_apply e u, ← extend_apply e v, h]

theorem place_eq (e : Fin s ↪ Fin m) (H : V.Plane s) : V.place e H = H.map (extend e) := by
  ext u
  constructor
  · rintro ⟨h0, hu⟩
    refine ⟨u ∘ e, hu, funext fun k => ?_⟩
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      exact extend_apply e _ i
    · rw [extend_off e _ hk, h0 k hk]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun k hk => extend_off e v hk, ?_⟩
    rwa [show extend e v ∘ e = v from funext fun i => extend_apply e v i]

theorem finrank_place (e : Fin s ↪ Fin m) (H : V.Plane s) : finrank ℝ (V.place e H) = finrank ℝ H := by
  rw [place_eq]
  exact (Submodule.equivMapOfInjective (extend e) (extend_injective e) H).finrank_eq.symm

theorem sum_place (e : Fin s ↪ Fin m) (u : Fin m → ℝ) (h : ∀ k ∉ Set.range e, u k = 0) (x : Fin m → ℝ) :
    ∑ k, u k * x k = ∑ i, u (e i) * x (e i) := by
  have : ∑ k ∈ univ.map e, u k * x k = ∑ k, u k * x k := by
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    rw [h k fun ⟨i, hi⟩ => hk (mem_map.mpr ⟨i, mem_univ _, hi⟩), zero_mul]
  rw [← this, sum_map]

theorem satisfies_place (e : Fin s ↪ Fin m) (H : V.Plane s) (x : Fin m → ℝ) :
    V.Satisfies (V.place e H) x ↔ V.Satisfies H (x ∘ e) := by
  constructor
  · intro h u hu
    have := h (extend e u) ((place_eq e H).symm ▸ ⟨u, hu, rfl⟩)
    rw [sum_place e _ fun k hk => extend_off e u hk] at this
    simp only [extend_apply] at this
    exact this
  · intro h u hu
    rw [sum_place e u hu.1]
    exact h _ hu.2

theorem active_place (e : Fin s ↪ Fin m) (H : V.Plane s) :
    V.active (V.place e H) = (V.active H).map e := by
  ext k
  simp only [V.active, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨u, hu, hne⟩
    have hk : k ∈ Set.range e := by
      by_contra hk
      exact hne (hu.1 k hk)
    obtain ⟨i, rfl⟩ := hk
    exact ⟨i, ⟨_, hu.2, hne⟩, rfl⟩
  · rintro ⟨i, ⟨u, hu, hne⟩, rfl⟩
    exact ⟨extend e u, (place_eq e H).symm ▸ ⟨u, hu, rfl⟩, by rwa [extend_apply]⟩

theorem entry_sum (ρ δ : ℝ) : ∑ a, V.entry ρ δ a = 1 := by
  rw [Fin.sum_univ_three]
  simp [V.entry]
  ring

theorem mass_place (e : Fin s ↪ Fin m) (H : V.Plane s) (ρ δ : ℝ) :
    V.mass ρ δ (V.place e H) = V.mass ρ δ H := by
  have h := marginal e (entry_sum ρ δ) fun z => if V.Satisfies H fun i => V.letter (z i) then 1 else 0
  simp only [ite_mul, one_mul, zero_mul] at h
  refine Eq.trans (sum_congr rfl fun y _ => if_congr ?_ rfl rfl) h
  exact satisfies_place e H _

theorem one_place (e : Fin s ↪ Fin m) (H : V.Plane s) (i : Fin s) :
    V.one (V.place e H) (e i) = V.one H i := by
  have h := card_local e e.injective fun z : Fin s → Bool =>
    V.Satisfies H (Function.update (fun k => V.sign (z k)) i 0)
  have h' : (univ.filter fun y : Fin m → Bool =>
      V.Satisfies (V.place e H) (Function.update (fun k => V.sign (y k)) (e i) 0)) =
      univ.filter fun y : Fin m → Bool =>
        V.Satisfies H (Function.update (fun k => V.sign ((y ∘ e) k)) i 0) := by
    refine filter_congr fun y _ => ?_
    rw [satisfies_place]
    refine iff_of_eq (congrArg _ ?_)
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · rw [Function.comp_apply, Function.update_of_ne (e.injective.ne hk), Function.update_of_ne hk]
      rfl
  rw [V.one, V.one, h', div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h

theorem gain_place (e : Fin s ↪ Fin m) (H : V.Plane s) : V.gain (V.place e H) = V.gain H := by
  unfold V.gain
  rw [active_place, sum_map]
  exact sum_congr rfl fun i _ => by rw [one_place, mass_place]

theorem pr_place (H : V.Plane m) (ρ δ : ℝ) :
    V.pr ρ δ {x : V.Draw m n | V.Holds (.inl H) x} = V.mass ρ δ H ^ n :=
  Supp.S.pr_holds (n := n) (.inl H)

theorem placed (e : Fin s ↪ Fin m) (H : V.Plane s) : finrank ℝ (V.place e H) = finrank ℝ H ∧
    V.active (V.place e H) = (V.active H).map e ∧ V.gain (V.place e H) = V.gain H ∧
    ∀ ρ δ : ℝ, V.mass ρ δ (V.place e H) = V.mass ρ δ H ∧
      V.pr ρ δ {x : V.Draw m n | V.Holds (.inl (V.place e H)) x} = V.mass ρ δ H ^ n :=
  ⟨finrank_place e H, active_place e H, gain_place e H, fun ρ δ => ⟨mass_place e H ρ δ, by
    rw [pr_place, mass_place]⟩⟩

end FiniteMath.Boundary.Expansion.SuppMore.B
end
