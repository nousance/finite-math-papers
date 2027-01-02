module

public import Review.LawMoreProof.Gap
public import Review.LawMoreProof.Blocks
public import FiniteMath.FiniteLaw.JSSMultiplierLift
public import FiniteMath.FiniteLaw.JSSExtremizerAlphabet
public import FiniteMath.FiniteLaw.JSSExtremizerSubspace
public import FiniteMath.FiniteLaw.JSSSpecializationRank

@[expose] public section

/-! The residues of the letters have the symmetries of the letters. So the strict gap for subspaces can be
stated with the original symmetries. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {A : Finset ℂ}

def letter (s : A) : Algebra.adjoin ℤ (A : Set ℂ) := ⟨s, Algebra.subset_adjoin s.2⟩

def Separates (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) : Prop :=
  (∀ s : A, (s : ℂ) ≠ 0 → IsUnit (f (letter s))) ∧
  (∀ s s' : A, s ≠ s' → IsUnit (f (letter s - letter s'))) ∧
  ∀ x y u v : A, (x * y : ℂ) ≠ u * v → IsUnit (f (letter x * letter y - letter u * letter v))

def residue (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) (s : A) : ZMod q := PadicInt.toZMod (f (letter s))

def reduced (μ : ℂ → ℝ) (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) (z : ZMod q) : ℝ :=
  ∑ s : A, if residue f s = z then μ s else 0

def symmetries (μ : ℂ → ℝ) : Set ℂ := {g | g ≠ 0 ∧ ∀ x, μ (g * x) = μ x}

def Induces (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) (g : ℂ) (u : ZMod q) : Prop :=
  ∀ s s' : A, (s' : ℂ) = g * s ↔ residue f s' = u * residue f s

variable {f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]} {μ : ℂ → ℝ}

theorem rank_le (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) (m n : ℕ) (M : Matrix (Fin m) (Fin n) A) :
    (M.map fun s => (f (letter s) : ℚ_[q])).rank ≤ (M.map fun s => (s : ℂ)).rank :=
  JSS.rank_specialization_le (M.map letter) (PadicInt.Coe.ringHom.comp f) (Subalgebra.val _).toRingHom
    Subtype.val_injective

theorem unit_ne {z : ℤ_[q]} (h : IsUnit z) : PadicInt.toZMod z ≠ 0 := (h.map PadicInt.toZMod).ne_zero

theorem residue_injective (hf : Separates f) : Function.Injective (residue f) := by
  intro s s' h
  by_contra hne
  refine unit_ne (hf.2.1 s s' hne) ?_
  rw [map_sub, map_sub, sub_eq_zero]
  exact h

theorem residue_zero (hf : Separates f) (s : A) : residue f s = 0 ↔ (s : ℂ) = 0 := by
  constructor
  · intro h
    by_contra hne
    exact unit_ne (hf.1 s hne) h
  · intro h
    have h1 : letter s = 0 := Subtype.ext h
    rw [residue, h1, map_zero, map_zero]

theorem residue_mul (hf : Separates f) (x y u v : A) :
    residue f x * residue f y = residue f u * residue f v ↔ (x * y : ℂ) = u * v := by
  constructor
  · intro h
    by_contra hne
    refine unit_ne (hf.2.2 x y u v hne) ?_
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, sub_eq_zero]
    exact h
  · intro h
    have h1 : letter x * letter y = letter u * letter v := Subtype.ext h
    have h2 := congrArg (fun z => PadicInt.toZMod (f z)) h1
    simp only [map_mul] at h2
    exact h2

/-- The probabilities as a function on the letters. -/
def weights (A : Finset ℂ) (μ : ℂ → ℝ) (s : A) : ℝ := μ s

theorem reduced_eq (μ : ℂ → ℝ) (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) :
    reduced μ f = JSS.symbolMass (weights A μ) (residue f) := by
  funext z
  unfold reduced JSS.symbolMass weights
  congr!

theorem weights_pos (hμ : Law A μ) (s : A) : 0 < weights A μ s := (hμ.1 s).2 s.2

theorem weights_sum (hμ : Law A μ) : ∑ s, weights A μ s = 1 := (sum_coe_sort A μ).trans hμ.2.2

theorem symmetries_iff (hμ : Law A μ) : symmetries μ =
    {t | JSS.Multipliers.IsLawMultiplier (weights A μ) (Subtype.val : A → ℂ) t} := by
  rw [← LawExamples.symmetries_eq Subtype.val_injective (weights_pos hμ)]
  have h : LawExamples.mass (Subtype.val : A → ℂ) (weights A μ) = μ := by
    funext y
    by_cases hy : y ∈ A
    · exact LawExamples.mass_letter (w := weights A μ) Subtype.val_injective ⟨y, hy⟩
    · have h0 : μ y = 0 := le_antisymm (not_lt.1 fun h => hy ((hμ.1 y).1 h)) (hμ.2.1 y)
      rw [h0]
      exact sum_eq_zero fun s _ => ite_eq_right fun (h : (s : ℂ) = y) => hy (h ▸ s.2)
  unfold symmetries LawExamples.symmetries
  rw [h]

theorem lift (hA : 2 ≤ #A) (hμ : Law A μ) (hf : Separates f) {u : ZMod q} (hu : u ≠ 0)
    (h : ∀ z, reduced μ f (u * z) = reduced μ f z) : ∃ g ∈ symmetries μ, Induces f g u := by
  have hnz : ∃ s : A, (s : ℂ) ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hA
    by_cases h0 : x = 0
    · exact ⟨⟨y, hy⟩, fun h => hxy (h0.trans h.symm)⟩
    · exact ⟨⟨x, hx⟩, h0⟩
  rw [reduced_eq] at h
  obtain ⟨t, ht, hinc⟩ := JSS.Multipliers.lift_multiplier (weights A μ) (weights_pos hμ) (Subtype.val : A → ℂ)
    Subtype.val_injective (residue f) (residue_injective hf) (residue_zero hf)
    (fun i j l m => (residue_mul hf i j l m).1) hnz (Units.mk0 u hu) (fun z => by
      rw [JSS.Extremizer.affine_apply, add_zero, Units.val_mk0]
      exact h z)
  exact ⟨t, by rw [symmetries_iff hμ]; exact ht, fun s s' => (hinc s s').symm⟩

theorem residue_symmetries (A : Finset ℂ) (hA : 2 ≤ #A) (μ : ℂ → ℝ) (hμ : Law A μ)
    (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) (hf : Separates f) :
    (∀ u : ZMod q, u ≠ 0 → (∀ z, reduced μ f (u * z) = reduced μ f z) → ∃ g ∈ symmetries μ, Induces f g u) ∧
    ∀ g ∈ symmetries μ, ∃ u : ZMod q, u ≠ 0 ∧ (∀ z, reduced μ f (u * z) = reduced μ f z) ∧ Induces f g u := by
  refine ⟨fun u hu h => lift hA hμ hf hu h, fun g hg => ?_⟩
  rw [symmetries_iff hμ] at hg
  obtain ⟨hg0, σ, hσw, hσ⟩ := hg
  obtain ⟨s₀, hs₀⟩ : ∃ s : A, (s : ℂ) ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hA
    by_cases h0 : x = 0
    · exact ⟨⟨y, hy⟩, fun h => hxy (h0.trans h.symm)⟩
    · exact ⟨⟨x, hx⟩, h0⟩
  have hb₀ : residue f s₀ ≠ 0 := fun h => hs₀ ((residue_zero hf s₀).1 h)
  have hb₁ : residue f (σ s₀) ≠ 0 := fun h => by
    have := (residue_zero hf _).1 h
    rw [hσ] at this
    exact mul_ne_zero hg0 hs₀ this
  set u := residue f (σ s₀) / residue f s₀ with hu
  have hu0 : u ≠ 0 := div_ne_zero hb₁ hb₀
  have key (s : A) : residue f (σ s) = u * residue f s := by
    have h1 : residue f (σ s) * residue f s₀ = residue f (σ s₀) * residue f s :=
      (residue_mul hf _ _ _ _).2 (by rw [hσ, hσ]; ring)
    rw [hu, div_mul_eq_mul_div, eq_div_iff hb₀, h1]
  refine ⟨u, hu0, fun z => ?_, fun s s' => ?_⟩
  · unfold reduced
    rw [← σ.sum_comp]
    refine sum_congr rfl fun s _ => ?_
    have h1 : μ (σ s) = μ s := hσw s
    simp only [key, h1, mul_right_inj' hu0]
  · rw [← hσ, ← key]
    exact ⟨fun h => congrArg _ (Subtype.ext h), fun h => congrArg _ (residue_injective hf h)⟩

def zeroBlock {m : ℕ} (V : Submodule (ZMod q) (Fin m → ZMod q)) (d : ℕ) : Prop :=
  ∃ S : Finset (Fin m), #S = d ∧ ∀ v ∈ V, ∀ i ∈ S, v i = 0

def copyBlock (μ : ℂ → ℝ) (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) {m : ℕ}
    (V : Submodule (ZMod q) (Fin m → ZMod q)) (d : ℕ) : Prop :=
  ∃ S : Finset (Fin m), #S = d + 1 ∧ ∃ r ∈ S, ∀ i ∈ S, ∃ g ∈ symmetries μ, ∃ u : ZMod q,
    Induces f g u ∧ ∀ v ∈ V, v i = u * v r

theorem strict_gap (A : Finset ℂ) (μ : ℂ → ℝ) (hμ : Law A μ) (hn : ∃ x ∈ A, ∃ y ∈ A, μ x ≠ μ y)
    (f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q]) (hf : Separates f) (d : ℕ) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (V : Submodule (ZMod q) (Fin m → ZMod q)),
      Module.finrank (ZMod q) V + d = m → ¬zeroBlock V d → ¬copyBlock μ f V d →
      (∑ v : Fin m → ZMod q, if v ∈ V then ∏ i, reduced μ f (v i) else 0) ≤ bound A μ d - η := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  have hA : 2 ≤ #A := one_lt_card.2 ⟨x, hx, y, hy, fun h => hxy (congrArg μ h)⟩
  have hb := residue_injective hf
  have hw := weights_pos hμ
  obtain ⟨η, hη, hgap⟩ := JSS.Extremizer.subspace_uniform_gap (reduced μ f)
    (by rw [reduced_eq]; exact JSS.symbolMass_nonneg fun i => (hw i).le)
    (by rw [reduced_eq]; exact JSS.Extremizer.symbolMass_sum (weights_sum hμ))
    (by rw [reduced_eq]; exact JSS.Extremizer.symbolMass_nonuniform hb hw ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩) d hd
  refine ⟨η, hη, fun m V hV h1 h2 => ?_⟩
  have hbound : max (reduced μ f 0 ^ d) (JSS.Extremizer.collision (reduced μ f) d) = bound A μ d := by
    have e1 : reduced μ f 0 = μ 0 := by
      unfold reduced
      simp only [residue_zero hf]
      by_cases h0 : (0 : ℂ) ∈ A
      · rw [sum_eq_single (⟨0, h0⟩ : A)]
        · simp
        · exact fun s _ hs => ite_eq_right fun h => hs (Subtype.ext h)
        · simp
      · rw [le_antisymm (not_lt.1 fun h => h0 ((hμ.1 0).1 h)) (hμ.2.1 0)]
        exact sum_eq_zero fun s _ => ite_eq_right fun (h : (s : ℂ) = 0) => h0 (h ▸ s.2)
    have e2 : JSS.Extremizer.collision (reduced μ f) d = ∑ x ∈ A, μ x ^ (d + 1) := by
      rw [reduced_eq, JSS.Extremizer.symbolMass_collision hb]
      exact sum_coe_sort A fun x => μ x ^ (d + 1)
    rw [e1, e2, bound]
  rw [← hbound]
  have hdim := V.finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  refine le_trans (le_of_eq ?_) (hgap (Fin m) V (by omega) ?_ ?_)
  · exact sum_congr rfl fun v _ => rfl
  · rintro ⟨p, hp, h⟩
    refine h1 ⟨univ.filter p, ?_, fun v hv i hi => h v hv ⟨i, (mem_filter.1 hi).2⟩⟩
    rw [← hp, Fintype.card_subtype]
  · rintro ⟨p, hp, ⟨r, hr⟩, h⟩
    have hrS : r ∉ univ.filter p := fun h => hr (mem_filter.1 h).2
    refine h2 ⟨insert r (univ.filter p), ?_, r, mem_insert_self _ _, fun i hi => ?_⟩
    · rw [card_insert_of_notMem hrS, ← hp, Fintype.card_subtype]
    · by_cases hir : i = r
      · refine ⟨1, ⟨one_ne_zero, fun x => by rw [one_mul]⟩, 1, fun s s' => ?_, fun v _ => by rw [hir, one_mul]⟩
        rw [one_mul, one_mul, hb.eq_iff]
        exact Subtype.val_injective.eq_iff
      · have hpi : p i := (mem_filter.1 (mem_of_mem_insert_of_ne hi hir)).2
        obtain ⟨u, hu, hv⟩ := h ⟨i, hpi⟩
        obtain ⟨g, hg, hgu⟩ := lift hA hμ hf u.ne_zero fun z => by
          have := hu z
          rwa [JSS.Extremizer.affine_apply, add_zero] at this
        exact ⟨g, hg, u, hgu, hv⟩

end FiniteMath.LawSteps
