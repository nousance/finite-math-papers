module

public import Review.BinaryProductProof.GrowColumns

@[expose] public section

/-! # Oriented lists of forms whose pivots are the axes -/

noncomputable section
namespace SignProjection.Grow

open Finset Spanning
open scoped Classical Nat

variable {r a b q : ℕ}

/-- `y` is a pivot position. -/
def Pivot (C : Fin b → Space r) (y : Fin b) : Prop := C y ∉ Submodule.span ℝ (C '' {z | z < y})

/-- The list spans and each pivot is an axis, up to sign. -/
def Frame (C : Fin b → Space r) : Prop :=
  Full C ∧ ∀ y, Pivot C y → ∃ j, C y = Pi.single j 1 ∨ C y = -Pi.single j 1

theorem span_signs {C C' : Fin b → Space r} (h : ∀ y, C' y = C y ∨ C' y = -C y) (Z : Set (Fin b)) :
    Submodule.span ℝ (C' '' Z) = Submodule.span ℝ (C '' Z) := by
  have key : ∀ {C C' : Fin b → Space r}, (∀ y, C' y = C y ∨ C' y = -C y) →
      Submodule.span ℝ (C' '' Z) ≤ Submodule.span ℝ (C '' Z) := by
    intro C C' h
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    have m : C y ∈ Submodule.span ℝ (C '' Z) := Submodule.subset_span ⟨y, hy, rfl⟩
    rcases h y with e | e <;> rw [e]
    · exact m
    · exact Submodule.neg_mem _ m
  exact le_antisymm (key h) (key fun y => (h y).imp Eq.symm fun e => by rw [e, neg_neg])

theorem pivot_signs {C C' : Fin b → Space r} (h : ∀ y, C' y = C y ∨ C' y = -C y) (y : Fin b) :
    Pivot C' y ↔ Pivot C y := by
  unfold Pivot
  rw [span_signs h]
  rcases h y with e | e <;> rw [e]
  rw [Submodule.neg_mem_iff]

theorem full_signs {C C' : Fin b → Space r} (h : ∀ y, C' y = C y ∨ C' y = -C y) : Full C' ↔ Full C := by
  unfold Full
  rw [← Set.image_univ, ← Set.image_univ, span_signs h]

theorem frame_signs {C C' : Fin b → Space r} (h : ∀ y, C' y = C y ∨ C' y = -C y) : Frame C' ↔ Frame C := by
  unfold Frame
  rw [full_signs h]
  refine and_congr Iff.rfl (forall_congr' fun y => ?_)
  rw [pivot_signs h]
  refine imp_congr Iff.rfl (exists_congr fun j => ?_)
  rcases h y with e | e <;> rw [e]
  rw [neg_inj, or_comm, neg_eq_iff_eq_neg]

theorem axis_normal (j : Fin r) : Normal (Pi.single j 1 : Space r) :=
  ⟨j, by simp, fun _ hi => Pi.single_eq_of_ne hi.ne _⟩

/-- For normalized forms this is the condition in the definition of `A`. -/
theorem frame_iff {C : Fin b → Space r} (normal : ∀ y, Normal (C y)) :
    Frame C ↔ pivots C = axesOf univ := by
  constructor
  · rintro ⟨full, h⟩
    have sub : pivots C ⊆ axesOf univ := by
      intro f hf
      obtain ⟨y, hy, rfl⟩ := mem_pivots.mp hf
      obtain ⟨j, e | e⟩ := h y hy
      · rw [e]; exact mem_axesOf.mpr (mem_univ j)
      · exact ((axis_normal j).not_neg (e ▸ normal y)).elim
    refine Subset.antisymm sub fun f hf => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.mp hf
    by_contra no
    have all : (Pi.single j 1 : Space r) ∈ spanP (axesOf (univ.erase j)) := by
      have top : (Pi.single j 1 : Space r) ∈ spanP (pivots C) := by
        rw [span_pivots, show _ = _ from full]; trivial
      refine Submodule.span_mono (fun g hg => ?_) top
      obtain ⟨i, -, rfl⟩ := mem_image.mp (sub hg)
      exact mem_coe.mpr (mem_axesOf.mpr (mem_erase.mpr ⟨fun e => no (by rw [← e]; exact hg), mem_univ i⟩))
    have := mem_span_axes.mp all j (notMem_erase _ _)
    rw [Pi.single_eq_same] at this
    norm_num at this
  · intro h
    constructor
    · unfold Full
      rw [← span_pivots, h, eq_top_iff]
      exact fun f _ => mem_span_axes.mpr fun i hi => (hi (mem_univ i)).elim
    · intro y hy
      have := mem_pivots.mpr ⟨y, hy, rfl⟩
      rw [h] at this
      obtain ⟨j, -, e⟩ := mem_image.mp this
      exact ⟨j, Or.inl e.symm⟩

/-- Oriented lists of distinct forms with sign values on `P`, whose pivots are the axes. -/
def oriented (P : Finset (Space r)) (b : ℕ) : Set (Fin b → Space r) :=
  {C | (∀ y, Good (C y) P) ∧ Dis C ∧ Frame C}

theorem oriented_eq (hr : 1 ≤ r) {P : Finset (Space r)} (sp : Spans P) (t : ℕ) :
    (oriented P (r+t)).ncard = 2^(r+t) * A (tests P) univ t := by
  have fin := tests_finite sp
  have mem : ∀ f, f ∈ fin.toFinset ↔ Normal f ∧ Good f P := fun f => fin.mem_toFinset
  have nz : ∀ {f : Space r}, Good f P → f ≠ 0 := by
    rintro f good rfl
    refine compatible_ne hr (full_univ sp) (c := 0) (fun k => ?_) rfl
    exact good _ (P.equivFin.symm k).property
  have card : A (tests P) univ t = #(walks fin.toFinset univ (r+t)) := by
    conv_lhs => rw [← fin.coe_toFinset, A_eq, card_univ, Fintype.card_fin]
  let ψ : (Fin (r+t) → Bool) × (Fin (r+t) → Space r) → Fin (r+t) → Space r :=
    fun p y => if p.1 y then p.2 y else -p.2 y
  have hψ : ∀ p y, ψ p y = p.2 y ∨ ψ p y = -p.2 y := fun p y => by
    simp only [ψ]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have im : oriented P (r+t) = ((univ ×ˢ walks fin.toFinset univ (r+t)).image ψ : Finset _) := by
    ext C
    rw [mem_coe, mem_image]
    constructor
    · rintro ⟨good, dis, frame⟩
      let C' : Fin (r+t) → Space r := fun y => if Normal (C y) then C y else -C y
      have e : ∀ y, C' y = C y ∨ C' y = -C y := fun y => by
        simp only [C']; split
        · exact Or.inl rfl
        · exact Or.inr rfl
      have n : ∀ y, Normal (C' y) := fun y => by
        simp only [C']; split
        · assumption
        · exact (normal_or (nz (good y))).resolve_left ‹_›
      refine ⟨(fun y => decide (Normal (C y)), C'), mem_product.mpr ⟨mem_univ _, mem_walks.mpr ⟨fun y => ?_, ?_, ?_⟩⟩, ?_⟩
      · refine (mem _).mpr ⟨n y, fun x hx => ?_⟩
        change IsSign (C' y ⬝ᵥ x)
        rcases e y with h | h <;> rw [h]
        · exact good y x hx
        · rw [neg_dotProduct]; exact (good y x hx).opp
      · intro x y h
        change C' x = C' y at h
        by_contra ne
        have := dis x y ne
        rcases e x with a | a <;> rcases e y with b | b <;> rw [a, b] at h
        · exact this.1 h
        · exact this.2 h
        · exact this.2 (by rw [← h, neg_neg])
        · exact this.1 (neg_injective h)
      · exact (frame_iff n).mp ((frame_signs e).mpr frame)
      · funext y
        simp only [ψ, C', decide_eq_true_eq]
        split <;> simp
    · rintro ⟨⟨s, C'⟩, h, rfl⟩
      obtain ⟨h1, h2, h3⟩ := mem_walks.mp (mem_product.mp h).2
      have n := fun y => ((mem _).mp (h1 y)).1
      refine ⟨fun y x hx => ?_, fun x y ne => ?_, (frame_signs (hψ _)).mpr ((frame_iff n).mpr h3)⟩
      · have := ((mem _).mp (h1 y)).2 x hx
        rcases hψ (s, C') y with e | e <;> rw [e]
        · exact this
        · rw [neg_dotProduct]; exact this.opp
      · have a : C' x ≠ C' y := fun e => ne (h2 e)
        have b : C' x ≠ -C' y := fun e => (n y).not_neg (e ▸ n x)
        have c : -C' x ≠ C' y := fun e => b (by rw [← e, neg_neg])
        rcases hψ (s, C') x with e | e <;> rcases hψ (s, C') y with e' | e' <;> rw [e, e'] <;> simp [a, b, c]
  have inj : Set.InjOn ψ ((univ ×ˢ walks fin.toFinset univ (r+t) :
      Finset ((Fin (r+t) → Bool) × (Fin (r+t) → Space r))) : Set _) := by
    rintro ⟨s, C⟩ h ⟨s', C'⟩ h' e
    have n := fun y => ((mem _).mp ((mem_walks.mp (mem_product.mp (mem_coe.mp h)).2).1 y)).1
    have n' := fun y => ((mem _).mp ((mem_walks.mp (mem_product.mp (mem_coe.mp h')).2).1 y)).1
    have each : ∀ y, s y = s' y ∧ C y = C' y := by
      intro y
      have := congrFun e y
      simp only [ψ] at this
      cases h1 : s y <;> cases h2 : s' y <;> simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at this
      · exact ⟨rfl, neg_injective this⟩
      · exact ((n y).not_neg (this ▸ n' y)).elim
      · exact ((n' y).not_neg (this ▸ n y)).elim
      · exact ⟨rfl, this⟩
    exact Prod.ext (funext fun y => (each y).1) (funext fun y => (each y).2)
  rw [im, Set.ncard_coe_finset, card_image_of_injOn inj, card_product, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, card]

/-! ## Signed coordinate permutations -/

theorem span_equiv (S : Space r ≃ₗ[ℝ] Space r) (C : Fin b → Space r) (Z : Set (Fin b)) (x : Space r) :
    S x ∈ Submodule.span ℝ ((fun y => S (C y)) '' Z) ↔ x ∈ Submodule.span ℝ (C '' Z) := by
  have e : (fun y => S (C y)) '' Z = S.toLinearMap '' (C '' Z) := by rw [← Set.image_comp]; rfl
  rw [e, ← Submodule.map_span]
  exact ⟨fun ⟨y, hy, h⟩ => S.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem pivot_equiv (S : Space r ≃ₗ[ℝ] Space r) (C : Fin b → Space r) (y : Fin b) :
    Pivot (fun y => S (C y)) y ↔ Pivot C y := not_congr (span_equiv S C _ _)

theorem oriented_le {P P' : Finset (Space r)} (sp : Spans P) (h : SameOrbit P P') (hr : 1 ≤ r) (t : ℕ) :
    (oriented P (r+t)).ncard ≤ (oriented P' (r+t)).ncard := by
  obtain ⟨g, ⟨σ, ε, hε, hg⟩, c⟩ := sameOrbit_iff.mp h
  have sp' := h.spans sp
  -- a signed coordinate permutation preserves the scalar product
  have adj : ∀ f x, g f ⬝ᵥ g x = f ⬝ᵥ x := by
    intro f x
    unfold dotProduct
    rw [← Equiv.sum_comp σ fun i => f i * x i]
    refine sum_congr rfl fun i _ => ?_
    rw [hg, hg]
    linear_combination (f (σ i) * x (σ i)) * sign_sq (hε i)
  have axis : ∀ j, ∃ k, g (Pi.single j 1) = Pi.single k 1 ∨ g (Pi.single j 1) = -Pi.single k 1 := by
    intro j
    refine ⟨σ.symm j, ?_⟩
    have e : g (Pi.single j 1) = ε (σ.symm j) • (Pi.single (σ.symm j) 1 : Space r) := by
      funext i
      rw [hg, Pi.smul_apply, smul_eq_mul]
      by_cases h : i = σ.symm j
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (by rw [← e, Equiv.symm_apply_apply])]
        simp
    rw [e]
    rcases hε (σ.symm j) with s | s <;> rw [s]
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (by rw [neg_smul, one_smul])
  have finite : (oriented P' (r+t)).Finite := by
    by_contra inf
    have := Set.Infinite.ncard inf
    have pos := oriented_eq hr sp' t
    rw [this] at pos
    refine inf ?_
    have sub : oriented P' (r+t) ⊆ (Fintype.piFinset fun _ : Fin (r+t) =>
        (compatible_finite (full_univ sp')).toFinset : Finset (Fin (r+t) → Space r)) := by
      intro C hC
      rw [mem_coe, Fintype.mem_piFinset]
      exact fun y => (Set.Finite.mem_toFinset _).mpr fun k => hC.1 y _ (P'.equivFin.symm k).property
    exact (finite_toSet _).subset sub
  refine Set.ncard_le_ncard_of_injOn (fun C y => g (C y)) ?_ ?_ finite
  · rintro C ⟨good, dis, full, frame⟩
    refine ⟨fun y => ?_, dis.map g, full.map g, fun y hy => ?_⟩
    · exact (c.good (adj (C y))).mpr (good y)
    · obtain ⟨j, e⟩ := frame y ((pivot_equiv g C y).mp hy)
      obtain ⟨k, e'⟩ := axis j
      refine ⟨k, ?_⟩
      rcases e with e | e <;> rcases e' with e' | e' <;> simp only [e, map_neg, e', neg_neg]
      · exact Or.inl trivial
      · exact Or.inr trivial
      · exact Or.inr trivial
      · exact Or.inl trivial
  · intro C _ C' _ e
    exact funext fun y => g.injective (congrFun e y)

/-- The number of column lists depends only on the orbit. -/
theorem A_invariant (hr : 1 ≤ r) {P P' : Finset (Space r)} (sp : Spans P) (h : SameOrbit P P') (t : ℕ) :
    A (tests P) univ t = A (tests P') univ t := by
  have sp' := h.spans sp
  have e := le_antisymm (oriented_le sp h hr t) (oriented_le sp' h.symm hr t)
  rw [oriented_eq hr sp, oriented_eq hr sp'] at e
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) _) e

theorem tests_ncard_invariant {P P' : Finset (Space r)} (hr : 1 ≤ r) (sp : Spans P) (h : SameOrbit P P') :
    (tests P).ncard = (tests P').ncard := by
  have key : ∀ {P P' : Finset (Space r)}, Spans P → SameOrbit P P' → (tests P).ncard ≤ (tests P').ncard := by
    intro P P' sp h
    obtain ⟨g, -, c⟩ := sameOrbit_iff.mp h
    have sp' := h.spans sp
    have nz : ∀ {f : Space r}, Good f P' → f ≠ 0 := by
      rintro f good rfl
      exact compatible_ne hr (full_univ sp') (c := 0) (fun k => good _ (P'.equivFin.symm k).property) rfl
    have ex : ∀ f, ∃ f', ∀ x, f ⬝ᵥ g.symm x = f' ⬝ᵥ x := exists_transpose g.symm
    choose τ ht using ex
    have back : ∀ f x, τ f ⬝ᵥ g x = f ⬝ᵥ x := fun f x => by rw [← ht, LinearEquiv.symm_apply_apply]
    have good : ∀ f, Good f P → Good (τ f) P' := fun f h => (c.good (back f)).mpr h
    refine Set.ncard_le_ncard_of_injOn (fun f => if Normal (τ f) then τ f else -τ f) ?_ ?_ (tests_finite sp')
    · rintro f ⟨n, h⟩
      change (if Normal (τ f) then τ f else -τ f) ∈ tests P'
      split
      · exact ⟨‹_›, good f h⟩
      · exact ⟨(normal_or (nz (good f h))).resolve_left ‹_›, fun x hx => by
          rw [neg_dotProduct]; exact (good f h x hx).opp⟩
    · rintro f ⟨n, -⟩ f' ⟨n', -⟩ e
      have e : τ f = τ f' ∨ τ f = -τ f' := by
        simp only at e
        split at e <;> split at e
        · exact Or.inl e
        · exact Or.inr e
        · exact Or.inr (by rw [← e, neg_neg])
        · exact Or.inl (neg_injective e)
      have dot : ∀ {f f' : Space r}, (∀ x, f ⬝ᵥ x = f' ⬝ᵥ x) → f = f' := fun h => funext fun i => by
        simpa using h (Pi.single i 1)
      rcases e with e | e
      · exact dot fun x => by rw [← back, e, back]
      · have : f = -f' := dot fun x => by rw [← back, e, neg_dotProduct, back, neg_dotProduct]
        exact (n'.not_neg (this ▸ n)).elim
  exact le_antisymm (key sp h) (key (h.spans sp) h.symm)

end SignProjection.Grow
