module

public import Review.BallsAlgorithmProof.Defs

@[expose] public section

/-! Every difference with a kinds of rows and b kinds of columns has a! b! labelings. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

variable {m n a b : ℕ}

/-- A pattern with a type for each line. -/
abbrev Lab (m n a b : ℕ) := (Fin a → Fin b → SignType) × (Fin m → Fin a) × (Fin n → Fin b)

def Distinct (W : Fin a → Fin b → SignType) : Prop :=
  (∀ s s', (∀ t, W s t = W s' t) → s = s') ∧ ∀ t t', (∀ s, W s t = W s t') → t = t'

def labels (d : Fin m → Fin n → SignType) (a b : ℕ) : Finset (Lab m n a b) :=
  univ.filter fun p => Distinct p.1 ∧ Function.Surjective p.2.1 ∧ Function.Surjective p.2.2 ∧
    ∀ i j, d i j = p.1 (p.2.1 i) (p.2.2 j)

def rowsOf (d : Fin m → Fin n → SignType) : Finset (Fin n → SignType) := univ.image d
def colsOf (d : Fin m → Fin n → SignType) : Finset (Fin m → SignType) := univ.image fun j i => d i j

def build (d : Fin m → Fin n → SignType) (e : rowsOf d ≃ Fin a) (f : colsOf d ≃ Fin b) : Lab m n a b :=
  (fun s t => (e.symm s).1 (mem_image.1 (f.symm t).2).choose,
    fun i => e ⟨d i, mem_image_of_mem _ (mem_univ i)⟩, fun j => f ⟨fun i => d i j, mem_image_of_mem (fun j i => d i j) (mem_univ j)⟩)

lemma build_val (d : Fin m → Fin n → SignType) (e : rowsOf d ≃ Fin a) (f : colsOf d ≃ Fin b) (i : Fin m) (j : Fin n) :
    (build d e f).1 ((build d e f).2.1 i) ((build d e f).2.2 j) = d i j := by
  unfold build
  simp only [Equiv.symm_apply_apply]
  generalize_proofs h
  exact congrFun h.choose_spec.2 i

lemma build_mem (d : Fin m → Fin n → SignType) (e : rowsOf d ≃ Fin a) (f : colsOf d ≃ Fin b) : build d e f ∈ labels d a b := by
  have hτ : Function.Surjective (build d e f).2.1 := by
    intro s
    obtain ⟨i, -, hi⟩ := mem_image.1 (e.symm s).2
    refine ⟨i, ?_⟩
    change e _ = s
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    exact Subtype.ext hi
  have hκ : Function.Surjective (build d e f).2.2 := by
    intro t
    obtain ⟨j, -, hj⟩ := mem_image.1 (f.symm t).2
    refine ⟨j, ?_⟩
    change f _ = t
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    exact Subtype.ext hj
  refine mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, hτ, hκ, fun i j => (build_val d e f i j).symm⟩
  · intro s s' h
    obtain ⟨i, rfl⟩ := hτ s
    obtain ⟨i', rfl⟩ := hτ s'
    have : d i = d i' := by
      funext j
      rw [← build_val d e f i j, ← build_val d e f i' j]; exact h _
    change e _ = e _
    congr 1; exact Subtype.ext this
  · intro s s' h
    obtain ⟨i, rfl⟩ := hκ s
    obtain ⟨i', rfl⟩ := hκ s'
    have : (fun j => d j i) = fun j => d j i' := by
      funext j
      rw [← build_val d e f j i, ← build_val d e f j i']; exact h _
    change f _ = f _
    congr 1; exact Subtype.ext this

theorem card_labels (d : Fin m → Fin n → SignType) (a b : ℕ) :
    #(labels d a b) = if #(rowsOf d) = a ∧ #(colsOf d) = b then a.factorial * b.factorial else 0 := by
  have h : #(labels d a b) = Fintype.card ((rowsOf d ≃ Fin a) × (colsOf d ≃ Fin b)) := by
    symm
    rw [← card_univ]
    refine card_bij (fun p _ => build d p.1 p.2) (fun p _ => build_mem d _ _) ?_ ?_
    · rintro ⟨e, f⟩ - ⟨e', f'⟩ - h
      have h1 := congrArg (fun p : Lab m n a b => p.2.1) h
      have h2 := congrArg (fun p : Lab m n a b => p.2.2) h
      refine Prod.ext (Equiv.ext ?_) (Equiv.ext ?_)
      · rintro ⟨x, hx⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact congrFun h1 i
      · rintro ⟨x, hx⟩
        obtain ⟨j, -, rfl⟩ := mem_image.1 hx
        exact congrFun h2 j
    · rintro ⟨W, τ, κ⟩ hp
      obtain ⟨hW, hτ, hκ, hd⟩ := (mem_filter.1 hp).2
      simp only at hW hτ hκ hd
      have e1 : ∀ i i', d i = d i' → τ i = τ i' := by
        intro i i' h; refine hW.1 _ _ fun t => ?_
        obtain ⟨j, rfl⟩ := hκ t
        rw [← hd, ← hd, h]
      have e2 : ∀ j j', (fun i => d i j) = (fun i => d i j') → κ j = κ j' := by
        intro j j' h; refine hW.2 _ _ fun s => ?_
        obtain ⟨i, rfl⟩ := hτ s
        rw [← hd, ← hd]; exact congrFun h i
      have c1 : ∀ x : rowsOf d, ∃ i, d i = x.1 := fun x => by obtain ⟨i, -, h⟩ := mem_image.1 x.2; exact ⟨i, h⟩
      have c2 : ∀ x : colsOf d, ∃ j, (fun i => d i j) = x.1 := fun x => by obtain ⟨j, -, h⟩ := mem_image.1 x.2; exact ⟨j, h⟩
      choose g1 hg1 using c1
      choose g2 hg2 using c2
      let e : rowsOf d ≃ Fin a := Equiv.ofBijective (fun x => τ (g1 x)) ⟨by
        intro x y h
        refine Subtype.ext ?_
        rw [← hg1 x, ← hg1 y]; funext j; rw [hd, hd]; simp only at h; rw [h], by
        intro s; obtain ⟨i, rfl⟩ := hτ s
        exact ⟨⟨d i, mem_image_of_mem _ (mem_univ i)⟩, e1 _ _ (hg1 _)⟩⟩
      let f : colsOf d ≃ Fin b := Equiv.ofBijective (fun x => κ (g2 x)) ⟨by
        intro x y h
        refine Subtype.ext ?_
        rw [← hg2 x, ← hg2 y]; funext j; rw [hd, hd]; simp only at h; rw [h], by
        intro s; obtain ⟨i, rfl⟩ := hκ s
        exact ⟨⟨fun j => d j i, mem_image_of_mem (fun j i => d i j) (mem_univ i)⟩, e2 _ _ (hg2 _)⟩⟩
      have h1 : (build d e f).2.1 = τ := by funext i; exact e1 _ _ (hg1 _)
      have h2 : (build d e f).2.2 = κ := by funext i; exact e2 _ _ (hg2 _)
      refine ⟨(e, f), mem_univ _, Prod.ext ?_ (Prod.ext h1 h2)⟩
      funext s t
      obtain ⟨i, rfl⟩ := hτ s
      obtain ⟨j, rfl⟩ := hκ t
      have := build_val d e f i j
      rw [h1, h2] at this
      exact this.trans (hd i j)
  rw [h, Fintype.card_prod]
  have key : ∀ {α : Type} (S : Finset α) (a : ℕ), Fintype.card (S ≃ Fin a) = if #S = a then a.factorial else 0 := by
    intro α S a
    by_cases h : #S = a
    · rw [ite_eq_left h, Fintype.card_equiv (S.equivFinOfCardEq h), Fintype.card_coe, h]
    · rw [ite_eq_right h, Fintype.card_eq_zero_iff]
      exact ⟨fun e => h (by have := Fintype.card_congr e; simpa using this)⟩
  have k1 : Fintype.card (rowsOf d ≃ Fin a) = if #(rowsOf d) = a then a.factorial else 0 := by convert key (rowsOf d) a
  have k2 : Fintype.card (colsOf d ≃ Fin b) = if #(colsOf d) = b then b.factorial else 0 := by convert key (colsOf d) b
  rw [k1, k2]
  split_ifs <;> simp_all

end BallsAlg
