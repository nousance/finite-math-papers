module

public import Review.DiagonalIdentitiesProof.Words

@[expose] public section

/-! # Column permutations and injections -/

set_option autoImplicit false

noncomputable section
namespace DiagonalIdentities
open Finset
open scoped Nat Classical

variable {m n d e : ℕ}

/-- The injections that choose a one in each row. -/
def inj (H : Fin m → Fin n → Bool) : ℕ := #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- The permutations that extend an injection. -/
def ext (π f : Fin m → Fin n) : Finset (Equiv.Perm (Fin n)) := {τ | ∀ i, τ (π i) = f i}

lemma transport {f f' : Fin m → Fin n} (hf : Function.Injective f) (hf' : Function.Injective f') :
    ∃ g : Equiv.Perm (Fin n), ∀ i, g (f i) = f' i := by
  let e : {x // x ∈ Set.range f} ≃ {x // x ∈ Set.range f'} := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective f' hf')
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩]
  have : (Equiv.ofInjective f hf).symm ⟨f i, ⟨i, rfl⟩⟩ = i := Equiv.ofInjective_symm_apply hf i
  change ((Equiv.ofInjective f' hf') ((Equiv.ofInjective f hf).symm ⟨f i, ⟨i, rfl⟩⟩)).1 = f' i
  rw [this]; rfl

lemma ext_card {π f f' : Fin m → Fin n} (hf : Function.Injective f) (hf' : Function.Injective f') : #(ext π f) = #(ext π f') := by
  obtain ⟨g, hg⟩ := transport hf hf'
  apply card_nbij' (fun τ => τ.trans g) (fun τ => τ.trans g.symm)
  · intro τ hτ
    have := (mem_filter.1 (mem_coe.1 hτ)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i => by simp [this i, hg i]⟩)
  · intro τ hτ
    have := (mem_filter.1 (mem_coe.1 hτ)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i => by simp [this i, ← hg i]⟩)
  · intro τ _; ext x; simp
  · intro τ _; ext x; simp

lemma sum_ext {π : Fin m → Fin n} (hπ : Function.Injective π) (P : (Fin m → Fin n) → Prop) :
    #{τ : Equiv.Perm (Fin n) | P fun i => τ (π i)} = #{f : Fin m → Fin n | Function.Injective f ∧ P f} * #(ext π π) := by
  have maps : ∀ τ ∈ (univ.filter fun τ : Equiv.Perm (Fin n) => P fun i => τ (π i)),
      (fun i => τ (π i)) ∈ univ.filter fun f : Fin m → Fin n => Function.Injective f ∧ P f := by
    intro τ hτ
    exact mem_filter.2 ⟨mem_univ _, τ.injective.comp hπ, (mem_filter.1 hτ).2⟩
  rw [card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin n) => fun i => τ (π i)) (by intro τ hτ; exact mem_coe.2 (maps τ (mem_coe.1 hτ)))]
  rw [sum_congr rfl (g := fun _ => #(ext π π)), sum_const, smul_eq_mul]
  intro f hf
  obtain ⟨h1, h2⟩ := (mem_filter.1 hf).2
  rw [ext_card hπ h1, filter_filter]
  congr 1
  ext τ
  simp only [ext, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩ i; exact congrFun h i
  · intro h
    have : (fun i => τ (π i)) = f := funext h
    exact ⟨by rw [this]; exact h2, this⟩

lemma injections : #{f : Fin m → Fin n | Function.Injective f} = n.descFactorial m := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin n)), Fintype.card_embedding_eq]
  simp

/-- The fraction of the column permutations that succeed. -/
theorem fraction {π : Fin m → Fin n} (hπ : Function.Injective π) (H : Fin m → Fin n → Bool) :
    (#{τ : Equiv.Perm (Fin n) | ∀ i, H i (τ (π i)) = true} : ℝ) / n ! = inj H / n.descFactorial m := by
  have a : #{τ : Equiv.Perm (Fin n) | ∀ i, H i (τ (π i)) = true} = inj H * #(ext π π) := by
    unfold inj
    convert sum_ext hπ fun f => ∀ i, H i (f i) = true
  have b := sum_ext hπ fun _ => True
  simp only [and_true, filter_true, card_univ, Fintype.card_perm, Fintype.card_fin] at b
  rw [injections] at b
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have b' : (n ! : ℝ) = n.descFactorial m * #(ext π π) := by exact_mod_cast b
  have c0 : (#(ext π π) : ℝ) ≠ 0 := by intro c; rw [c, mul_zero] at b'; exact f0.ne' b'
  rw [a, b']
  push_cast
  rw [mul_div_mul_right _ _ c0]

lemma regular_perm (τ : Equiv.Perm (Fin n)) {Y : Fin m → Fin n → Bool} (h : Regular d e Y) :
    Regular d e fun i j => Y i (τ j) := by
  refine ⟨fun i => ?_, fun j => h.2 (τ j)⟩
  rw [← h.1 i]
  apply card_bij (fun j _ => τ j)
  · intro j hj; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
  · intro j _ j' _ e; exact τ.injective e
  · intro j hj
    exact ⟨τ.symm j, mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 hj).2⟩, by simp⟩

/-- Double counting of pairs of a table and a permutation. -/
theorem average (π : Fin m → Fin n) (E : (Fin m → Fin n → Bool) → Prop)
    (hE : ∀ (τ : Equiv.Perm (Fin n)) Y, E Y → E fun i j => Y i (τ j)) :
    ∑ Y : Fin m → Fin n → Bool with Regular d e Y ∧ E Y, #{τ : Equiv.Perm (Fin n) | ∀ i, Y i (τ (π i)) = true} =
      n ! * #{Y : Fin m → Fin n → Bool | Regular d e Y ∧ E Y ∧ ∀ i, Y i (π i) = true} := by
  have s : ∀ σ : Equiv.Perm (Fin n), #{Y : Fin m → Fin n → Bool | (Regular d e Y ∧ E Y) ∧ ∀ i, Y i (σ (π i)) = true} =
      #{Y : Fin m → Fin n → Bool | Regular d e Y ∧ E Y ∧ ∀ i, Y i (π i) = true} := by
    intro σ
    apply card_nbij' (fun Y i j => Y i (σ j)) (fun Y i j => Y i (σ.symm j))
    · intro Y hY
      obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.1 (mem_coe.1 hY)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, regular_perm σ h1, hE σ Y h2, h3⟩)
    · intro Y hY
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hY)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨regular_perm σ.symm h1, hE σ.symm Y h2⟩, fun i => by simpa using h3 i⟩)
    · intro Y _; funext i j; simp
    · intro Y _; funext i j; simp
  calc _ = ∑ Y : Fin m → Fin n → Bool with Regular d e Y ∧ E Y, ∑ σ : Equiv.Perm (Fin n), if ∀ i, Y i (σ (π i)) = true then 1 else 0 := by
        apply sum_congr rfl; intro Y _; rw [card_filter]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ Y : Fin m → Fin n → Bool with Regular d e Y ∧ E Y, if ∀ i, Y i (σ (π i)) = true then 1 else 0 :=
        sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), #{Y : Fin m → Fin n → Bool | Regular d e Y ∧ E Y ∧ ∀ i, Y i (π i) = true} := by
        apply sum_congr rfl; intro σ _
        rw [← s σ, ← card_filter, filter_filter]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

end DiagonalIdentities
