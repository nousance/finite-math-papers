module

public import Review.BallsWeightsProof.Types
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Every table of bits with names in the two alphabets has them in exactly r! ways. -/

noncomputable section
namespace BallsWeights
open Finset Matrix
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A)

variable {r n : ℕ}

abbrev Lists (n r : ℕ) := (Fin n → Fin r → ℕ) × (Fin n → Fin r → ℕ)

def vals (p : Lists n r) : Fin n → Fin n → ℕ := fun i j => p.1 i ⬝ᵥ p.2 j

/-- The event U and V as a finite set. -/
def fits (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℤ) : Finset (Lists n r) :=
  {p ∈ (Fintype.piFinset fun _ => S) ×ˢ (Fintype.piFinset fun _ => T) |
    (∀ a, ∑ i, σ i * (p.1 i a : ℤ) = 0) ∧ (∀ a, ∑ j, τ j * (p.2 j a : ℤ) = 0) ∧ ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0}

/-- The same with all letters present. -/
def onto (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℤ) : Finset (Lists n r) :=
  {p ∈ fits S T H σ τ | (∀ v ∈ S, ∃ i, p.1 i = v) ∧ ∀ v ∈ T, ∃ j, p.2 j = v}

theorem single_Q (a : Fin r) : Pi.single a 1 ∈ Q r := (mem_Q _).mpr fun b => by
  by_cases h : b = a
  · subst h; simp
  · simp [h]
theorem single_A (a : Fin r) : Pi.single a 1 ∈ A r := (mem_A _).mpr (.inr ⟨a, rfl⟩)

theorem dot_perm (π : Equiv.Perm (Fin r)) (x y : Fin r → ℕ) : (x ∘ π) ⬝ᵥ (y ∘ π) = x ⬝ᵥ y :=
  Equiv.sum_comp π fun a => x a * y a

theorem unique_names (hr : 1 ≤ r) {x y x' y' : Fin n → Fin r → ℕ} (hy : ∀ j, y j ∈ A r)
    (sx : ∀ v ∈ Q r, ∃ i, x i = v) (sy : ∀ v ∈ A r, ∃ j, y j = v)
    (hy' : ∀ j, y' j ∈ A r) (sx' : ∀ v ∈ Q r, ∃ i, x' i = v)
    (e : ∀ i j, x i ⬝ᵥ y j = x' i ⬝ᵥ y' j) :
    ∃ π : Equiv.Perm (Fin r), (∀ i, x i = x' i ∘ π) ∧ ∀ j, y j = y' j ∘ π := by
  have step : ∀ a, ∃ b, ∀ i, x i a = x' i b := by
    intro a
    obtain ⟨j, hj⟩ := sy _ (single_A a)
    have col : ∀ i, x i a = x' i ⬝ᵥ y' j := fun i => by rw [← e, hj, dotProduct_single, mul_one]
    rcases (mem_A _).mp (hy' j) with h | ⟨b, h⟩
    · exfalso
      obtain ⟨i, hi⟩ := sx _ (single_Q a)
      have := col i; rw [h, dotProduct_zero, hi] at this; simp at this
    · exact ⟨b, fun i => by rw [col, h, dotProduct_single, mul_one]⟩
  choose π hπ using step
  have inj : Function.Injective π := by
    intro a b h
    obtain ⟨i, hi⟩ := sx _ (single_Q a)
    have h1 := hπ a i; have h2 := hπ b i
    rw [h, ← h2, hi] at h1
    by_contra ne
    simp [Pi.single_apply, Ne.symm ne] at h1
  let e' : Equiv.Perm (Fin r) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp inj)
  refine ⟨e', fun i => funext fun a => hπ a i, fun j => ?_⟩
  have key : ∀ v ∈ Q r, v ⬝ᵥ (y j ∘ e'.symm) = v ⬝ᵥ y' j := by
    intro v hv
    obtain ⟨i, rfl⟩ := sx' v hv
    rw [← e i j]
    have : x' i = x i ∘ e'.symm := by
      funext b; have := hπ (e'.symm b) i; rw [Function.comp, this]
      exact congrArg (x' i) (e'.apply_symm_apply b).symm
    rw [this, dot_perm]
  funext a
  have := key _ (single_Q (e' a))
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  simpa using this

theorem perm_Q (π : Equiv.Perm (Fin r)) {x : Fin r → ℕ} (h : x ∈ Q r) : x ∘ π ∈ Q r :=
  (mem_Q _).mpr fun a => (mem_Q _).mp h (π a)
theorem perm_A (π : Equiv.Perm (Fin r)) {x : Fin r → ℕ} (h : x ∈ A r) : x ∘ π ∈ A r := by
  rcases (mem_A _).mp h with rfl | ⟨a, rfl⟩
  · exact (mem_A _).mpr (.inl rfl)
  · refine (mem_A _).mpr (.inr ⟨π.symm a, ?_⟩)
    funext b; simp only [Function.comp, Pi.single_apply, Equiv.eq_symm_apply]

theorem perm_onto {S T : Finset (Fin r → ℕ)} (hS : ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ S, x ∘ π ∈ S)
    (hT : ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ T, x ∘ π ∈ T) {H : Finset (Fin n × Fin n)} {σ τ : Fin n → ℤ}
    (π : Equiv.Perm (Fin r)) {p : Lists n r} (hp : p ∈ onto S T H σ τ) :
    (((fun i => p.1 i ∘ π), (fun j => p.2 j ∘ π)) : Lists n r) ∈ onto S T H σ τ := by
  obtain ⟨hp, s1, s2⟩ := mem_filter.mp hp
  obtain ⟨hp, u1, u2, v⟩ := mem_filter.mp hp
  obtain ⟨m1, m2⟩ := mem_product.mp hp
  rw [Fintype.mem_piFinset] at m1 m2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hS π _ (m1 i),
    Fintype.mem_piFinset.mpr fun i => hT π _ (m2 i)⟩, fun a => u1 (π a), fun a => u2 (π a), fun e he => ?_⟩, ?_, ?_⟩
  · rw [dot_perm]; exact v e he
  · intro w hw; obtain ⟨i, hi⟩ := s1 _ (hS π.symm w hw)
    exact ⟨i, by simp only [hi]; funext a; simp⟩
  · intro w hw; obtain ⟨i, hi⟩ := s2 _ (hT π.symm w hw)
    exact ⟨i, by simp only [hi]; funext a; simp⟩

theorem swap_onto {S T : Finset (Fin r → ℕ)} {H : Finset (Fin n × Fin n)} {σ τ : Fin n → ℤ} {p : Lists n r} :
    p.swap ∈ onto T S (H.image Prod.swap) τ σ ↔ p ∈ onto S T H σ τ := by
  simp only [onto, fits, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap, forall_mem_image]
  have : (∀ ⦃e⦄, e ∈ H → p.2 e.2 ⬝ᵥ p.1 e.1 = 0) ↔ ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0 :=
    forall₂_congr fun e _ => by rw [dotProduct_comm]
  rw [this]; tauto

theorem perm_free {x : Fin n → Fin r → ℕ} (sx : ∀ a, ∃ i, x i = Pi.single a 1) {π ρ : Equiv.Perm (Fin r)}
    (h : ∀ i, x i ∘ π = x i ∘ ρ) : π = ρ := by
  ext b
  obtain ⟨i, hi⟩ := sx (π b)
  have := congrFun (h i) b
  rw [hi] at this
  simp only [Function.comp, Pi.single_apply, if_true] at this
  by_contra ne
  rw [if_neg (fun c => ne (congrArg Fin.val c.symm))] at this
  exact one_ne_zero this

/-- Exactly r! names for each table. -/
theorem orbit (hr : 1 ≤ r) {S T : Finset (Fin r → ℕ)} (o : (S = A r ∧ T = Q r) ∨ (S = Q r ∧ T = A r))
    (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℤ) :
    #(onto S T H σ τ) = r.factorial * #((onto S T H σ τ).image vals) := by
  have hS : ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ S, x ∘ π ∈ S := by
    rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun π x h => perm_A π h
    · exact fun π x h => perm_Q π h
  have hT : ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ T, x ∘ π ∈ T := by
    rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun π x h => perm_Q π h
    · exact fun π x h => perm_A π h
  have sS : ∀ a : Fin r, Pi.single a 1 ∈ S := by
    rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact single_A
    · exact single_Q
  rw [card_eq_sum_card_image vals, sum_const_nat (m := r.factorial), mul_comm]
  intro Z hZ
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hZ
  have e : (onto S T H σ τ).filter (fun p' => vals p' = vals p) =
      univ.image fun π : Equiv.Perm (Fin r) => (((fun i => p.1 i ∘ π), (fun j => p.2 j ∘ π)) : Lists n r) := by
    ext p'
    constructor
    · intro h
      obtain ⟨hp', eq⟩ := mem_filter.mp h
      obtain ⟨m, s1, s2⟩ := mem_filter.mp hp
      obtain ⟨m', s1', s2'⟩ := mem_filter.mp hp'
      have q := mem_product.mp (mem_filter.mp m).1
      have q' := mem_product.mp (mem_filter.mp m').1
      rw [Fintype.mem_piFinset, Fintype.mem_piFinset] at q q'
      have ev : ∀ i j, p'.1 i ⬝ᵥ p'.2 j = p.1 i ⬝ᵥ p.2 j := fun i j => congrFun (congrFun eq i) j
      rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨π, h1, h2⟩ := unique_names hr q'.1 s2' s1' q.1 s2
          (fun i j => by rw [dotProduct_comm, ev, dotProduct_comm])
        exact mem_image.mpr ⟨π, mem_univ _, Prod.ext (funext fun i => (h2 i).symm) (funext fun i => (h1 i).symm)⟩
      · obtain ⟨π, h1, h2⟩ := unique_names hr q'.2 s1' s2' q.2 s1 ev
        exact mem_image.mpr ⟨π, mem_univ _, Prod.ext (funext fun i => (h1 i).symm) (funext fun i => (h2 i).symm)⟩
    · intro h
      obtain ⟨π, -, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨perm_onto hS hT π hp, funext fun i => funext fun j => dot_perm _ _ _⟩
  rw [e, card_image_of_injective, card_univ, Fintype.card_perm, Fintype.card_fin]
  intro π ρ h
  exact perm_free (fun a => (mem_filter.mp hp).2.1 _ (sS a)) fun i => congrFun (congrArg Prod.fst h) i

/-- The number of different rows is the size of the alphabet. -/
theorem row_types {S T : Finset (Fin r → ℕ)} (sT : ∀ a : Fin r, Pi.single a 1 ∈ T)
    {H : Finset (Fin n × Fin n)} {σ τ : Fin n → ℤ} {p : Lists n r} (hp : p ∈ onto S T H σ τ) :
    #(univ.image (vals p)) = #S := by
  obtain ⟨m, s1, s2⟩ := mem_filter.mp hp
  have q := Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp m).1).1
  have e : univ.image (vals p) = S.image fun v j => v ⬝ᵥ p.2 j := by
    ext w; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨p.1 i, q i, rfl⟩
    · rintro ⟨v, hv, rfl⟩; obtain ⟨i, rfl⟩ := s1 v hv; exact ⟨i, rfl⟩
  rw [e, card_image_of_injective]
  intro v w h
  funext a
  obtain ⟨j, hj⟩ := s2 _ (sT a)
  have := congrFun h j
  simp only [hj, dotProduct_single, mul_one] at this; exact this

/-- The number of tables with names in one of the two orientations. -/
theorem named (hr : 1 ≤ r) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℤ) :
    (#((onto (A r) (Q r) H σ τ).image vals ∪ (onto (Q r) (A r) H σ τ).image vals) : ℝ) =
      (2 - if r = 1 then 1 else 0) / r.factorial *
        (((#(onto (A r) (Q r) H σ τ) : ℝ) + #(onto (Q r) (A r) H σ τ)) / 2) := by
  have h1 := orbit hr (.inl ⟨rfl, rfl⟩) H σ τ
  have h2 := orbit hr (.inr ⟨rfl, rfl⟩) H σ τ
  have f0 : (r.factorial : ℝ) ≠ 0 := by positivity
  by_cases one : r = 1
  · subst one
    have e : A 1 = Q 1 := by
      ext x; rw [mem_A, mem_Q]; constructor
      · rintro (rfl | ⟨a, rfl⟩) b
        · exact .inl rfl
        · right; rw [Subsingleton.elim b a]; simp
      · intro h
        rcases h 0 with h | h
        · left; funext b; rw [Subsingleton.elim b 0]; exact h
        · right; refine ⟨0, ?_⟩; funext b; rw [Subsingleton.elim b 0, h]; simp
    rw [e] at h1 ⊢
    rw [union_self, h1]; simp; ring
  · have dis : Disjoint ((onto (A r) (Q r) H σ τ).image vals) ((onto (Q r) (A r) H σ τ).image vals) := by
      rw [disjoint_left]; intro Z hZ hZ'
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hZ
      obtain ⟨p', hp', e⟩ := mem_image.mp hZ'
      have c1 := row_types single_Q hp
      have c2 := row_types single_A hp'
      rw [e, c1, card_A, card_Q] at c2
      have : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k _ ih => rw [pow_succ]; omega
      have := this r (by omega); omega
    rw [card_union_of_disjoint dis, if_neg one, h1, h2]; push_cast; field_simp; ring

end BallsWeights
