module

public import Review.CubeSectionRateProof.Exists
public import Mathlib.Data.Sym.Card

@[expose] public section
/-! # The number of descriptions -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- Functions with sum at most `T`. -/
abbrev Bdd (α : Type*) [Fintype α] (T : ℕ) := {f : α → ℕ // ∑ a, f a ≤ T}

def toSym {α : Type*} [Fintype α] {T : ℕ} (f : Bdd α T) : Sym (Option α) T :=
  ⟨∑ a, Multiset.replicate (f.1 a) (some a) + Multiset.replicate (T - ∑ a, f.1 a) none, by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
    simp only [Multiset.card_replicate]
    have := f.2
    omega⟩

lemma toSym_inj {α : Type*} [Fintype α] {T : ℕ} :
    Function.Injective (toSym : Bdd α T → Sym (Option α) T) := by
  have h : ∀ (f : Bdd α T) (a : α), Multiset.count (some a) (toSym f).1 = f.1 a := by
    intro f a
    simp only [toSym, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]
    simp
  intro f g hfg
  apply Subtype.ext
  funext a
  rw [← h f a, ← h g a, hfg]

instance {α : Type*} [Fintype α] {T : ℕ} : Finite (Bdd α T) := Finite.of_injective _ toSym_inj

lemma card_bdd (α : Type*) [Fintype α] (T : ℕ) :
    Nat.card (Bdd α T) ≤ (Fintype.card α + T).choose T := by
  refine (Nat.card_le_card_of_injective _ toSym_inj).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option]
  congr 1
  omega

variable {s h r n Δ d g B : ℕ}

abbrev KeyT (h r Δ d g B : ℕ) (𝒜 : Finset (Fin d → Fin g → ℤ)) (T n : ℕ) :=
  (Fin ((h+1)^3) → Finset (Fin h)) × (Fin r → Fin (h+1) → Fin 3) × B3 r ×
    (Fin Δ → Fin (r+1) → Fin 3) × (Fin (g+(h+1)) → (Fin g ⊕ Option (Fin h)) → Fin (2*B+1)) ×
    𝒜 × Bdd (Fin d × B3 r) T × ((Fin Δ → Fin 3) → Bdd (Fin d × Fin 3) n)

def Small.toT {𝒜 : Finset (Fin d → Fin g → ℤ)} {T n : ℕ} (κ : {κ : Key h r Δ d g B // Small 𝒜 T n κ}) :
    KeyT h r Δ d g B 𝒜 T n :=
  (κ.1.k1, κ.1.k2, κ.1.k3, κ.1.k4, κ.1.k5, ⟨κ.1.k6, κ.2.1⟩, ⟨κ.1.k7, κ.2.2.1⟩,
    fun t => ⟨κ.1.k8 t, κ.2.2.2 t⟩)

lemma Small.toT_inj {𝒜 : Finset (Fin d → Fin g → ℤ)} {T n : ℕ} :
    Function.Injective (Small.toT : {κ : Key h r Δ d g B // Small 𝒜 T n κ} → _) := by
  rintro ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ha⟩ ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, hb⟩ hab
  simp only [Small.toT, Prod.mk.injEq, Subtype.mk.injEq] at hab
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩ := hab
  have : a8 = b8 := by
    funext t
    exact congrArg Subtype.val (congrFun h8 t)
  subst this
  rfl

/-- The bound for the number of descriptions. -/
def keyBound (h r Δ d g B a T n : ℕ) : ℕ :=
  (2^h)^((h+1)^3) * (((3^(h+1))^r) * (((3^(r+1))^(r+1)) * (((3^(r+1))^Δ) *
    ((((2*B+1)^(g+(h+1)))^(g+(h+1))) * (a * (((d * (3^(r+1))^(r+1) + T).choose T) *
      (((d*3 + n).choose n)^(3^Δ))))))))

lemma card_keyT (𝒜 : Finset (Fin d → Fin g → ℤ)) (T n : ℕ) :
    Nat.card (KeyT h r Δ d g B 𝒜 T n) ≤ keyBound h r Δ d g B #𝒜 T n := by
  unfold KeyT keyBound
  simp only [Nat.card_prod]
  refine Nat.mul_le_mul (le_of_eq ?_) (Nat.mul_le_mul (le_of_eq ?_) (Nat.mul_le_mul (le_of_eq ?_)
    (Nat.mul_le_mul (le_of_eq ?_) (Nat.mul_le_mul (le_of_eq ?_) (Nat.mul_le_mul (le_of_eq ?_)
      (Nat.mul_le_mul ?_ ?_))))))
  · simp [Nat.card_eq_fintype_card]
  · simp [Nat.card_eq_fintype_card]
  · simp [Nat.card_eq_fintype_card]
  · simp [Nat.card_eq_fintype_card]
  · simp [Nat.card_eq_fintype_card]
  · simp
  · refine (card_bdd _ _).trans (le_of_eq ?_)
    simp
  · rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin Δ → Fin 3)]
    simp only [Fintype.card_fun, Fintype.card_fin]
    refine Nat.pow_le_pow_left ((card_bdd _ _).trans (le_of_eq ?_)) _
    simp

/-- Few retained counts. -/
theorem values_card (𝒜 : Finset (Fin d → Fin g → ℤ)) (T n Q : ℕ) (V : Set ℕ)
    (hV : ∀ v ∈ V, ∃ (D : Core s h r n) (κ : Key h r Δ d g B), D.F.Nonempty ∧ v = D.aQ Q ∧
      Small 𝒜 T n κ ∧ Nonempty (Desc D Q κ)) :
    V.Finite ∧ V.ncard ≤ keyBound h r Δ d g B #𝒜 T n := by
  choose D κ h1 h2 h3 h4 using fun v : V => hV v v.2
  let f : V → KeyT h r Δ d g B 𝒜 T n := fun v => Small.toT ⟨κ v, h3 v⟩
  have hf : Function.Injective f := by
    intro v w hvw
    have h5 : κ v = κ w := congrArg Subtype.val (Small.toT_inj hvw)
    apply Subtype.ext
    rw [h2 v, h2 w]
    exact (h4 v).some.unique (h5 ▸ (h4 w).some) (h1 v) (h1 w)
  have : Finite V := Finite.of_injective f hf
  refine ⟨V.toFinite, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f hf).trans (card_keyT 𝒜 T n)

end CubeRate
