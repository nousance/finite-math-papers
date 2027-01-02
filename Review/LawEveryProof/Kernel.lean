module

public import FiniteMath.Corank.Corner
public import FiniteMath.FiniteLaw.JSSLiftGraph
public import FiniteMath.FiniteLaw.JSSLiftSupport

@[expose] public section

/-!
# Small coranks: lifting the kernel

Lemma "Lifting the kernel". A matrix over `ℤ_q` of corank at least `k` over `ℚ_q` has `k` pivot positions and a
parameterization `V` of kernel vectors modulo `q^J` that is the identity at the pivots. The pivots are sorted, so
that they are given by a set of `k` positions. If the kernel modulo `q` has no nonzero vector of weight at most
`τ n`, then every `V z` with `z ≠ 0` has more than `τ n` nonzero entries.

The letters act through the natural numbers `coeff J x s`, the residues of the letters modulo `q^J`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset Matrix

variable {q : ℕ} [Fact q.Prime] {ι : Type} {n k : ℕ}

/-- The residue of the letter `x s` modulo `q^J`, as a natural number. -/
def coeff (J : ℕ) (x : ι → ℤ_[q]) (s : ι) : ℕ := (PadicInt.toZModPow J (x s)).val

lemma coeff_cast (J : ℕ) (x : ι → ℤ_[q]) (s : ι) :
    ((coeff J x s : ℕ) : ZMod (q ^ J)) = PadicInt.toZModPow J (x s) :=
  ZMod.natCast_zmod_val _

lemma coeff_mod (hJ : 0 < J) (x : ι → ℤ_[q]) (s : ι) :
    ((coeff J x s : ℕ) : ZMod q) = PadicInt.toZMod (x s) :=
  (JSS.modQ_val hJ _).trans (JSS.modQ_toZModPow hJ _)

/-- Distinct residues of the letters modulo `q` stay distinct for the coefficients. -/
lemma coeff_injective (hJ : 0 < J) {x : ι → ℤ_[q]} (hx : Function.Injective fun s => PadicInt.toZMod (x s)) :
    Function.Injective fun s => ((coeff J x s : ℕ) : ZMod q) := by
  intro s t h
  apply hx
  simpa only [coeff_mod hJ] using h

/-- Sorting the pivots: a parameterization that is the identity at the positions of an embedding can be
re-indexed to be the identity at the sorted positions. -/
theorem sort_pivots {R : Type*} [AddCommMonoid R] (I : Fin k ↪ Fin n) (V : (Fin k → R) →+ (Fin n → R))
    (hI : ∀ z i, V z (I i) = z i) :
    ∃ (S : Corner.Positions n k) (V' : (Fin k → R) →+ (Fin n → R)),
      (∀ z i, V' z (Corner.pick S i) = z i) ∧ ∀ z, ∃ z', V' z = V z' := by
  let S : Corner.Positions n k := ⟨univ.image I, by
    rw [card_image_of_injective _ I.injective, card_univ, Fintype.card_fin]⟩
  have hrange : Set.range (Corner.pick S) = Set.range I := by
    rw [Corner.pick, range_orderEmbOfFin]
    simp [S]
  have h (i : Fin k) : ∃ j, Corner.pick S j = I i := by
    change I i ∈ Set.range (Corner.pick S)
    rw [hrange]
    exact ⟨i, rfl⟩
  choose g hg using h
  let T : (Fin k → R) →+ (Fin k → R) := {
    toFun z := z ∘ g
    map_zero' := rfl
    map_add' _ _ := rfl }
  refine ⟨S, V.comp T, ?_, fun z => ⟨T z, rfl⟩⟩
  intro z i
  have hi : Corner.pick S i ∈ Set.range I := hrange ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := hi
  have hji : g j = i := (S.val.orderEmbOfFin S.property).injective ((hg j).trans hj)
  rw [AddMonoidHom.comp_apply, ← hj, hI]
  exact congrArg z hji

/-- The kernel equations of `V` modulo `q^J`, for a matrix of letters. -/
def Kills (J : ℕ) (x : ι → ℤ_[q]) {m : ℕ} (X : Matrix (Fin m) (Fin n) ι)
    (V : (Fin k → ZMod (q ^ J)) →+ (Fin n → ZMod (q ^ J))) : Prop :=
  ∀ z i, ∑ j, ((coeff J x (X i j) : ℕ) : ZMod (q ^ J)) * V z j = 0

/-- The first claim of the lemma, with sorted pivots. -/
theorem lift_kernel (x : ι → ℤ_[q]) {m : ℕ} (X : Matrix (Fin m) (Fin n) ι)
    (hr : (X.map fun s => (x s : ℚ_[q])).rank + k ≤ n) (J : ℕ) :
    ∃ (S : Corner.Positions n k) (V : (Fin k → ZMod (q ^ J)) →+ (Fin n → ZMod (q ^ J))),
      (∀ z i, V z (Corner.pick S i) = z i) ∧ Kills J x X V := by
  have hr' : ((X.map x).map fun z : ℤ_[q] => (z : ℚ_[q])).rank + k ≤ n := by
    rwa [Matrix.map_map]
  obtain ⟨I, R, hI, hR⟩ := JSS.padic_full_lift (X.map x) hr' J
  let V : (Fin k → ZMod (q ^ J)) →+ (Fin n → ZMod (q ^ J)) := {
    toFun z j := ∑ l, R j l * z l
    map_zero' := by funext j; simp
    map_add' z z' := by funext j; simp [mul_add, sum_add_distrib] }
  have hpiv (z : Fin k → ZMod (q ^ J)) (i : Fin k) : V z (I i) = z i := by
    change ∑ l, R (I i) l * z l = z i
    rw [hI i]
    simp [Pi.single_apply]
  have hkill : Kills J x X V := by
    intro z i
    change ∑ j, ((coeff J x (X i j) : ℕ) : ZMod (q ^ J)) * ∑ l, R j l * z l = 0
    have h (l : Fin k) : ∑ j, ((coeff J x (X i j) : ℕ) : ZMod (q ^ J)) * R j l = 0 := by
      have := congrFun (hR i) l
      rw [Finset.sum_apply] at this
      simp only [coeff, ZMod.natCast_zmod_val]
      simpa only [JSS.nsmul_val_G, Pi.zero_apply, Matrix.map_apply] using this
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    simp_rw [← mul_assoc, ← sum_mul, h l, zero_mul]
  obtain ⟨S, V', hS, hV'⟩ := sort_pivots I V hpiv
  refine ⟨S, V', hS, fun z i => ?_⟩
  obtain ⟨z', hz'⟩ := hV' z
  rw [hz']
  exact hkill z' i

/-- The second claim of the lemma: without sparse kernel vectors modulo `q`, every nonzero `V z` is dense. -/
theorem dense_of_kills (hJ : 0 < J) (x : ι → ℤ_[q]) {m : ℕ} (X : Matrix (Fin m) (Fin n) ι) {τ : ℝ}
    (hs : ∀ u : Fin n → ZMod q, u ≠ 0 → (X.map fun s => PadicInt.toZMod (x s)) *ᵥ u = 0 →
      τ * n < (#{j | u j ≠ 0} : ℝ))
    {S : Corner.Positions n k} {V : (Fin k → ZMod (q ^ J)) →+ (Fin n → ZMod (q ^ J))}
    (hS : ∀ z i, V z (Corner.pick S i) = z i) (hV : Kills J x X V) {z : Fin k → ZMod (q ^ J)} (hz : z ≠ 0) :
    τ * n < (#{j | V z j ≠ 0} : ℝ) := by
  have hv : V z ≠ 0 := by
    intro h
    apply hz
    funext i
    rw [← hS z i, h]
    rfl
  obtain ⟨u, hu, hker, hsupp⟩ := JSS.first_kernel_digit (fun i j => coeff J x (X i j)) (V z) hv
    (fun i => by simpa only [nsmul_eq_mul] using hV z i)
  have hu' : (X.map fun s => PadicInt.toZMod (x s)) *ᵥ u = 0 := by
    funext i
    simpa only [mulVec, dotProduct, Matrix.map_apply, coeff_mod hJ, Pi.zero_apply] using hker i
  refine (hs u hu hu').trans_le ?_
  have hle : #{j | u j ≠ 0} ≤ #{j | V z j ≠ 0} := by
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact fun h => hj (hsupp j h)
  exact_mod_cast hle

end FiniteMath.LawEvery.Small
