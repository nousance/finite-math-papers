module

public import Review.DiagonalFormalProof.Series
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Index functions constant on cycles, and distinct lists -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFormal
open Finset
open scoped Nat Classical

variable {V : Type*} [Fintype V] {A : Type*} [CommRing A] (w : V → A)

/-- The power sums. -/
def pw (r : ℕ) : A := ∑ v, w v ^ r

/-- Summing over one index for each cycle gives the product of the power sums. -/
theorem sum_cyc {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ∑ i ∈ univ.filter (fun i : Fin N → V => ∀ u, i (π u) = i u), ∏ u, w (i u) = (π.partition.parts.map (pw w)).prod := by
  let q : Fin N → Quotient (Equiv.Perm.SameCycle.setoid π) := Quotient.mk _
  have hq : ∀ u v, q u = q v ↔ π.SameCycle u v := fun u v => Quotient.eq (r := Equiv.Perm.SameCycle.setoid π)
  have hout : ∀ c, q c.out = c := fun c => Quotient.out_eq c
  have e1 : ∑ i ∈ univ.filter (fun i : Fin N → V => ∀ u, i (π u) = i u), ∏ u, w (i u) =
      ∑ j : Quotient (Equiv.Perm.SameCycle.setoid π) → V, ∏ u, w (j (q u)) := by
    symm
    refine sum_bij (fun j _ => j ∘ q) ?_ ?_ ?_ ?_
    · intro j _
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
      intro u
      rw [(hq (π u) u).mpr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))]
    · intro j _ j' _ h
      ext c
      rw [← hout c]; exact congrFun h _
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hz : ∀ u v, π.SameCycle u v → i u = i v := by
        have hp : ∀ (k : ℕ) u, i ((π ^ k) u) = i u := by
          intro k; induction k with
          | zero => intro u; simp
          | succ k ih => intro u; rw [pow_succ', Equiv.Perm.mul_apply, hi, ih]
        intro u v h
        obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
        rw [← hk, hp]
      refine ⟨fun c => i c.out, mem_univ _, ?_⟩
      funext u
      exact hz _ _ ((hq _ _).mp (hout (q u)))
    · intro j _; rfl
  have e2 : ∀ j : Quotient (Equiv.Perm.SameCycle.setoid π) → V, ∏ u, w (j (q u)) = ∏ c, w (j c) ^ #(univ.filter fun u => q u = c) := by
    intro j
    rw [← prod_fiberwise univ q]
    refine prod_congr rfl fun c _ => ?_
    rw [prod_congr rfl fun u hu => by rw [(mem_filter.mp hu).2], prod_const]
  have e3 : ∑ j : Quotient (Equiv.Perm.SameCycle.setoid π) → V, ∏ c, w (j c) ^ #(univ.filter fun u => q u = c) =
      ∏ c, pw w #(univ.filter fun u => q u = c) := by
    simp only [pw]
    rw [prod_univ_sum]; simp
  rw [e1, sum_congr rfl fun j _ => e2 j, e3, Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Equiv.Perm.cycleType_def,
    Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate, ← prod_filter_mul_prod_filter_not univ (fun c => c.out ∈ π.supportFinset)]
  have hsup : ∀ c, c.out ∈ π.supportFinset → (univ.filter fun u => q u = c) = (π.cycleOf c.out).supportFinset := by
    intro c hc
    ext u
    rw [Equiv.Perm.mem_supportFinset_cycleOf_iff, mem_filter, and_iff_left hc]
    simp only [mem_univ, true_and]
    conv_lhs => rw [← hout c, hq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  congr 1
  · refine prod_bij (fun c _ => π.cycleOf c.out) ?_ ?_ ?_ ?_
    · intro c hc
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_filter.mp hc).2
    · intro c hc c' hc' h
      have h1 : c'.out ∈ (π.cycleOf c'.out).supportFinset := by
        rw [Equiv.Perm.mem_supportFinset_cycleOf_iff]; exact ⟨Equiv.Perm.SameCycle.refl _ _, (mem_filter.mp hc').2⟩
      rw [← h, Equiv.Perm.mem_supportFinset_cycleOf_iff] at h1
      rw [← hout c, ← hout c']; exact (hq _ _).mpr h1.1
    · intro σ hσ
      have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hσ
      obtain ⟨a, ha⟩ : σ.supportFinset.Nonempty := by
        rw [nonempty_iff_ne_empty, ne_eq, Equiv.Perm.supportFinset_eq_empty_iff]; exact h1.1.ne_one
      have h2 := Equiv.Perm.cycle_is_cycleOf ha hσ
      have h3 : π.SameCycle (q a).out a := (hq _ _).mp (hout _)
      refine ⟨q a, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [← Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff, h3.cycleOf_eq, ← h2]; exact hσ
      · rw [h3.cycleOf_eq, ← h2]
    · intro c hc
      rw [hsup c (mem_filter.mp hc).2]; rfl
  · have h1 : ∀ c ∈ univ.filter (fun c => ¬ c.out ∈ π.supportFinset), pw w #(univ.filter fun u => q u = c) = pw w 1 := by
      intro c hc
      have h2 : π c.out = c.out := by simpa using (mem_filter.mp hc).2
      have : (univ.filter fun u => q u = c) = {c.out} := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        conv_lhs => rw [← hout c, hq]
        constructor
        · intro h
          exact (Equiv.Perm.SameCycle.eq_of_right h h2)
        · rintro rfl; exact Equiv.Perm.SameCycle.refl _ _
      rw [this, card_singleton]
    rw [prod_congr rfl h1, prod_const]
    congr 1
    rw [← card_compl]
    refine card_bij (fun c _ => c.out) (fun c hc => mem_compl.mpr (mem_filter.mp hc).2) (fun c _ c' _ h => by rw [← hout c, h, hout]) ?_
    intro a ha
    have h2 : π a = a := by simpa using ha
    have h3 : π.SameCycle (q a).out a := (hq _ _).mp (hout _)
    have h4 := Equiv.Perm.SameCycle.eq_of_right h3 h2
    exact ⟨q a, mem_filter.mpr ⟨mem_univ _, by rw [h4]; exact mem_compl.mp ha⟩, h4⟩

/-- The power sums with the sign of a cycle. -/
def xs (r : ℕ) : A := -(-1) ^ r * pw w r

theorem prod_xs (m : Multiset ℕ) : (m.map (xs w)).prod = (m.map fun r => -(-1 : A) ^ r).prod * (m.map (pw w)).prod := by
  rw [show m.map (xs w) = m.map (fun r => -(-1 : A) ^ r * pw w r) from rfl, Multiset.prod_map_mul]

theorem sign_parts {N : ℕ} (π : Equiv.Perm (Fin N)) : (π.partition.parts.map fun r => -(-1 : A) ^ r).prod = ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, Equiv.Perm.sign_of_cycleType']
  rw [show (-(-1 : A) ^ 1) = 1 by ring, one_pow, mul_one]
  induction π.cycleType using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons]; push_cast; ring

/-- The signs of the permutations that fix a list cancel unless its entries are distinct. -/
theorem sum_signs {N : ℕ} (i : Fin N → V) :
    ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => ∀ u, i (π u) = i u), (((Equiv.Perm.sign π : ℤˣ) : ℤ) : A) = if Function.Injective i then 1 else 0 := by
  split_ifs with h
  · have : univ.filter (fun π : Equiv.Perm (Fin N) => ∀ u, i (π u) = i u) = {1} := by
      ext π; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hπ => by ext u; rw [h (hπ u)]; rfl, fun hπ => by subst hπ; simp⟩
    rw [this]; simp
  · rw [Function.Injective] at h; push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    refine sum_involution (fun π _ => π * Equiv.swap a b) ?_ ?_ ?_ ?_
    · intro π _; rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]; simp
    · intro π _ _ h
      have h1 : Equiv.swap a b = 1 := mul_left_cancel (a := π) (by rw [h, mul_one])
      exact hne (by simpa using (congrArg (fun σ : Equiv.Perm (Fin N) => σ b) h1))
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      intro u
      rw [Equiv.Perm.mul_apply, hπ]
      rcases eq_or_ne u a with rfl | h1
      · rw [Equiv.swap_apply_left, hab]
      rcases eq_or_ne u b with rfl | h2
      · rw [Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro π _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Lists of distinct entries are sets with an order. -/
theorem sum_inj (N : ℕ) : ∑ i ∈ univ.filter (fun i : Fin N → V => Function.Injective i), ∏ u, w (i u) =
    (N ! : A) * ∑ t ∈ powersetCard N univ, ∏ v ∈ t, w v := by
  have hm : ∀ i ∈ univ.filter (fun i : Fin N → V => Function.Injective i), univ.image i ∈ powersetCard N univ := by
    intro i hi
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_image_of_injective _ (mem_filter.mp hi).2, card_univ, Fintype.card_fin]⟩
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hc := (mem_powersetCard.mp ht).2
  have e : ∀ i ∈ (univ.filter (fun i : Fin N → V => Function.Injective i)).filter (fun i => univ.image i = t), ∏ u, w (i u) = ∏ v ∈ t, w v := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    rw [← h2, prod_image (fun a _ b _ h => (mem_filter.mp h1).2 h)]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  congr 2
  have : Fintype.card (Fin N ≃ t) = N ! := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hc])), Fintype.card_fin]
  rw [← this, ← card_univ]
  symm
  refine card_bij (fun e _ => fun u => (e u : V)) ?_ ?_ ?_
  · intro e _
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun a b h => e.injective (Subtype.ext h), ?_⟩
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ (e u).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  · intro e _ e' _ h
    ext u; exact congrFun h u
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have h1 : ∀ u, i u ∈ t := fun u => by rw [← hi.2]; exact mem_image_of_mem _ (mem_univ _)
    refine ⟨Equiv.ofBijective (fun u => ⟨i u, h1 u⟩) ⟨fun a b h => hi.1 (congrArg Subtype.val h), fun v => ?_⟩, mem_univ _, rfl⟩
    have h2 : (v : V) ∈ univ.image i := by rw [hi.2]; exact v.2
    obtain ⟨u, _, hu⟩ := mem_image.mp h2
    exact ⟨u, Subtype.ext hu⟩

theorem coeff_prod (N : ℕ) : PowerSeries.coeff N (∏ v, (1 + PowerSeries.X * PowerSeries.C (w v))) = ∑ t ∈ powersetCard N univ, ∏ v ∈ t, w v := by
  rw [prod_one_add, map_sum, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h h' h' <;> first | (exfalso; omega) | simp

/-- The product of 1 + t w_v is Ψ_1. -/
theorem prod_eq_Psi [Algebra ℝ A] : ∏ v, (1 + PowerSeries.X * PowerSeries.C (w v)) = Psi (xs w) 1 := by
  ext1 N
  rw [coeff_prod, coeff_Psi]
  have h1 := sum_perms N (fun m => (m.map (xs w)).prod)
  have h2 : ∑ π : Equiv.Perm (Fin N), (π.partition.parts.map (xs w)).prod = (N ! : A) * ∑ t ∈ powersetCard N univ, ∏ v ∈ t, w v := by
    simp only [prod_xs, sign_parts, ← sum_cyc, mul_sum]
    simp only [sum_filter]
    rw [sum_comm, ← mul_sum, ← sum_inj, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, ← sum_mul, sum_signs]; split_ifs <;> simp
  rw [h2] at h1
  have h3 : (N ! : A) * ∑ t ∈ powersetCard N univ, ∏ v ∈ t, w v = (N ! : ℝ) • ∑ t ∈ powersetCard N univ, ∏ v ∈ t, w v := by
    rw [Algebra.smul_def]; simp
  rw [h3] at h1
  have h4 : (N ! : ℝ) ≠ 0 := by positivity
  have h5 := congrArg (fun y => (N ! : ℝ)⁻¹ • y) h1
  simpa only [smul_smul, inv_mul_cancel₀ h4, one_smul] using h5

/-- The product of 1 + t w_v without the cycles of length one and two. -/
theorem prod_split [Algebra ℝ A] : ∏ v, (1 + PowerSeries.X * PowerSeries.C (w v)) = Ek (xs w) 1 * Ek (xs w) 2 * Psi (xs w) 3 := by
  rw [prod_eq_Psi, Psi_step _ 1 le_rfl, Psi_step _ 2 (by norm_num), mul_assoc]

end DiagonalFormal
