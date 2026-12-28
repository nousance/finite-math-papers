module

public import Review.SymmCountRecoveryProof.Digit

@[expose] public section

/-! # Counting heavy homomorphisms digit by digit (Paper 11, Lemma 7.5) -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J] {p k r : ℕ} [Fact p.Prime]

/-- Residues modulo `p^ν` on all of `L`. -/
def residues {L : Type} [AddCommGroup L] (p ν : ℕ) (f : L →+ ℤ) : L → ZMod (p^ν) :=
  fun x => (f x : ZMod (p^ν))

theorem residues_eq {L : Type} [AddCommGroup L] {p ν : ℕ} {f g : L →+ ℤ} :
    residues p ν f = residues p ν g ↔ ∀ x, ((p^ν : ℕ) : ℤ) ∣ f x - g x := by
  rw [funext_iff]
  refine forall_congr' fun x => ?_
  unfold residues
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem residue_classes {c : ℕ} (hc : CharBound p c) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K)
    {L : Type} [AddCommGroup L] (e : L ≃+ (Fin r → ℤ))
    (X : J → L) (hX : UnifSpread p K X) (F : Finset (L →+ ℤ))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 2 ≤ (p:ℝ)^k * ρ)
    (hz : ∀ f ∈ F, ρ * Fintype.card J ≤ ((univ.filter fun j => f (X j) = 0).card : ℝ)) (ν : ℕ) :
    ((F.image (residues p ν)).card : ℝ) ≤ ((2:ℝ)^((k:ℝ)*r/K + charCost p c k K ρ))^ν := by
  set N : ℝ := (2:ℝ)^((k:ℝ)*r/K + charCost p c k K ρ) with hN
  have N0 : 0 < N := by positivity
  have pz : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction ν with
  | zero =>
    have : (F.image (residues p 0)).card ≤ 1 := card_le_one.2 fun a ha b hb => by
      obtain ⟨f, _, rfl⟩ := mem_image.1 ha
      obtain ⟨g, _, rfl⟩ := mem_image.1 hb
      exact residues_eq.2 fun x => by simp
    refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
    rw [Nat.cast_one]; exact (pow_zero N).symm
  | succ ν ih =>
    obtain ⟨F', hF', himg, hinj⟩ : ∃ F' ⊆ F, F'.image (residues p (ν+1)) = F.image (residues p (ν+1)) ∧
        Set.InjOn (residues p (ν+1)) (F' : Set (L →+ ℤ)) := by
      obtain ⟨u, h1, h2, h3⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := residues p (ν+1))
        (F : Set (L →+ ℤ)) (F.image (residues p (ν+1))) (by rw [coe_image]; exact Set.surjOn_image _ _)
      exact ⟨u, by exact_mod_cast h1, h3, h2⟩
    rw [← himg, card_image_of_injOn hinj]
    have fib : ∀ a ∈ F'.image (residues p ν),
        ((F'.filter fun f => residues p ν f = a).card : ℝ) ≤ N := by
      intro a ha
      obtain ⟨f₀, hf₀, rfl⟩ := mem_image.1 ha
      set G := F'.filter fun f => residues p ν f = residues p ν f₀ with hG
      have dv : ∀ f ∈ G, ∃ g : L →+ ℤ, ∀ x, f x - f₀ x = (p:ℤ)^ν * g x := by
        intro f hf
        have h := residues_eq.1 (mem_filter.1 hf).2
        choose g hg using h
        push_cast at hg
        refine ⟨AddMonoidHom.mk' g fun a b => ?_, hg⟩
        have h1 := hg (a+b)
        rw [map_add, map_add] at h1
        have : (p:ℤ)^ν * g (a+b) = (p:ℤ)^ν * (g a + g b) := by
          rw [← h1, mul_add, ← hg, ← hg]; ring
        exact mul_left_cancel₀ (pow_ne_zero ν pz) this
      let q : (L →+ ℤ) → (L →+ ℤ) := fun f => if h : f ∈ G then (dv f h).choose else 0
      have hq : ∀ f ∈ G, ∀ x, f x - f₀ x = (p:ℤ)^ν * q f x := by
        intro f hf x
        simp only [q, dif_pos hf]
        exact (dv f hf).choose_spec x
      have back : ∀ f ∈ G, ∀ g ∈ G, (∀ x, (p:ℤ) ∣ q f x - q g x) → f = g := by
        intro f hf g hg h
        refine hinj (mem_filter.1 hf).1 (mem_filter.1 hg).1 (residues_eq.2 fun x => ?_)
        obtain ⟨t, ht⟩ := h x
        refine ⟨t, ?_⟩
        have : f x - g x = (p:ℤ)^ν * (q f x - q g x) := by rw [mul_sub, ← hq f hf, ← hq g hg]; ring
        rw [this, ht]; push_cast; ring
      have qi : Set.InjOn q (G : Set (L →+ ℤ)) := fun f hf g hg h =>
        back f hf g hg fun x => by rw [h, sub_self]; exact dvd_zero _
      rw [← card_image_of_injOn qi]
      refine digit_count hc hk K hK e X hX (G.image q)
        (Finset.Nonempty.image ⟨f₀, by rw [hG]; exact mem_filter.2 ⟨hf₀, rfl⟩⟩ q) (fun j => f₀ (X j) / (p:ℤ)^ν) ?_ ρ hρ0 hρ ?_
      · intro f' hf' g' hg' h
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hg'
        rw [back f hf g hg h]
      · intro f' hf'
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
        refine (hz f (hF' (mem_filter.1 hf).1)).trans (Nat.cast_le.2 (card_le_card fun j hj => ?_))
        have h0 := (mem_filter.1 hj).2
        have h1 := hq f hf (X j)
        rw [h0, zero_sub] at h1
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h2 : f₀ (X j) = (p:ℤ)^ν * (-(q f (X j))) := by rw [mul_neg, ← h1, neg_neg]
        rw [h2, Int.mul_ediv_cancel_left _ (pow_ne_zero ν pz)]
        ring
    have h1 : (F'.card : ℝ) ≤ N * (F'.image (residues p ν)).card := by
      rw [card_eq_sum_card_image (residues p ν) F']
      push_cast
      calc _ ≤ ∑ _a ∈ F'.image (residues p ν), N := sum_le_sum fib
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    refine h1.trans ?_
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ N0.le
    refine le_trans ?_ ih
    exact_mod_cast card_le_card (image_subset_image hF')

/-- Lemma 7.5 with explicit parameters: bounded homomorphisms vanishing on a fraction `ρ`. -/
theorem heavy_count {c : ℕ} (hc : CharBound p c) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K)
    {L : Type} [AddCommGroup L] (e : L ≃+ (Fin r → ℤ))
    (X : J → L) (hX : UnifSpread p K X) (hgen : AddSubgroup.closure (Set.range X) = ⊤)
    (F : Finset (L →+ ℤ)) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 2 ≤ (p:ℝ)^k * ρ)
    (hz : ∀ f ∈ F, ρ * Fintype.card J ≤ ((univ.filter fun j => f (X j) = 0).card : ℝ))
    (M : ℝ) (hM : ∀ f ∈ F, ∀ j, |((f (X j) : ℤ) : ℝ)| ≤ M) (n : ℕ) (hn : 2*M < (p:ℝ)^n) :
    (F.card : ℝ) ≤ (2:ℝ)^(n*((k:ℝ)*r/K + charCost p c k K ρ)) := by
  have h := residue_classes hc hk K hK e X hX F ρ hρ0 hρ hz n
  rw [card_image_of_injOn] at h
  · rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]; exact h
  · intro f hf g hg hfg
    refine AddMonoidHom.eq_of_eqOn_dense hgen ?_
    rintro _ ⟨j, rfl⟩
    have h1 := residues_eq.1 hfg (X j)
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
      have : |((f (X j) - g (X j) : ℤ) : ℝ)| < (p:ℝ)^n := by
        push_cast
        calc _ ≤ |((f (X j) : ℤ) : ℝ)| + |((g (X j) : ℤ) : ℝ)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM f hf j) (hM g hg j)
          _ < _ := by linarith
      rw [← Int.cast_abs] at this
      exact_mod_cast this)
    exact sub_eq_zero.1 h2

/-- A nonzero homomorphism vanishes on at most a fraction `2^(-1/K)` of spread labels. -/
theorem light_zero (K : ℝ) {L : Type} [AddCommGroup L] (X : J → L) (hX : UnifSpread p K X)
    (f : L →+ ℤ) (hf : f ≠ 0) :
    ((univ.filter fun j => f (X j) = 0).card : ℝ) ≤ (2:ℝ)^(-1/K) * Fintype.card J := by
  have q0 : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨⟨g, hgm⟩, hg⟩ := (AddSubgroup.isAddCyclic f.range).exists_zsmul_surjective
  have mem : ∀ x, ∃ a : ℤ, f x = g * a := fun x => by
    obtain ⟨a, ha⟩ := hg ⟨f x, x, rfl⟩
    have h1 : a • g = f x := congrArg Subtype.val ha
    exact ⟨a, by rw [← h1, smul_eq_mul, mul_comm]⟩
  have g0 : g ≠ 0 := by
    intro g0
    exact hf (by ext x; obtain ⟨a, ha⟩ := mem x; rw [ha, g0, zero_mul]; rfl)
  choose h hh using mem
  let h' : L →+ ℤ := AddMonoidHom.mk' h fun a b => by
    have h1 := hh (a+b)
    rw [map_add, hh a, hh b, ← mul_add] at h1
    exact (mul_left_cancel₀ g0 h1).symm
  have hs : Function.Surjective h' := by
    obtain ⟨x, hx⟩ : g ∈ f.range := hgm
    have h1 : h' x = 1 := by
      have := hh x
      rw [hx] at this
      exact (mul_left_cancel₀ g0 (by rw [mul_one]; exact this)).symm
    exact fun a => ⟨a • x, by rw [map_zsmul, h1, smul_eq_mul, mul_one]⟩
  have key := hX ((AddSubgroup.zmultiples (p:ℤ)).comap h') (fun x => by
    rw [AddSubgroup.mem_comap, map_nsmul, nsmul_eq_mul]
    exact Int.mem_zmultiples_iff.2 (dvd_mul_right _ _)) 0
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [AddSubgroup.index_comap_of_surjective _ hs, Int.index_zmultiples, Int.natAbs_natCast,
    Real.logb_self_eq_one p1, div_le_iff₀ q0] at key
  refine le_trans (Nat.cast_le.2 (card_le_card fun j hj => ?_)) key
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [sub_zero, AddSubgroup.mem_comap]
  have h1 := hh (X j)
  rw [(mem_filter.1 hj).2] at h1
  have : h' (X j) = 0 := (mul_eq_zero.1 h1.symm).resolve_left g0
  rw [this]; exact AddSubgroup.zero_mem _

end FiniteMath.SymmCount
