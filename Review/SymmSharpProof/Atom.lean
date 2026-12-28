module

public import Review.SymmSharpProof.Mod

@[expose] public section

/-! # The atom estimate for rational vectors

The reduction from vectors to square blocks over a finite field follows
`SymmNameCoreProof.Atom`. Conditioning is with respect to the Bernoulli
law on the unused positions.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset FiniteMath.SymmName Module
open scoped Classical

variable {p μ : ℝ}

theorem atom_rat (p0 : 0 < p) (p1 : p < 1) (μ0 : 0 < μ)
    (h e : ℕ) (hh : 0 < h) (mom : SmallMoment p μ h)
    (M : Fin (2*h) → Matrix (Fin e) (Fin e) ℚ)
    (hM : ∀ a, IsUnit (M a)) (c : Fin e → ℚ) :
    mass (prob p) (univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ i, (if x i then M i.1 i.2 else 0) = c) ≤ μ^e := by
  obtain ⟨N, hN, g, hg⟩ := common_den fun p : Fin (2*h) × Fin e × Fin e => M p.1 p.2.1 p.2.2
  let A : Fin (2*h) → Matrix (Fin e) (Fin e) ℤ := fun a => Matrix.of fun i j => g (a, i, j)
  have hA : ∀ a, (A a).map (Int.cast : ℤ → ℚ) = (N:ℚ) • M a := by
    intro a; ext i j; simpa [A] using hg (a, i, j)
  have hdet : ∀ a, (A a).det ≠ 0 := by
    intro a h0
    have h1 : ((A a).map (Int.cast : ℤ → ℚ)).det = 0 := by
      have := Int.cast_det (R := ℚ) (A a)
      rw [← this, h0]; simp
    rw [hA, Matrix.det_smul] at h1
    have h2 := (Matrix.isUnit_iff_isUnit_det _).1 (hM a)
    have h3 : (N:ℚ)^Fintype.card (Fin e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
    exact (mul_ne_zero h3 h2.ne_zero) h1
  obtain ⟨P, hP, hPp⟩ := Nat.exists_infinite_primes (2*h + 1 + ∑ a, (A a).det.natAbs)
  have : Fact P.Prime := ⟨hPp⟩
  let M' : Fin (2*h) → Matrix (Fin e) (Fin e) (ZMod P) := fun a => (A a).map (Int.cast : ℤ → ZMod P)
  have hM' : ∀ a, IsUnit (M' a) := by
    intro a
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have := Int.cast_det (R := ZMod P) (A a)
    rw [show (M' a).det = ((A a).det : ZMod P) from this.symm, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (hdet a)) (Int.natCast_dvd.1 hd)
    have h2 : (A a).det.natAbs ≤ ∑ a, (A a).det.natAbs :=
      single_le_sum (f := fun a => (A a).det.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  rcases (univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ p, (if x p then M p.1 p.2 else 0) = c).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0,mass,sum_empty]; positivity
  refine le_trans (mass_mono (prob_nonneg p0 p1) fun x hx => ?_) (atom_mod p0 p1 h e hh (by omega) mom M' hM'
    (∑ p, (if x₀ p then M' p.1 p.2 else 0)))
  simp only [mem_filter, mem_univ, true_and] at hx hx₀ ⊢
  have key : ∀ y : Fin (2*h) × Fin e → Bool, ∀ j, ((∑ p, (if y p then A p.1 p.2 j else 0) : ℤ) : ℚ) =
      N * (∑ p, (if y p then M p.1 p.2 else 0)) j := by
    intro y j
    push_cast
    rw [Finset.sum_apply, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · exact hg (p.1, p.2, j)
    · simp
  have hint : ∀ j, ∑ p, (if x p then A p.1 p.2 j else 0) = ∑ p, (if x₀ p then A p.1 p.2 j else 0) := by
    intro j
    have : ((∑ p, (if x p then A p.1 p.2 j else 0) : ℤ) : ℚ) =
      ((∑ p, (if x₀ p then A p.1 p.2 j else 0) : ℤ) : ℚ) := by rw [key, key, hx, hx₀]
    exact_mod_cast this
  funext j
  have h3 := congrArg (Int.cast : ℤ → ZMod P) (hint j)
  push_cast at h3
  rw [Finset.sum_apply, Finset.sum_apply]
  convert h3 using 2 <;> split_ifs <;> simp [M', *]

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V] [AddCommGroup V] [Module ℚ V]

/-- Every atom under a fixed Bernoulli law has weight at most μ^r
once the deletion condition holds for sufficiently many bases. -/
theorem weighted_atom (p0 : 0 < p) (p1 : p < 1) (μ0 : 0 < μ)
    (v : ι → V) (h : ℕ) (hh : 0 < h) (mom : SmallMoment p μ h)
    (hv : ∀ J : Finset ι, 2*h * vrank v univ ≤ 2*h * vrank v Jᶜ + J.card) (c : V) :
    mass (prob p) (univ.filter fun x : ι → Bool => ∑ i, (if x i then v i else 0) = c) ≤
      μ ^ vrank v univ := by
  set e := vrank v univ with he
  obtain ⟨B, hd, hB⟩ := disjoint_bases (vrank v) (vrank_fn v) (2*h) hv
  set E := Submodule.span ℚ (v '' ((univ : Finset ι) : Set ι)) with hE
  have : FiniteDimensional ℚ E := fin_span v univ
  have hmem : ∀ i, v i ∈ E := fun i => Submodule.subset_span ⟨i, by simp, rfl⟩
  let φ : E ≃ₗ[ℚ] (Fin e → ℚ) := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun, he]; rfl)
  let w : ι → Fin e → ℚ := fun i => φ ⟨v i, hmem i⟩
  have hcard : ∀ a, Fintype.card (Fin e) = (B a).card := fun a => by simp [(hB a).2, ← he]
  let b : ∀ a, Fin e ≃ B a := fun a => Fintype.equivOfCardEq (by simp [(hB a).2, ← he])
  let M : Fin (2*h) → Matrix (Fin e) (Fin e) ℚ := fun a => Matrix.of fun j => w (b a j)
  have hM : ∀ a, IsUnit (M a) := by
    intro a
    have h1 : LinearIndependent ℚ fun i : B a => v i := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      have h2 : Set.range (fun i : B a => v i) = v '' (B a : Set ι) := by ext; simp
      rw [Set.finrank, h2, Fintype.card_coe, (hB a).2, ← (hB a).1]; rfl
    have h2 : LinearIndependent ℚ fun j : Fin e => v (b a j) := h1.comp _ (b a).injective
    have h3 : LinearIndependent ℚ fun j : Fin e => (⟨v (b a j), hmem _⟩ : E) :=
      LinearIndependent.of_comp E.subtype h2
    have h4 : LinearIndependent ℚ fun j : Fin e => w (b a j) := h3.map' φ.toLinearMap φ.ker
    exact Matrix.linearIndependent_row_iff_isUnit.1 h4
  -- the positions of the disjoint bases
  let em : Fin (2*h) × Fin e → ι := fun p => b p.1 p.2
  have hem : Function.Injective em := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ hh'
    simp only [em] at hh'
    by_cases haa : a = a'
    · subst haa; rw [(b a).injective (Subtype.ext hh')]
    · exact absurd (hh' ▸ (b a j).2) (disjoint_right.1 (hd a a' haa) (b a' j').2)
  let R := {i : ι // i ∉ Set.range em}
  let eq : (Fin (2*h) × Fin e) ⊕ R ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective em hem) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range em))
  refine condition p0 p1 eq _ (by positivity) ?_
  intro y x hx _
  have hcE : c ∈ E := by
    rw [← (mem_filter.1 hx).2]
    exact Submodule.sum_mem _ fun i _ => by split_ifs; exacts [hmem i, zero_mem _]
  refine ⟨_, atom_rat p0 p1 μ0 h e hh mom M hM
    (φ ⟨c,hcE⟩ - ∑ r : R, (if y r then w (eq (Sum.inr r)) else 0)),?_⟩
  intro z hz hzy
  have hz' := (mem_filter.1 hz).2
  refine mem_filter.2 ⟨mem_univ _,?_⟩
  have h5 : ∑ i, (if z i then w i else 0) = φ ⟨c,hcE⟩ := by
    have : (⟨c,hcE⟩ : E) = ∑ i, (if z i then (⟨v i,hmem i⟩ : E) else 0) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      refine hz'.symm.trans (sum_congr rfl fun i _ => ?_)
      split_ifs <;> rfl
    rw [this,map_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [w]
  rw [← h5, ← eq.sum_comp, Fintype.sum_sum_type, ← funext hzy, add_sub_cancel_right]
  rfl

end FiniteMath.SymmWeight.Sharp
