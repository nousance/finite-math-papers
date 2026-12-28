module

public import Review.MarginGainProof.Square
public import Review.MarginGainProof.Gain

@[expose] public section

/-! # Relations with prescribed zeros

If all relations of a square of deficiency k have both parities often, a relation with zeros at
any k positions does too. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module Matrix
open scoped Classical

/-- The space of relations has dimension at most D + 1. -/
lemma rel_rank_le {m n : ℕ} (X : Table m n) : finrank ℚ (rel X) ≤ m - (tab ℚ X).rank + 1 := by
  let A := (tab ℚ X)ᵀ
  have rk : A.rank = (tab ℚ X).rank := Matrix.rank_transpose _
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin, rk] at he
  have mulA : ∀ (l : Fin m → ℚ) j, (A *ᵥ l) j = ∑ i, (if X i j then l i else 0) := by
    intro l j
    show ∑ i, tab ℚ X i j * l i = _
    apply sum_congr rfl; intro i _
    simp only [tab, Matrix.of_apply]; split_ifs <;> simp
  by_cases hn : n = 0
  · subst hn
    have := Submodule.finrank_le (rel X)
    rw [Module.finrank_pi, Fintype.card_fin] at this
    have h0 : (tab ℚ X).rank ≤ 0 := (Matrix.rank_le_card_width _).trans (by simp)
    omega
  let j₀ : Fin n := ⟨0, by omega⟩
  let φ : rel X →ₗ[ℚ] ℚ := (LinearMap.proj j₀ ∘ₗ A.mulVecLin).domRestrict (rel X)
  have dim := φ.finrank_range_add_finrank_ker
  have r1 : finrank ℚ (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_self] at this
  have r2 : finrank ℚ (LinearMap.ker φ) ≤ finrank ℚ (LinearMap.ker A.mulVecLin) := by
    let f : LinearMap.ker φ →ₗ[ℚ] LinearMap.ker A.mulVecLin :=
      LinearMap.codRestrict _ ((rel X).subtype ∘ₗ (LinearMap.ker φ).subtype) (by
        rintro ⟨⟨l, q, h⟩, h'⟩
        rw [LinearMap.mem_ker, mulVecLin_apply]
        have h2 : (A *ᵥ l) j₀ = 0 := LinearMap.mem_ker.1 h'
        rw [mulA, h] at h2
        funext j
        show (A *ᵥ l) j = 0
        rw [mulA, h, h2])
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    rintro ⟨⟨l, hl⟩, h'⟩ ⟨⟨l', hl'⟩, h''⟩ h0
    have : l = l' := congrArg Subtype.val h0
    subst this; rfl
  omega

/-- Prescribed zeros. -/
theorem prescribed_zeros {n k a B : ℕ} (hk : 1 ≤ k) (X : Table n n) (reg : Reg a a X) (hD : n - (tab ℚ X).rank ≤ k)
    (long : LongRel k (B + k) X) (K₀ : Finset (Fin n)) (cK : #K₀ = k) :
    ∃ v : Fin n → OddQ, (∀ i ∈ K₀, v i = 0) ∧ (∃ i, v i = 1) ∧ (∀ u : ZMod 2, B < #{i | par (v i) = u}) ∧
      ∃ q, ∀ j, ∑ i, (if X i j then v i else 0) = q := by
  have col : ∀ j, #{i | X i j = true} = a := ((Answer.reg_same a a X).2 reg).2
  have dim := (rel_rank_le X).trans (Nat.add_le_add_right hD 1)
  obtain ⟨i₀, ι, V, h0, h1, h2, h3⟩ := long
  -- the basis
  let f : Fin k → Fin n → ℚ := fun l i => V i l
  have fr : ∀ l, f l ∈ rel X := by
    intro l; obtain ⟨q, hq⟩ := h2 l
    refine ⟨q, fun j => ?_⟩
    rw [← hq j]; push_cast; apply sum_congr rfl; intro i _; split_ifs <;> rfl
  have or1 := one_rel X col
  let comb : (Fin n → ℚ) → Fin n → ℚ := fun u i => ∑ l, (u (ι l) - u i₀) * f l i + u i₀
  have combr : ∀ u, comb u ∈ rel X := by
    intro u
    have : comb u = ∑ l, (u (ι l) - u i₀) • f l + u i₀ • fun _ => 1 := by
      funext i; simp [comb, Finset.sum_apply]
    rw [this]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (fr l)) (Submodule.smul_mem _ _ or1)
  have f0 : ∀ l, f l i₀ = 0 := fun l => congrArg Subtype.val (h1 l).1
  have f1 : ∀ l l', f l (ι l') = if l' = l then 1 else 0 := by
    intro l l'
    have := congrArg Subtype.val ((h1 l).2 l')
    refine Eq.trans this ?_; split_ifs <;> rfl
  have comb0 : ∀ u, comb u i₀ = u i₀ := by intro u; simp [comb, f0]
  have comb1 : ∀ u l, comb u (ι l) = u (ι l) := by
    intro u l; simp only [comb, f1]; simp
  let ev : rel X →ₗ[ℚ] (Option (Fin k) → ℚ) := LinearMap.pi fun o => (LinearMap.proj (o.elim i₀ ι)).comp (rel X).subtype
  have sur : Function.Surjective ev := by
    intro y
    let u : Fin n → ℚ := fun i => ∑ l, (y (some l) - y none) * f l i + y none
    have ur : u ∈ rel X := by
      have : u = ∑ l, (y (some l) - y none) • f l + y none • fun _ => 1 := by
        funext i; simp [u, Finset.sum_apply]
      rw [this]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (fr l)) (Submodule.smul_mem _ _ or1)
    refine ⟨⟨u, ur⟩, funext fun o => ?_⟩
    cases o with
    | none => show u i₀ = _; simp [u, f0]
    | some l => show u (ι l) = _; simp only [u, f1]; simp
  have inj : Function.Injective ev := by
    have e1 := ev.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 sur, finrank_top, Module.finrank_pi, Fintype.card_option, Fintype.card_fin] at e1
    have : finrank ℚ (LinearMap.ker ev) = 0 := by omega
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 this)
  have all : ∀ u ∈ rel X, u = comb u := by
    intro u hu
    have : (⟨u, hu⟩ : rel X) = ⟨comb u, combr u⟩ := by
      apply inj; funext o
      cases o with
      | none => exact (comb0 u).symm
      | some l => exact (comb1 u l).symm
    exact congrArg Subtype.val this
  have full : k + 1 ≤ finrank ℚ (rel X) := by
    have := LinearMap.finrank_le_finrank_of_surjective sur
    rwa [Module.finrank_pi, Fintype.card_option, Fintype.card_fin] at this
  -- a nonzero relation with the zeros
  let ez : rel X →ₗ[ℚ] (K₀ → ℚ) := LinearMap.pi fun i => (LinearMap.proj (i : Fin n)).comp (rel X).subtype
  have kz := ez.finrank_range_add_finrank_ker
  have rz := Submodule.finrank_le (LinearMap.range ez)
  rw [Module.finrank_pi, Fintype.card_coe, cK] at rz
  have nz : LinearMap.ker ez ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at kz; omega
  obtain ⟨⟨u, hu⟩, uz, u0⟩ := (Submodule.ne_bot_iff _).1 nz
  have u0' : u ≠ 0 := fun h => u0 (Subtype.ext h)
  obtain ⟨i₁, w1, w2⟩ := exists_top u0'
  let v : Fin n → OddQ := fun i => ⟨u i / u i₁, w2 i⟩
  have vr : (fun i => (v i : ℚ)) ∈ rel X := by
    have : (fun i => (v i : ℚ)) = (u i₁)⁻¹ • u := by funext i; simp [v, div_eq_inv_mul]
    rw [this]; exact Submodule.smul_mem _ _ hu
  have vz : ∀ i ∈ K₀, v i = 0 := by
    intro i hi
    have : u i = 0 := congrFun (LinearMap.mem_ker.1 uz) ⟨i, hi⟩
    exact Subtype.ext (by simp [v, this])
  have v1 : v i₁ = 1 := Subtype.ext (by simp [v, w1])
  have vc : ∀ i, v i = ∑ l, V i l * (v (ι l) - v i₀) + v i₀ := by
    intro i
    apply Subtype.ext
    refine (congrFun (all _ vr) i).trans ?_
    simp only [comb, f]
    push_cast
    congr 1
    exact sum_congr rfl fun l _ => mul_comm _ _
  let z : Fin k → ZMod 2 := fun l => par (v (ι l) - v i₀)
  have pv : ∀ i, par (v i) = ∑ l, par (V i l) * z l + par (v i₀) := by
    intro i; rw [vc i]; simp only [map_add, map_sum, map_mul, z]
  obtain ⟨i₂, hi₂⟩ : K₀.Nonempty := card_pos.1 (by omega)
  have z0 : z ≠ 0 := by
    intro h
    have e1 := pv i₁
    have e2 := pv i₂
    rw [v1, map_one, h] at e1
    rw [vz i₂ hi₂, map_zero, h] at e2
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at e1 e2
    rw [← e2] at e1; exact one_ne_zero e1
  refine ⟨v, vz, ⟨i₁, v1⟩, fun t => ?_, ?_⟩
  · have := h3 z z0 (t - par (v i₀))
    have e : (univ.filter fun i => ∑ l, par (V i l) * z l = t - par (v i₀)) = univ.filter fun i => par (v i) = t := by
      ext i; simp only [mem_filter, mem_univ, true_and]; rw [pv i, eq_sub_iff_add_eq]
    rw [e] at this
    omega
  · obtain ⟨q, hq⟩ := vr
    have hn : 0 < n := by
      have := i₁.2; omega
    refine ⟨∑ i, (if X i ⟨0, hn⟩ then v i else 0), fun j => Subtype.ext ?_⟩
    have e : ∀ j, ((∑ i, (if X i j then v i else 0) : OddQ) : ℚ) = q := by
      intro j; rw [← hq j]; push_cast; apply sum_congr rfl; intro i _; split_ifs <;> rfl
    rw [e, e]

end MarginGain
