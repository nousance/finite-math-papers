module

public import Review.LostTypesProof.Sizes
public import FiniteMath.LostLabels.Upper
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Equal blocks without names
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostTypes

variable {k b : ℕ}

/-- The renamings of the slots that map blocks to blocks. -/
def blockRenamings (k b : ℕ) : Subgroup (Equiv.Perm (Fin k × Fin b)) where
  carrier := {σ | ∃ τ : Equiv.Perm (Fin k), ∀ i, (σ i).1 = τ i.1}
  mul_mem' := by
    rintro σ σ' ⟨τ, h⟩ ⟨τ', h'⟩
    exact ⟨τ * τ', fun i => by rw [Equiv.Perm.mul_apply, h, h', Equiv.Perm.mul_apply]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨τ, h⟩
    refine ⟨τ⁻¹, fun i => ?_⟩
    have := h (σ⁻¹ i)
    have e : σ (σ⁻¹ i) = i := by simp
    rw [e] at this
    rw [this]
    simp

theorem block_prod {M : Type*} [CommMonoid M] {σ : Equiv.Perm (Fin k × Fin b)}
    {τ : Equiv.Perm (Fin k)} (h : ∀ i, (σ i).1 = τ i.1) (F : Fin k × Fin b → M) (j : Fin k) :
    ∏ i, F (σ (j, i)) = ∏ i, F (τ j, i) := by
  have e (i : Fin b) : σ (j, i) = (τ j, (σ (j, i)).2) := Prod.ext (h (j, i)) rfl
  have inj : Function.Injective fun i : Fin b => (σ (j, i)).2 := by
    intro i i' hi
    have : σ (j, i) = σ (j, i') := by rw [e i, e i']; exact Prod.ext rfl hi
    simpa using σ.injective this
  rw [← Function.Bijective.prod_comp (Finite.injective_iff_bijective.mp inj) fun i => F (τ j, i)]
  exact Finset.prod_congr rfl fun i _ => by rw [← e i]

/-- The invariant ∏ⱼ (T + ∑ₛ l s ∏ᵢ (s + X (j,i))). -/
def nameless (l : ℕ → ℝ) (T : ℝ) : MvPolynomial (Fin k × Fin b) ℝ :=
  ∏ j : Fin k, (MvPolynomial.C T + ∑ s ∈ range b, MvPolynomial.C (l s) *
    ∏ i : Fin b, (MvPolynomial.C (s:ℝ) + MvPolynomial.X (j, i)))

theorem nameless_degree (l : ℕ → ℝ) (T : ℝ) : (nameless (k := k) (b := b) l T).totalDegree ≤ b*k := by
  unfold nameless
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ b fun j _ => ?_).trans (by simp [mul_comm])
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)) (by simp))

theorem nameless_inv (l : ℕ → ℝ) (T : ℝ) {σ : Equiv.Perm (Fin k × Fin b)}
    (hσ : σ ∈ blockRenamings k b) :
    MvPolynomial.rename σ (nameless l T) = nameless (k := k) (b := b) l T := by
  obtain ⟨τ, h⟩ := hσ
  simp only [nameless, map_prod, map_add, map_sum, map_mul, MvPolynomial.rename_C,
    MvPolynomial.rename_X]
  conv_rhs => rw [← Equiv.prod_comp τ]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  exact block_prod h (fun x => MvPolynomial.C (s:ℝ) + MvPolynomial.X x) j

/-- Finitely many polynomials are told apart by their values at one number. -/
theorem exists_separating (S : Finset (Polynomial ℝ)) :
    ∃ t : ℝ, ∀ V ∈ S, ∀ W ∈ S, V.eval t = W.eval t → V = W := by
  let P : Polynomial ℝ := ∏ x ∈ (S ×ˢ S).filter fun x => x.1 ≠ x.2, (x.1 - x.2)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx =>
    sub_ne_zero.mpr (Finset.mem_filter.mp hx).2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  refine ⟨t, fun V hV W hW e => ?_⟩
  by_contra ne
  apply ht
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := (V, W)) (by simp [hV, hW, ne]) ?_
  simp [e]

theorem nameless_separate : LostPrinciple.separates (shown (blockRenamings k b)) (b*k) := by
  intro x y ne
  obtain ⟨p, rfl⟩ := typeOf_surjective _ x
  obtain ⟨q, rfl⟩ := typeOf_surjective _ y
  by_contra! H
  apply ne
  have val (l : ℕ → ℝ) (T : ℝ) (p : Fin k × Fin b → ℝ) :
      MvPolynomial.eval p (nameless l T) =
        ∏ j : Fin k, (T + ∑ s ∈ range b, l s * ∏ i : Fin b, ((s:ℝ) + p (j, i))) := by
    simp [nameless]
  have eq (l : ℕ → ℝ) (T : ℝ) : MvPolynomial.eval p.1 (nameless l T) =
      MvPolynomial.eval q.1 (nameless l T) := by
    obtain ⟨f, hf, e⟩ := poly_shown (blockRenamings k b) (nameless l T) fun σ hσ => nameless_inv l T hσ
    rw [← e, ← e]
    exact H f ((shown_report _).mono (nameless_degree l T) hf)
  let V (p : Fin k × Fin b → ℝ) (j : Fin k) : Polynomial ℝ :=
    ∑ s ∈ range b, Polynomial.C (∏ i : Fin b, ((s:ℝ) + p (j, i))) * Polynomial.X ^ s
  obtain ⟨t, ht⟩ := exists_separating (univ.image (V p.1) ∪ univ.image (V q.1))
  have ev (p : Fin k × Fin b → ℝ) (j : Fin k) :
      (V p j).eval t = ∑ s ∈ range b, t^s * ∏ i : Fin b, ((s:ℝ) + p (j, i)) := by
    simp only [V, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  obtain ⟨τ, _, hτ⟩ : LostLabels.sameType (fun _ : Fin k => ()) (fun j => (V p.1 j).eval t)
      (fun j => (V q.1 j).eval t) := by
    refine LostLabels.same_of_factors _ _ _ fun i u _ => ?_
    simp only [LostLabels.eval_factor, LostLabels.block, Finset.filter_true, ev]
    simpa [val] using eq (fun s => t^s) u
  have hV (j : Fin k) : V p.1 (τ j) = V q.1 j := by
    refine ht _ ?_ _ ?_ (hτ j)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hs (j : Fin k) (s : ℕ) (h : s < b) :
      ∏ i : Fin b, ((s:ℝ) + p.1 (τ j, i)) = ∏ i : Fin b, ((s:ℝ) + q.1 (j, i)) := by
    have := congrArg (fun P : Polynomial ℝ => P.coeff s) (hV j)
    simpa only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, h, ite_true] using this
  have large : LostLabels.largest (Prod.fst : Fin k × Fin b → Fin k) ≤ b := by
    refine Finset.sup_le fun i _ => ?_
    refine (Finset.card_le_card_of_injOn (fun x => x.2) (t := univ) (by simp) ?_).trans (by simp)
    intro x hx y hy h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hx.trans hy.symm) h
  obtain ⟨σ, hσ, hp⟩ : LostLabels.sameType (Prod.fst : Fin k × Fin b → Fin k)
      (fun x => p.1 (τ x.1, x.2)) q.1 := by
    refine LostLabels.same_of_factors _ _ _ fun i u hu => ?_
    have fib (F : Fin k × Fin b → ℝ) : ∏ x ∈ LostLabels.block (Prod.fst : Fin k × Fin b → Fin k) i, F x =
        ∏ i', F (i.1, i') := by
      rw [LostLabels.block, Finset.prod_filter, Fintype.prod_prod_type,
        Finset.prod_eq_single i.1 (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [LostLabels.eval_factor, LostLabels.eval_factor, fib, fib]
    exact hs i.1 u ((Finset.mem_range.mp hu).trans_le large)
  refine Quotient.sound ⟨Equiv.prodCongr τ (Equiv.refl _) * σ, ⟨τ, fun i => ?_⟩, fun i => ?_⟩
  · simp [hσ i]
  · exact hp i

theorem nameless_sizes (hk : 1 ≤ k) (hkb : 2 ≤ b*k) (h : ℕ) (hh : 0 < h) (n : ℕ) :
    IsLeast {d | LostPrinciple.separates (shown (blockRenamings k b)) d} (b*k) ∧
    (LostPrinciple.tellsBounded (shown (blockRenamings k b)) h n ↔ b*k * (2*h-1) ≤ n) ∧
    (LostPrinciple.tellsAny (shown (blockRenamings k b)) h n ↔ 2*(b*k)*h ≤ n) := by
  have : NeZero (b*k) := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  let e₀ : Fin k × Fin b → ZMod (b*k) := fun x => ((x.1.val + k * x.2.val : ℕ) : ZMod (b*k))
  have lt (x : Fin k × Fin b) : x.1.val + k * x.2.val < b*k := by
    have h1 := x.1.2
    have h2 := x.2.2
    calc x.1.val + k * x.2.val < k * (x.2.val + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ k * b := Nat.mul_le_mul_left _ h2
      _ = b*k := mul_comm _ _
  have inj : Function.Injective e₀ := by
    intro x y h
    have h := congrArg ZMod.val h
    simp only [e₀] at h
    rw [ZMod.val_cast_of_lt (lt x), ZMod.val_cast_of_lt (lt y)] at h
    have h1 := congrArg (· % k) h
    have h2 := congrArg (· / k) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.2, Nat.mod_eq_of_lt y.1.2] at h1
    simp only [Nat.add_mul_div_left _ _ (show 0 < k by omega), Nat.div_eq_of_lt x.1.2,
      Nat.div_eq_of_lt y.1.2, zero_add] at h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  let e : Fin k × Fin b ≃ ZMod (b*k) := Equiv.ofBijective e₀
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by simp [ZMod.card, mul_comm]⟩)
  let f₀ : Fin k → ZMod k := fun j => (j.val : ZMod k)
  let f : Fin k ≃ ZMod k := Equiv.ofBijective f₀
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => by
      have h := congrArg ZMod.val h
      simp only [f₀] at h
      rw [ZMod.val_cast_of_lt i.2, ZMod.val_cast_of_lt j.2] at h
      exact Fin.ext h, by simp [ZMod.card]⟩)
  let r : ZMod (b*k) →+* ZMod k := ZMod.castHom (Dvd.intro_left b rfl) (ZMod k)
  have re (x : Fin k × Fin b) : r (e x) = f x.1 := by
    change r ((x.1.val + k * x.2.val : ℕ) : ZMod (b*k)) = ((x.1.val : ℕ) : ZMod k)
    rw [map_natCast]
    simp
  refine polygon_sizes (blockRenamings k b) hkb e ?_ ?_ nameless_separate h hh n
  · refine ⟨(f.trans (Equiv.addRight 1)).trans f.symm, fun x => ?_⟩
    apply f.injective
    rw [← re]
    simp [re]
  · refine ⟨(f.trans (Equiv.neg _)).trans f.symm, fun x => ?_⟩
    apply f.injective
    rw [← re]
    simp [re]

end LostTypes
