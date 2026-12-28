module

public import FiniteMath.FiniteLaw.Moving.Complement

/-! Pair intersections for the whole ratio alphabet. Ratios need not preserve
either the alphabet or its weights. Same-side intersections are transported
to the fixed residue alphabet. Opposite sides use two disjoint strips. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset Matrix JSS.Multiplicity
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {a : ι → F} {k n : ℕ}

theorem restrict_base (law : Law w) (a : ι → F) (k : ℕ) :
    Exact.base (fun i : Pos w => a i.val) (restrict w) k = Exact.base a w k := by
  have zero := sum_support law (fun i => if a i = 0 then w i else 0) (by
    intro i hi
    simp [hi])
  unfold Exact.base
  exact congrArg₂ max (congrArg (fun z : ℝ => z^k) zero) (restrict_collision law k)

theorem drop_base (law : Law w) (two : Two w) (ha : Function.Injective a) (k : ℕ) :
    Exact.base a w (k+1) < Exact.base a w k := by
  let := two.nontrivial
  rw [← restrict_base law a, ← restrict_base law a k]
  exact Exact.base_drop _ (ha.comp Subtype.val_injective) _ (restrict_pos w) (restrict_sum law) k

theorem base_small (law : Law w) (two : Two w) (ha : Function.Injective a) (hk : 0 < k) :
    Exact.base a w k < 1 := by
  have mon : Antitone (Exact.base a w) := antitone_nat_of_succ_le
    (fun d => (drop_base law two ha d).le)
  exact (mon hk).trans_lt ((drop_base law two ha 0).trans_eq (by simp [Exact.base,law.2]))

theorem SameProducts.test_le {q : ℕ} [Fact q.Prime] {b : ι → ZMod q}
    (ref : SameProducts a b) (hb : Function.Injective b)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hk : 0 < k)
    (L : RowLabel (ratios a) n k) : columnMass w a L ≤ Exact.base a w k := by
  obtain ⟨f,_,act⟩ := ref.transfer
  have e : columnMass w a L = columnMass w b (mapRowLabel f L) := by
    unfold columnMass
    congr 1
    funext x
    exact propext (rowSpace_map_iff f (fun i => (ref.zero i).symm) act L x)
  let S := rowSpace (mapRowLabel f L)
  have dim := S.finrank_quotient_add_finrank
  rw [show Module.finrank (ZMod q) ((Fin n → ZMod q) ⧸ S) = k from
    rowSpace_codim (mapRowLabel f L),add_comm,Module.finrank_pi] at dim
  let β := (Exact.base b w k)^((k:ℝ)⁻¹)
  have hβ := (Law.base_pos ⟨fun i => (hw i).le,hs⟩ b k).le
  have he : β^k = Exact.base b w k := Real.rpow_inv_natCast_pow hβ hk.ne'
  rw [e, ← ref.eq_base w, ← he]
  exact space_bound hw hs hb hk (Real.rpow_nonneg hβ _) he.ge (Fin n) S k dim.le le_rfl

theorem pair_estimate (law : Law w) (neq : Unequal w) (hk : 0 < k)
    (a : ι → F) [Algebra ℚ F] (ha : Function.Injective a) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ β < Exact.base a w k ∧
      ∀ᶠ p in moving w, ∀ L K : Label (ratios a) p.2 k, L ≠ K →
        eventMass (Sparse.weight p.1) (fun X : Sparse.Square p.2 ι =>
          labelEvent L (X.map a) ∧ labelEvent K (X.map a)) ≤ C * β^p.2 := by
  obtain ⟨q,hq,_,A,heq,hz,_,hprod,_⟩ := exists_specialization_multiplicative a 0
  have : Fact q.Prime := hq
  let b := fun i => PadicInt.toZMod (A i)
  have hb : Function.Injective b := fun i j h => ha ((heq i j).mp h)
  have ref : SameProducts a b := ⟨hz,hprod⟩
  obtain ⟨f,hinj,act⟩ := ref.transfer
  let B := Exact.base a w k
  have bp : 0 < B := law.base_pos a k
  have bs : B < 1 := base_small law neq.two ha hk
  have win : ∀ᶠ M : ℝ in 𝓝[>] B, B < M ∧ M < 1 ∧ M^2 < B := by
    have h : Continuous (fun z : ℝ => z^2) := by fun_prop
    have small : B^2 < B := by nlinarith
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const bs,
      (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const small]
      with M h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨M,bl,mu,ms⟩ := win.exists
  have mp := bp.trans bl
  obtain ⟨θ,ltθ,θb⟩ := exists_between (drop_base law neq.two ha k)
  have θp := (law.base_pos a _).trans ltθ
  have c₀ : ∀ᶠ v in near w, Exact.base a v k < M :=
    ((continuous_base a k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const bl
  have c₁ : ∀ᶠ v in near w, Exact.base a v (k+1) < θ :=
    ((continuous_base a (k+1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ltθ
  obtain ⟨i,j,_,_,ne⟩ := neq
  have nd := ((coordinate w i).sub (coordinate w j)).eventually_ne (sub_ne_zero.mpr ne)
  refine ⟨(M^(2*(k+1)))⁻¹,max θ (M^2),by positivity,θp.trans_le (le_max_left _ _),
    max_lt θb ms,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),
    tendsto_fst.eventually c₀,tendsto_fst.eventually c₁,tendsto_fst.eventually nd,
    tendsto_snd.eventually (eventually_ge_atTop (k+1))] with p hv h₀ h₁ hn hn'
  rcases p with ⟨v,n⟩
  dsimp only at hv h₀ h₁ hn hn' ⊢
  refine label_pair_mass_le v (fun r => (hv.1 r).le) hv.2 a mp mu.le θp.le
    (le_max_left _ _) (le_max_right _ _) hn'
    (fun L => (ref.test_le hb hv.1 hv.2 hk L).trans h₀.le) ?_
  intro L K hne
  have h := transported_same_side_mass_le hv.1 hv.2 hb ⟨i,j,sub_ne_zero.mp hn⟩
    (excludes_zero b) hk f hinj (fun r => (ref.zero r).symm) act L K hne
  exact h.trans (pow_le_pow_left₀
    ((Law.base_pos ⟨fun r => (hv.1 r).le,hv.2⟩ a (k+1)).le) h₁.le n)

end JSS.Moving
