module

public import Review.BinaryProductProof.FrontDefsLater
public import Review.BinaryProductProof.FrontConfigBasis
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

/-! # Standard sets of indices

The products of zero-one functions are sorted by their number of factors and then by one of
four orders. Each of the orders compares sums of powers of two. The products that are not
combinations of earlier ones are a basis of the space of all functions. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type}

/-! ## The orders compare sums of weights -/

/-- The relation compares the sums of the weights, and different sets have different sums. -/
structure Sums (r : Finset (Fin m) → Finset (Fin m) → Prop) (w : Fin m → ℤ) : Prop where
  iff : ∀ I J, r I J ↔ ∑ i ∈ I, w i < ∑ i ∈ J, w i
  inj : ∀ I J, ∑ i ∈ I, w i = ∑ i ∈ J, w i → I = J

section Powers
variable {e : Fin m → ℕ} (inj : Function.Injective e)
include inj

private theorem sum_lt {I J : Finset (Fin m)}
    (h : ∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, e i ≤ e j) :
    ∑ i ∈ I, (2 : ℤ)^e i < ∑ i ∈ J, 2^e i := by
  obtain ⟨j, hJ, hI, max⟩ := h
  have small : ∑ i ∈ I \ J, 2^e i < 2^e j := by
    have := Nat.geomSum_lt (m := 2) (n := e j) (s := (I \ J).map ⟨e, inj⟩) le_rfl fun k hk => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
      have hi' := Finset.mem_sdiff.1 hi
      refine lt_of_le_of_ne (max i (Finset.mem_symmDiff.2 (.inl hi'))) fun h => ?_
      exact hI (inj h ▸ hi'.1)
    rwa [Finset.sum_map] at this
  have big : 2^e j ≤ ∑ i ∈ J \ I, 2^e i :=
    Finset.single_le_sum (f := fun i => 2^e i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_sdiff.2 ⟨hJ, hI⟩)
  have e1 := Finset.sum_inter_add_sum_sdiff I J fun i => 2^e i
  have e2 := Finset.sum_inter_add_sum_sdiff J I fun i => 2^e i
  rw [Finset.inter_comm] at e2
  have : ∑ i ∈ I, 2^e i < ∑ i ∈ J, 2^e i := by omega
  exact_mod_cast this

omit inj in
private theorem sum_total {I J : Finset (Fin m)} (ne : I ≠ J) :
    (∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, e i ≤ e j) ∨
      ∃ j ∈ I, j ∉ J ∧ ∀ i ∈ symmDiff I J, e i ≤ e j := by
  have nonempty : (symmDiff I J).Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun h => ne (symmDiff_eq_bot.1 h)
  obtain ⟨j, hj, max⟩ := Finset.exists_max_image _ e nonempty
  rcases Finset.mem_symmDiff.1 hj with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inr ⟨j, h, h', max⟩
  · exact .inl ⟨j, h, h', max⟩

private theorem sum_iff (I J : Finset (Fin m)) :
    (∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, e i ≤ e j) ↔
      ∑ i ∈ I, (2 : ℤ)^e i < ∑ i ∈ J, 2^e i := by
  refine ⟨sum_lt inj, fun h => ?_⟩
  have ne : I ≠ J := fun h' => h.ne (by rw [h'])
  refine (sum_total ne).resolve_right fun h' => ?_
  rw [symmDiff_comm] at h'
  exact lt_asymm h (sum_lt inj h')

private theorem sum_inj (I J : Finset (Fin m))
    (h : ∑ i ∈ I, (2 : ℤ)^e i = ∑ i ∈ J, 2^e i) : I = J := by
  by_contra ne
  rcases sum_total ne with h' | h'
  · exact (sum_lt inj h').ne h
  · rw [symmDiff_comm] at h'
    exact (sum_lt inj h').ne' h
end Powers

theorem sums_colex : Sums (ColexLess (m := m)) (colex m) where
  iff I J := sum_iff Fin.val_injective I J
  inj I J h := sum_inj Fin.val_injective I J h

private theorem rev_injective : Function.Injective fun i : Fin m => m-1-i.val := fun i j h => by
  have hi := i.isLt
  have hj := j.isLt
  have h : m-1-i.val = m-1-j.val := h
  exact Fin.ext (by omega)

private theorem lex_sum (I : Finset (Fin m)) :
    ∑ i ∈ I, lex m i = -∑ i ∈ I, (2 : ℤ)^(m-1-i.val) := by
  simp [lex, Finset.sum_neg_distrib]

theorem sums_lex : Sums (LexLess (m := m)) (lex m) where
  iff I J := by
    rw [lex_sum, lex_sum, neg_lt_neg_iff, ← sum_iff rev_injective J I]
    refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [symmDiff_comm]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    have hi := i.isLt
    have hj := j.isLt
    change i.val ≤ j.val ↔ m-1-j.val ≤ m-1-i.val
    omega
  inj I J h := by
    rw [lex_sum, lex_sum, neg_inj] at h
    exact sum_inj rev_injective I J h

theorem Sums.swap {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ} (s : Sums r w) :
    Sums (Function.swap r) (-w) where
  iff I J := by
    simp only [Function.swap, Pi.neg_apply, Finset.sum_neg_distrib, neg_lt_neg_iff]
    exact s.iff J I
  inj I J h := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_inj] at h
    exact s.inj I J h

/-! ## The order of all sets -/

section Order
variable {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ} (s : Sums r w)
include s

theorem Sums.before {I J : Finset (Fin m)} : Before r I J ↔
    I.card < J.card ∨ I.card = J.card ∧ ∑ i ∈ I, w i < ∑ i ∈ J, w i := by
  rw [Before, s.iff]

theorem Sums.trans {I J K : Finset (Fin m)} (h : Before r I J) (h' : Before r J K) :
    Before r I K := by
  rw [s.before] at *
  rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩
  · exact .inl (h.trans h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h', k.trans k'⟩

theorem Sums.irrefl (I : Finset (Fin m)) : ¬ Before r I I := by
  rw [s.before]; rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem Sums.total {I J : Finset (Fin m)} (ne : I ≠ J) : Before r I J ∨ Before r J I := by
  rw [s.before, s.before]
  rcases lt_trichotomy I.card J.card with h | h | h
  · exact .inl (.inl h)
  · rcases lt_trichotomy (∑ i ∈ I, w i) (∑ i ∈ J, w i) with h' | h' | h'
    · exact .inl (.inr ⟨h, h'⟩)
    · exact absurd (s.inj I J h') ne
    · exact .inr (.inr ⟨h.symm, h'⟩)
  · exact .inr (.inl h)

theorem Sums.wf : WellFounded (Before r) := by
  have : IsTrans _ (Before r) := ⟨fun _ _ _ => s.trans⟩
  have : Std.Irrefl (Before r) := ⟨s.irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- (monotone), l. 594. -/
theorem Sums.union {I J K : Finset (Fin m)} (h : Before r I J) (disj : Disjoint K J) :
    Before r (I ∪ K) (J ∪ K) := by
  rw [s.before] at *
  have cJ := Finset.card_union_of_disjoint disj.symm
  have sJ := Finset.sum_union (f := w) disj.symm
  by_cases disj' : Disjoint I K
  · have cI := Finset.card_union_of_disjoint disj'
    have sI := Finset.sum_union (f := w) disj'
    rcases h with h | ⟨h, h'⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by rw [sI, sJ]; linarith⟩
  · have := Finset.card_union_add_card_inter I K
    have pos : 0 < (I ∩ K).card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1
      fun h => disj' (Finset.disjoint_iff_inter_eq_empty.2 h))
    have : I.card ≤ J.card := by rcases h with h | ⟨h, -⟩ <;> omega
    exact .inl (by omega)

/-! ## Lemma 9 -/

variable {z : Fin m → X → ℝ}

theorem Sums.reduce (I : Finset (Fin m)) : monomial z I ∈ Submodule.span ℝ
    (monomial z '' {J | Standard r z J ∧ (J = I ∨ Before r J I)}) := by
  induction I using s.wf.induction with
  | _ I ih =>
    by_cases h : Standard r z I
    · exact Submodule.subset_span ⟨I, ⟨h, .inl rfl⟩, rfl⟩
    · have mem := not_not.1 h
      refine (Submodule.span_le.2 ?_ :
        Submodule.span ℝ (monomial z '' {J | Before r J I}) ≤ _) mem
      rintro _ ⟨J, hJ, rfl⟩
      refine Submodule.span_mono (image_mono ?_) (ih J hJ)
      rintro K ⟨hK, rfl | hK'⟩
      · exact ⟨hK, .inr hJ⟩
      · exact ⟨hK, .inr (s.trans hK' hJ)⟩

theorem Sums.independent :
    LinearIndependent ℝ (fun I : {I // Standard r z I} => monomial z I.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra h
  push Not at h
  -- the last set with a coefficient that is not zero
  have wf : WellFounded fun I J : {I // Standard r z I} => Before r J.val I.val := by
    have : IsTrans _ fun I J : {I // Standard r z I} => Before r J.val I.val :=
      ⟨fun _ _ _ h h' => s.trans h' h⟩
    have : Std.Irrefl fun I J : {I // Standard r z I} => Before r J.val I.val :=
      ⟨fun I => s.irrefl I.val⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨I, hI, last⟩ := wf.has_min {I | g I ≠ 0} h
  refine I.property ?_
  have eq : monomial z I.val = ∑ J ∈ Finset.univ.erase I, (-(g I)⁻¹ * g J) • monomial z J.val := by
    have := Finset.add_sum_erase Finset.univ (fun J => g J • monomial z J.val) (Finset.mem_univ I)
    rw [hg] at this
    have e : g I • monomial z I.val = -∑ J ∈ Finset.univ.erase I, g J • monomial z J.val :=
      eq_neg_of_add_eq_zero_left this
    simp only [mul_smul, ← Finset.smul_sum]
    rw [neg_smul, ← smul_neg, ← e, smul_smul, inv_mul_cancel₀ hI, one_smul]
  rw [eq]
  refine Submodule.sum_mem _ fun J hJ => ?_
  by_cases h0 : g J = 0
  · rw [h0, mul_zero, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨J.val, ?_, rfl⟩)
    have ne : J.val ≠ I.val := fun h => (Finset.mem_erase.1 hJ).1 (Subtype.ext h)
    exact (s.total ne).resolve_right (last J h0)

/-- The number of standard sets of a kind is a dimension. -/
theorem Sums.count (P : Finset (Fin m) → Prop) : {I | Standard r z I ∧ P I}.ncard =
    finrank ℝ (Submodule.span ℝ (monomial z '' {I | Standard r z I ∧ P I})) := by
  have ind := s.independent (z := z)
  let i : {I | Standard r z I ∧ P I} → {I // Standard r z I} := fun I => ⟨I.val, I.property.1⟩
  have inj : Function.Injective i := fun I J h => Subtype.ext (congrArg (fun I => I.val) h)
  have := finrank_span_eq_card (ind.comp i inj)
  rw [image_eq_range]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← this]
  rfl

/-- Lemma 9 (a). -/
theorem Sums.basis [Finite X] (bin : ∀ i, z i * z i = z i)
    (sep : ∀ x x', (∀ i, z i x = z i x') → x = x') :
    LinearIndependent ℝ (fun I : {I // Standard r z I} => monomial z I.val) ∧
    Submodule.span ℝ (monomial z '' {I | Standard r z I}) = ⊤ ∧
    {I | Standard r z I}.ncard = Nat.card X ∧
    ∀ k, {I | Standard r z I ∧ I.card ≤ k}.ncard =
      finrank ℝ (Submodule.span ℝ (monomial z '' {I | I.card ≤ k})) := by
  have top : Submodule.span ℝ (monomial z '' {I | Standard r z I}) = ⊤ := by
    rw [eq_top_iff, ← monomial_span bin sep, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    refine Submodule.span_mono (image_mono ?_) (s.reduce I)
    exact fun J hJ => hJ.1
  refine ⟨s.independent, top, ?_, fun k => ?_⟩
  · have := s.count (z := z) fun _ => True
    have all : {I | Standard r z I ∧ True} = {I | Standard r z I} := by simp
    rw [all] at this
    cases nonempty_fintype X
    rw [this, top, finrank_top, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  · rw [s.count]
    refine congrArg (fun V : Submodule ℝ (X → ℝ) => finrank ℝ V) (le_antisymm ?_ ?_)
    · exact Submodule.span_mono (image_mono fun I hI => hI.2)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      refine Submodule.span_mono (image_mono ?_) (s.reduce I)
      rintro J ⟨hJ, rfl | hJ'⟩
      · exact ⟨hJ, hI⟩
      · refine ⟨hJ, le_trans ?_ hI⟩
        rcases hJ' with h | ⟨h, -⟩ <;> omega

omit s in
private theorem product_mul (bin : ∀ i, z i * z i = z i) (I J : Finset (Fin m)) :
    monomial z I * monomial z J = monomial z (I ∪ J) := by
  rw [monomial_mul bin]; congr!

/-- Lemma 9 (b). -/
theorem Sums.subsets (bin : ∀ i, z i * z i = z i) {I J : Finset (Fin m)}
    (hI : Standard r z I) (le : J ⊆ I) : Standard r z J := by
  intro mem
  apply hI
  have eq : monomial z I = monomial z J * monomial z (I \ J) := by
    rw [product_mul bin, Finset.union_sdiff_of_subset le]
  rw [eq]
  refine mul_mem_span mem ?_
  rintro _ ⟨K, hK, rfl⟩
  rw [product_mul bin]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  change Before r _ I
  have := s.union hK (Finset.sdiff_disjoint : Disjoint (I \ J) J)
  rwa [Finset.union_sdiff_of_subset le] at this

/-- Lemma 9 (d). -/
theorem Sums.omitted (bin : ∀ i, z i * z i = z i) {j : Fin m}
    (hj : z j ∈ Submodule.span ℝ ({1} ∪ {f | ∃ k, Before r {k} {j} ∧ f = z k}))
    {I : Finset (Fin m)} (hI : Standard r z I) : j ∉ I := by
  intro mem
  refine s.subsets bin hI (Finset.singleton_subset_iff.2 mem) ?_
  rw [monomial_single]
  refine Submodule.span_mono ?_ hj
  rintro _ (rfl | ⟨k, hk, rfl⟩)
  · exact ⟨∅, .inl (by simp), monomial_empty⟩
  · exact ⟨{k}, hk, monomial_single k⟩
end Order

/-- Lemma 9 (c). -/
theorem standard_restriction {r : Finset (Fin m) → Finset (Fin m) → Prop} {z : Fin m → X → ℝ}
    {S : Set X} {I : Finset (Fin m)} (hI : Standard r (fun i (x : S) => z i x.val) I) :
    Standard r z I := by
  intro mem
  apply hI
  let R : (X → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have eq : ∀ J, monomial (fun i (x : S) => z i x.val) J = R (monomial z J) := fun J => by
    funext x
    simp [monomial, R, LinearMap.funLeft_apply, Finset.prod_apply]
  have := Submodule.mem_map_of_mem (f := R) mem
  rw [Submodule.map_span, image_image] at this
  rw [eq, show monomial (fun i (x : S) => z i x.val) = fun J => R (monomial z J) from funext eq]
  exact this

/-! ## Polynomials -/

/-- The functions of polynomials of bounded degree are the combinations of the products with
few factors. -/
theorem polynomials_span {z : Fin m → X → ℝ} (bin : ∀ i, z i * z i = z i) (k : ℕ) :
    Submodule.span ℝ {f | ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧
      f = fun x => MvPolynomial.eval (fun i => z i x) p} =
    Submodule.span ℝ (monomial z '' {I | I.card ≤ k}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨p, hp, rfl⟩
    have eq : (fun x => MvPolynomial.eval (fun i => z i x) p) =
        ∑ d ∈ p.support, p.coeff d • monomial z d.support := by
      funext x
      rw [MvPolynomial.eval_eq', Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, monomial, Finset.prod_apply]
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ d.support)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have pos : d i ≠ 0 := Finsupp.mem_support_iff.1 hi
        rcases zero_or_one (bin i) x with e | e <;> simp [e, pos]
      · intro i _ hi
        rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
    rw [eq]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨d.support, ?_, rfl⟩)
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hp)
    rw [Finsupp.sum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  · rintro _ ⟨I, hI, rfl⟩
    refine ⟨∏ i ∈ I, MvPolynomial.X i, le_trans ?_ hI, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp
    · funext x
      simp [monomial, Finset.prod_apply]

/-! ## The graphs -/

theorem Sums.graph {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ} (s : Sums r w)
    {z : Fin m → X → ℝ} {i j : Fin m} (ne : i ≠ j) :
    Standard r z {i, j} ↔ (graph w z).Adj i j := by
  have pair : ∀ {k l : Fin m}, k ≠ l → monomial z {k, l} = z k * z l := fun h => by
    rw [monomial, Finset.prod_pair h]
  have eq : monomial z '' {J | Before r J {i, j}} = {1} ∪ range z ∪
      {f | ∃ k l, k ≠ l ∧ w k + w l < w i + w j ∧ f = z k * z l} := by
    ext f
    constructor
    · rintro ⟨J, hJ, rfl⟩
      rw [mem_ofPred, s.before, Finset.card_pair ne, Finset.sum_pair ne] at hJ
      rcases hJ with h | ⟨h, h'⟩
      · rcases (by omega : J.card = 0 ∨ J.card = 1) with h | h
        · rw [Finset.card_eq_zero.1 h, monomial_empty]; exact .inl (.inl rfl)
        · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 h
          rw [monomial_single]; exact .inl (.inr ⟨k, rfl⟩)
      · obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1 h
        rw [Finset.sum_pair hkl] at h'
        exact .inr ⟨k, l, hkl, h', pair hkl⟩
    · rintro ((rfl | ⟨k, rfl⟩) | ⟨k, l, hkl, lt, rfl⟩)
      · exact ⟨∅, .inl (by rw [Finset.card_pair ne]; simp), monomial_empty⟩
      · exact ⟨{k}, .inl (by rw [Finset.card_pair ne]; simp), monomial_single k⟩
      · refine ⟨{k, l}, s.before.2 (.inr ⟨?_, ?_⟩), pair hkl⟩
        · rw [Finset.card_pair ne, Finset.card_pair hkl]
        · rwa [Finset.sum_pair ne, Finset.sum_pair hkl]
  rw [Standard, eq, pair ne]
  exact ⟨fun h => ⟨ne, h⟩, fun h => h.2⟩

theorem standard_lex {z : Fin m → X → ℝ} {i j : Fin m} (ne : i ≠ j) :
    Standard LexLess z {i, j} ↔ (graph (lex m) z).Adj i j := sums_lex.graph ne
theorem standard_colex {z : Fin m → X → ℝ} {i j : Fin m} (ne : i ≠ j) :
    Standard ColexLess z {i, j} ↔ (graph (colex m) z).Adj i j := sums_colex.graph ne
theorem standard_lex_reverse {z : Fin m → X → ℝ} {i j : Fin m} (ne : i ≠ j) :
    Standard (Function.swap LexLess) z {i, j} ↔ (graph (-lex m) z).Adj i j :=
  sums_lex.swap.graph ne
theorem standard_colex_reverse {z : Fin m → X → ℝ} {i j : Fin m} (ne : i ≠ j) :
    Standard (Function.swap ColexLess) z {i, j} ↔ (graph (-colex m) z).Adj i j :=
  sums_colex.swap.graph ne

/-! ## The two graphs of a pair of sets of vectors -/

/-- Lemma 10 for a pair of sets of vectors. -/
theorem pair_orders {A B : Set (Fin m → ℝ)} (fA : A.Finite) (fB : B.Finite) (zA : 0 ∈ A)
    (zB : 0 ∈ B) (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) {x y : Fin m → Fin m → ℝ}
    (hx : ∀ i, x i ∈ A) (hy : ∀ j, y j ∈ B) (low : ∀ i j, j < i → x i ⬝ᵥ y j = 0)
    (diag : ∀ i, x i ⬝ᵥ y i = 1) {w : Fin m → ℤ} (hw : Weight w) :
    let G := graph w fun j (p : A) => p.val ⬝ᵥ y j
    (∀ i j, ¬ (G.Adj i j ∧ (graph (-w) fun i (q : B) => x i ⬝ᵥ q.val).Adj i j)) ∧
    A.ncard ≤ cl G Finset.univ ∧ B.ncard ≤ cl Gᶜ Finset.univ := by
  intro G
  obtain ⟨f, spanA, spanB⟩ := pair_flag zA hx hy low diag
  let _ : Fintype A := fA.fintype
  let _ : Fintype B := fB.fintype
  have c := pair_config zA zB bin spanB
  obtain ⟨points, functions⟩ := c.sizes f hw
  have square : ∀ {t : ℝ}, t = 0 ∨ t = 1 → t * t = t := by rintro t (h | h) <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, upper, one, eval⟩ := c.coordinates f.1 (p := ⟨0, zA⟩) (q := fun i => ⟨x i, hx i⟩)
      (fun i => by simp) low diag
    refine two_orders (M := fun (p : A) (q : B) => p.val ⬝ᵥ q.val)
      (fun p q => square (bin _ p.property _ q.property))
      (fun j => funext fun p => square (bin _ p.property _ (hy j)))
      (fun i => funext fun q => square (bin _ (hx i) _ q.property)) upper one ?_ hw
    intro p q
    exact eval (fun p : A => p.val ⬝ᵥ q.val)
      (Submodule.subset_span ⟨q.val, q.property, .inl rfl⟩) (by simp) p
  · rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  · rw [pair_ncard zA fB bin spanA] at functions
    exact Nat.le_of_mul_le_mul_left functions two_pos

end SignProjection.Front
