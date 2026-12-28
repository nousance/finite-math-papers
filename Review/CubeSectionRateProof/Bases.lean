module

public import Review.CubeSectionRateProof.Fourier
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
/-! # Few forms and disjoint column bases -/

noncomputable section
namespace CubeRate
set_option linter.unusedSectionVars false
open Finset Module
open scoped Classical

variable {ι J : Type*} [Fintype ι]

/-- The rows in `T` are independent on the columns in `D`. -/
def Full (a : J → ι → ℚ) (T : Finset J) (D : Finset ι) : Prop :=
  ∀ c : J → ℚ, (∀ i ∈ D, ∑ t ∈ T, c t * a t i = 0) → ∀ t ∈ T, c t = 0

lemma Full.mono {a : J → ι → ℚ} {T : Finset J} {D E : Finset ι} (h : Full a T D) (hDE : D ⊆ E) :
    Full a T E := fun c hc => h c fun i hi => hc i (hDE hi)

/-- The column of `i` on the rows `T`. -/
def col (a : J → ι → ℚ) (T : Finset J) (i : ι) : T → ℚ := fun t => a t i

lemma Full.span {a : J → ι → ℚ} {T : Finset J} {D : Finset ι} (h : Full a T D) :
    Submodule.span ℚ (Set.range fun i : D => col a T i) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf
  let c : J → ℚ := fun t => if ht : t ∈ T then f (Pi.single ⟨t, ht⟩ 1) else 0
  have hfc : ∀ x : T → ℚ, f x = ∑ t : T, c t * x t := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine sum_congr rfl fun t _ => ?_
    have : (Pi.single t (x t) : T → ℚ) = x t • Pi.single t 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul]
    simp [c, mul_comm]
  have hc := h c (fun i hi => by
    have h1 : f (col a T i) = 0 := hle (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    rw [hfc] at h1
    rw [← sum_coe_sort]
    exact h1)
  ext t
  rw [LinearMap.comp_apply, hfc]
  simp only [LinearMap.zero_comp, LinearMap.zero_apply]
  exact sum_eq_zero fun u _ => by rw [hc u u.2, zero_mul]

/-- Independent rows have a square block of independent columns. -/
lemma Full.block {a : J → ι → ℚ} {T : Finset J} {D : Finset ι} (h : Full a T D) :
    ∃ E ⊆ D, #E = #T ∧ Full a T E := by
  obtain ⟨κ, g, hg, hsp, hli⟩ := exists_linearIndependent' ℚ (fun i : D => col a T i)
  rw [h.span] at hsp
  have : Finite κ := Finite.of_injective g hg
  let _ := Fintype.ofFinite κ
  have hc : Fintype.card κ = #T := by
    have := finrank_span_eq_card hli
    rw [hsp] at this
    simpa using this.symm
  refine ⟨univ.image fun x => (g x : ι), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact (g x).2
  · rw [card_image_of_injective _ (fun x y h => hg (Subtype.ext h)), card_univ, hc]
  · intro c h0 t ht
    let f : (T → ℚ) →ₗ[ℚ] ℚ := ∑ t : T, c t • LinearMap.proj t
    have hf : ∀ x, f x = ∑ t : T, c t * x t := by intro x; simp [f]
    have h2 : (⊤ : Submodule ℚ (T → ℚ)) ≤ LinearMap.ker f := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      change f _ = 0
      rw [hf]
      have := h0 (g x) (mem_image.mpr ⟨x, mem_univ _, rfl⟩)
      rw [← sum_coe_sort] at this
      exact this
    have h3 : f (Pi.single ⟨t, ht⟩ 1) = 0 := h2 trivial
    rw [hf] at h3
    simpa [Pi.single_apply] using h3

/-- A square block with independent rows has independent columns. -/
lemma Full.columns {a : J → ι → ℚ} {T : Finset J} {D : Finset ι} (h : Full a T D) (hc : #D = #T) :
    LinearIndependent ℚ (fun i : D => col a T i) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank h.span.ge (by simp [hc])

/-- `T` has `n` disjoint column bases. -/
def Fam (a : J → ι → ℚ) (T : Finset J) (n : ℕ) : Prop :=
  ∃ D : Fin n → Finset ι, (∀ b, #(D b) = #T ∧ Full a T (D b)) ∧ ∀ b c, b ≠ c → Disjoint (D b) (D c)

/-- A row that is dependent on `T` over the columns `D` is a combination of `T` there. -/
lemma Full.comb {a : J → ι → ℚ} {T : Finset J} {D : Finset ι} {j : J} (hj : j ∉ T)
    (hT : Full a T D) (hnot : ¬ Full a (insert j T) D) :
    ∃ c : J → ℚ, ∀ i ∈ D, a j i = ∑ t ∈ T, c t * a t i := by
  unfold Full at hnot
  push Not at hnot
  obtain ⟨c, hc, t, ht, hct⟩ := hnot
  have hcj : c j ≠ 0 := by
    intro h0
    have h3 := hT c (fun i hi => by
      have := hc i hi
      rwa [sum_insert hj, h0, zero_mul, zero_add] at this)
    rcases mem_insert.mp ht with rfl | ht
    · exact hct h0
    · exact hct (h3 t ht)
  refine ⟨fun t => - c t / c j, fun i hi => ?_⟩
  have h4 := hc i hi
  rw [sum_insert hj] at h4
  have h5 : ∑ t ∈ T, -c t / c j * a t i = - (∑ t ∈ T, c t * a t i) / c j := by
    rw [neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h5]
  field_simp
  linarith

/-- If one more row does not have many disjoint bases, it is a combination off a small set. -/
lemma combination (a : J → ι → ℚ) {T : Finset J} {j : J} (hj : j ∉ T) {n M : ℕ}
    (h1 : Fam a T M) (h2 : ¬ Fam a (insert j T) n) (hM : (#T + 1) * n < M) :
    ∃ c : J → ℚ, #(univ.filter fun i => a j i ≠ ∑ t ∈ T, c t * a t i) ≤ (#T + 1) * n := by
  obtain ⟨p, hp, hp1⟩ : ∃ p < n, Fam a (insert j T) p ∧ ¬ Fam a (insert j T) (p+1) := by
    by_contra hno
    push Not at hno
    have : ∀ p ≤ n, Fam a (insert j T) p := by
      intro p
      induction p with
      | zero => exact fun _ => ⟨fun b => b.elim0, fun b => b.elim0, fun b => b.elim0⟩
      | succ p ih => exact fun hp => hno p hp (ih (by omega))
    exact h2 (this n le_rfl)
  obtain ⟨⟨D, hD, hdis⟩, hmax⟩ := hp1
  let U : Finset ι := univ.biUnion D
  have hU : #U ≤ (#T+1) * n := by
    refine card_biUnion_le.trans ?_
    simp_rw [(hD _).1, card_insert_of_notMem hj]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hp.le
  obtain ⟨E, hE, hEd⟩ := h1
  obtain ⟨b, hb⟩ : ∃ b, Disjoint (E b) U := by
    by_contra hno
    push Not at hno
    simp_rw [not_disjoint_iff] at hno
    choose g hg1 hg2 using hno
    have hinj : Function.Injective g := by
      intro x y hxy
      by_contra hne
      exact disjoint_left.mp (hEd x y hne) (hg1 x) (hxy ▸ hg1 y)
    have : M ≤ #U := by
      have := card_le_card_of_injOn (s := univ) g (fun x _ => hg2 x) hinj.injOn
      simpa using this
    omega
  have hT : Full a T Uᶜ := (hE b).2.mono fun i hi => mem_compl.mpr (disjoint_left.mp hb hi)
  have hnot : ¬ Full a (insert j T) Uᶜ := by
    intro hf
    obtain ⟨F, hF, hFc, hFf⟩ := hf.block
    refine hmax ⟨Fin.cons F D, ?_, ?_⟩
    · intro b
      refine Fin.cases ?_ (fun b => ?_) b
      · exact ⟨hFc, hFf⟩
      · simpa using hD b
    · have hFD : ∀ b, Disjoint F (D b) := by
        intro b
        refine disjoint_left.mpr fun i hi hi' => ?_
        exact (mem_compl.mp (hF hi)) (mem_biUnion.mpr ⟨b, mem_univ _, hi'⟩)
      intro b c
      refine Fin.cases ?_ (fun b => ?_) b <;> refine Fin.cases ?_ (fun c => ?_) c
      · intro h; exact absurd rfl h
      · intro _; simpa using hFD c
      · intro _; simpa using (hFD b).symm
      · intro h; simpa using hdis b c (fun h' => h (by rw [h']))
  obtain ⟨c, hc⟩ := hT.comb hj hnot
  refine ⟨c, (card_le_card ?_).trans hU⟩
  intro i hi
  by_contra hiU
  exact (mem_filter.mp hi).2 (hc i (mem_compl.mpr hiU))

lemma central_sq (m : ℕ) : m.centralBinom^2 * (2*m+1) ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h1 : (m+1)^2 * ((m+1).centralBinom^2 * (2*(m+1)+1)) ≤ (m+1)^2 * 16^(m+1) := by
      calc _ = ((m+1) * (m+1).centralBinom)^2 * (2*m+3) := by ring
        _ = m.centralBinom^2 * (2*m+1) * (4*((2*m+1)*(2*m+3))) := by rw [h]; ring
        _ ≤ 16^m * (4*((2*m+1)*(2*m+3))) := Nat.mul_le_mul_right _ ih
        _ ≤ 16^m * (16*(m+1)^2) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)

/-- The proportion of subsets with prescribed sums in the rows `T`. -/
lemma rat_hits (a : J → ι → ℚ) (T : Finset J) (u : J → ℚ) {m : ℕ} (hm : 0 < m)
    (h : Fam a T (2*m)) :
    (#((univ : Finset (Finset ι)).filter fun x => ∀ t ∈ T, ∑ i ∈ x, a t i = u t) : ℝ) ≤
      ((m.centralBinom : ℝ) / 4^m)^#T * 2^(Fintype.card ι) := by
  obtain ⟨D, hD, hdis⟩ := h
  let d : J → ℕ := fun t => ∏ i, (a t i).den
  have hd : ∀ t, (d t : ℚ) ≠ 0 := fun t => by
    exact_mod_cast (prod_pos fun i _ => (a t i).den_pos).ne'
  have hA : ∀ t i, ∃ z : ℤ, (z:ℚ) = d t * a t i := by
    intro t i
    obtain ⟨e, he⟩ := dvd_prod_of_mem (fun i => (a t i).den) (mem_univ i)
    refine ⟨e * (a t i).num, ?_⟩
    have h1 : (d t : ℚ) = (a t i).den * e := by exact_mod_cast he
    have h2 := Rat.den_mul_eq_num (a t i)
    push_cast
    rw [h1]; linear_combination (-(e:ℚ)) * h2
  choose A hA using hA
  let eT : Fin #T ≃ T := T.equivFin.symm
  let eD : ∀ b, Fin #T ≃ D b := fun b => (finCongr (hD b).1.symm).trans (D b).equivFin.symm
  let N : ℕ := 1 + m * ∑ t ∈ T, ∑ i, (A t i).natAbs
  have : NeZero N := ⟨by omega⟩
  let v : ι → Fin #T → ZMod N := fun i s => ((A (eT s) i : ℤ) : ZMod N)
  by_cases hne : ((univ : Finset (Finset ι)).filter fun x => ∀ t ∈ T, ∑ i ∈ x, a t i = u t).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨x0, hx0⟩ := hne
  replace hx0 := (mem_filter.mp hx0).2
  have key := hits_le v (∑ i ∈ x0, v i) hm (fun b s => (eD b s : ι)) (by
    rintro ⟨b, s⟩ ⟨c, r⟩ h
    dsimp only at h
    have hbc : b = c := by
      by_contra hbc
      exact disjoint_left.mp (hdis b c hbc) (eD b s).2 (h ▸ (eD c r).2)
    subst hbc
    rw [(eD b).injective (Subtype.ext h)]) (by
    intro b c hc h0
    have h1 : ∀ t ∈ T, ∑ j, c j * A t (eD b j) = 0 := by
      intro t ht
      have h2 := congrFun h0 (eT.symm ⟨t, ht⟩)
      rw [Finset.sum_apply] at h2
      simp only [Pi.smul_apply, Pi.zero_apply, v, Equiv.apply_symm_apply, zsmul_eq_mul] at h2
      have h3 : ((∑ j, c j * A t (eD b j) : ℤ) : ZMod N) = 0 := by
        push_cast; exact h2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      refine Int.eq_zero_of_abs_lt_dvd h3 ?_
      calc |∑ j, c j * A t (eD b j)| ≤ ∑ j, |c j * A t (eD b j)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (m:ℤ) * |A t (eD b j)| := sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
        _ = m * ∑ j, |A t (eD b j)| := by rw [mul_sum]
        _ ≤ m * ∑ i, |A t i| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← sum_image (s := univ) (g := fun j => (eD b j : ι)) (f := fun i => |A t i|)
              (fun x _ y _ hxy => (eD b).injective (Subtype.ext hxy))]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
        _ ≤ m * ∑ t ∈ T, ∑ i, |A t i| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact single_le_sum (f := fun t => ∑ i, |A t i|)
              (fun t _ => sum_nonneg fun _ _ => abs_nonneg _) ht
        _ < N := by
            simp only [N]
            push_cast
            omega
    have hli := (hD b).2.columns (hD b).1
    rw [Fintype.linearIndependent_iff] at hli
    have h4 := hli (fun i => c ((eD b).symm i)) (by
      ext t
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col]
      have h5 := h1 t t.2
      have h6 : (d t : ℚ) * ∑ i : D b, (c ((eD b).symm i) : ℚ) * a t i = 0 := by
        rw [← (eD b).sum_comp, mul_sum]
        have : ((∑ j, c j * A t (eD b j) : ℤ) : ℚ) = 0 := by rw [h5]; simp
        push_cast at this
        rw [← this]
        refine sum_congr rfl fun j _ => ?_
        rw [hA, Equiv.symm_apply_apply]; ring
      exact (mul_eq_zero.mp h6).resolve_left (hd t))
    funext j
    have := h4 (eD b j)
    simpa using this)
  have hcast : ((2*m).choose m : ℝ) / 2^(2*m) = (m.centralBinom : ℝ) / 4^m := by
    rw [Nat.centralBinom, pow_mul]; norm_num
  rw [hcast] at key
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) key
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  replace hx := (mem_filter.mp hx).2
  funext s
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [v]
  rw [← Int.cast_sum, ← Int.cast_sum]
  congr 1
  have : ((∑ i ∈ x, A (eT s) i : ℤ) : ℚ) = ((∑ i ∈ x0, A (eT s) i : ℤ) : ℚ) := by
    push_cast
    simp_rw [hA, ← mul_sum]
    rw [hx _ (eT s).2, hx0 _ (eT s).2]
  exact_mod_cast this

end CubeRate
