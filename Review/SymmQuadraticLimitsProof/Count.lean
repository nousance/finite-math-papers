module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Sym.Card

@[expose] public section

/-! # Counting monomials: upper bounds for the order of a hollow matrix -/

noncomputable section
namespace FiniteMath.SymmQuadratic
open Module
open scoped Classical

variable {F : Type} [Field F]

/-- The monomial of a multiset of variables. -/
def mono {κ X : Type} (y : κ → X → F) (d : ℕ) (s : Sym κ d) (x : X) : F :=
  ((s : Multiset κ).map fun k => y k x).prod

theorem prod_mem {κ X : Type} [Fintype κ] (y : κ → X → F) :
    ∀ (d : ℕ) (c : Fin d → κ → F),
      (fun x => ∏ b, ∑ k, c b k * y k x) ∈ Submodule.span F (Set.range (mono y d)) := by
  intro d
  induction d with
  | zero =>
    intro c
    refine Submodule.subset_span ⟨Sym.nil, ?_⟩
    funext x; simp [mono]
  | succ d ih =>
    intro c
    have key : ∀ (k : κ), ∀ g ∈ Submodule.span F (Set.range (mono y d)),
        (fun x => y k x * g x) ∈ Submodule.span F (Set.range (mono y (d+1))) := by
      intro k g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨s, rfl⟩ := hg
        refine Submodule.subset_span ⟨k ::ₛ s, ?_⟩
        funext x
        change ((((k ::ₛ s : Sym κ (d+1)) : Multiset κ)).map _).prod = _
        rw [Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons]; rfl
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext x; simp
      | add g h _ _ hg hh =>
        have := Submodule.add_mem _ hg hh
        convert this using 1
        funext x; simp [mul_add]
      | smul a g _ hg =>
        have := Submodule.smul_mem _ a hg
        convert this using 1
        funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h1 : (fun x => ∏ b, ∑ k, c b k * y k x) =
        ∑ k, c 0 k • fun x => y k x * ∏ b : Fin d, ∑ k, c b.succ k * y k x := by
      funext x
      rw [Fin.prod_univ_succ, Finset.sum_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (key k _ (ih fun b => c b.succ))

theorem count {κ X : Type} [Fintype κ] (y : κ → X → F) {n d : ℕ} (c : Fin n → Fin d → κ → F)
    (pt : Fin n → X) (hd : ∀ i, ∏ b, ∑ k, c i b k * y k (pt i) ≠ 0)
    (hu : ∀ i j, i < j → ∏ b, ∑ k, c i b k * y k (pt j) = 0) :
    n ≤ (Fintype.card κ + d - 1).choose d := by
  let P : Fin n → X → F := fun i x => ∏ b, ∑ k, c i b k * y k x
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun j i => P i (pt j)
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular]
    · exact Finset.prod_ne_zero_iff.2 fun i _ => hd i
    · intro j i h; exact hu i j h
  have li : LinearIndependent F P := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : M.mulVec g = 0 := by
      funext j
      have := congrFun hg (pt j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans this
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hM this)
  let S := Submodule.span F (Set.range (mono y d))
  have hP : ∀ i, P i ∈ S := fun i => prod_mem y d (c i)
  have : FiniteDimensional F S := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have li' : LinearIndependent F (fun i => (⟨P i, hP i⟩ : S)) :=
    LinearIndependent.of_comp S.subtype li
  have h1 := li'.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  refine h1.trans ((finrank_range_le_card _).trans ?_)
  rw [Sym.card_sym_eq_choose]

/-- Affine functions of a point of a finite-dimensional space. -/
theorem count_affine {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X] {n d : ℕ}
    (φ : Fin n → Fin d → X →ₗ[F] F) (e : Fin n → Fin d → F) (pt : Fin n → X)
    (hd : ∀ i, ∏ b, (e i b + φ i b (pt i)) ≠ 0)
    (hu : ∀ i j, i < j → ∏ b, (e i b + φ i b (pt j)) = 0) :
    n ≤ (finrank F X + d).choose d := by
  let β := Module.finBasis F X
  let y : Option (Fin (finrank F X)) → X → F := fun k x => match k with
    | none => 1
    | some k => β.repr x k
  let c : Fin n → Fin d → Option (Fin (finrank F X)) → F := fun i b k => match k with
    | none => e i b
    | some k => φ i b (β k)
  have key : ∀ i b x, ∑ k, c i b k * y k x = e i b + φ i b x := by
    intro i b x
    rw [Fintype.sum_option]
    simp only [c, y, mul_one]
    congr 1
    conv_rhs => rw [← β.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h := count y c pt (by intro i; simp only [key]; exact hd i)
    (by intro i j hij; simp only [key]; exact hu i j hij)
  simpa [Fintype.card_option, Nat.add_right_comm] using h

variable {K : Type} [Field K]

/-- Factor through the coordinates of a basis of the column space. -/
theorem factor {m n : ℕ} (X : Matrix (Fin m) (Fin n) K) :
    ∃ (A : Matrix (Fin m) (Fin X.rank) K) (B : Matrix (Fin X.rank) (Fin n) K), A * B = X := by
  let V := Submodule.span K (Set.range X.col)
  let b : Module.Basis (Fin X.rank) K V := Module.finBasis K V
  let c (j : Fin n) : V := ⟨X.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨Matrix.of fun i k => (b k).val i, Matrix.of fun k j => b.repr (c j) k, ?_⟩
  ext i j
  have h := congrArg (fun v : V => v.val i) (b.sum_repr (c j))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm, c, Matrix.col_apply] using h

theorem letter_bound (L : Finset K) (h0 : (0:K) ∉ L) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hd : ∀ i, A i i = 0) (hu : ∀ i j, i < j → A i j ∈ L) :
    n ≤ (A.rank + L.card).choose L.card := by
  obtain ⟨U, V, hUV⟩ := factor A
  let l : Fin L.card → K := fun b => L.equivFin.symm b
  have hl : ∀ b, l b ∈ L := fun b => (L.equivFin.symm b).2
  have key : ∀ i j b, -l b + dotProductEquiv K (Fin A.rank) (U i) (fun k => V k j) = A i j - l b := by
    intro i j b
    have : A i j = ∑ k, U i k * V k j := by rw [← Matrix.mul_apply, hUV]
    rw [this, sub_eq_neg_add]; rfl
  have h := count_affine (F := K) (X := Fin A.rank → K) (n := n) (d := L.card)
    (fun i _ => dotProductEquiv K _ (U i)) (fun _ b => -l b) (fun j k => V k j)
    (by
      intro i
      refine Finset.prod_ne_zero_iff.2 fun b _ => ?_
      rw [key, hd, zero_sub, neg_ne_zero]
      exact fun h => h0 (h ▸ hl b))
    (by
      intro i j hij
      refine Finset.prod_eq_zero (Finset.mem_univ (L.equivFin ⟨A i j, hu i j hij⟩)) ?_
      rw [key]; simp [l])
  simpa using h

/-- Greedy rows: each row is a combination of selected rows up to it. -/
theorem greedy {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (J : Finset (Fin n)) (c : Fin n → Fin n → K), J.card ≤ A.rank ∧
      ∀ i, (∑ k ∈ J.filter (· ≤ i), c i k • A k) = A i := by
  let J : Finset (Fin n) := Finset.univ.filter fun i => A i ∉ Submodule.span K (A '' {k | k < i})
  have h1 : ∀ i, A i ∈ Submodule.span K (A '' (J.filter (· ≤ i) : Finset (Fin n))) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i ∈ J
      · exact Submodule.subset_span ⟨i, by simp [hi], rfl⟩
      · have h2 : A i ∈ Submodule.span K (A '' {k | k < i}) := by
          simpa [J] using hi
        refine (Submodule.span_le.2 ?_) h2
        rintro _ ⟨k, hk, rfl⟩
        refine Submodule.span_mono (Set.image_mono ?_) (ih k hk)
        intro u hu
        have hu := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hu.1, hu.2.trans (le_of_lt hk)⟩)
  have h2 : ∀ m : ℕ, (J.filter fun k => k.val < m).card ≤
      finrank K (Submodule.span K (A '' {k | k.val < m})) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : ∃ i ∈ J, i.val = m
      · obtain ⟨i, hi, rfl⟩ := hm
        have e1 : (J.filter fun k => k.val < i.val + 1) = insert i (J.filter fun k => k.val < i.val) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨a, b⟩; by_cases hk : k.val = i.val
            · exact Or.inl hk
            · exact Or.inr ⟨a, by omega⟩
          · rintro (a | ⟨a, b⟩)
            · rw [Fin.ext a]; exact ⟨hi, by omega⟩
            · exact ⟨a, by omega⟩
        rw [e1, Finset.card_insert_of_notMem (by simp)]
        have hni : A i ∉ Submodule.span K (A '' {k | k.val < i.val}) := (Finset.mem_filter.1 hi).2
        have hlt : Submodule.span K (A '' {k | k.val < i.val}) <
            Submodule.span K (A '' {k | k.val < i.val + 1}) := by
          refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun k hk => Nat.lt_succ_of_lt hk)) ?_
          intro h
          exact hni (h ▸ Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · have e1 : (J.filter fun k => k.val < m + 1) = J.filter fun k => k.val < m := by
          ext k
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨a, b⟩
            have : k.val ≠ m := fun h => hm ⟨k, a, h⟩
            exact ⟨a, by omega⟩
          · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
        rw [e1]
        exact ih.trans (Submodule.finrank_mono
          (Submodule.span_mono (Set.image_mono fun k hk => Nat.lt_succ_of_lt hk)))
  have h3 : J.card ≤ A.rank := by
    have h := h2 n
    have e1 : (J.filter fun k => k.val < n) = J := Finset.filter_true_of_mem fun k _ => k.2
    rw [e1] at h
    rw [Matrix.rank_eq_finrank_span_row]
    exact h.trans (Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _)))
  have h4 : ∀ i, ∃ c : Fin n → K, (∑ k ∈ J.filter (· ≤ i), c k • A k) = A i := fun i =>
    (Submodule.mem_span_image_finset_iff_exists_fun' K).1 (h1 i)
  choose c hc using h4
  exact ⟨J, c, h3, hc⟩

theorem cover' [Algebra F K] (L : Finset K) (d : ℕ) (f : Fin d → K →ₗ[F] F)
    (hf : ∀ l ∈ L, ∃ b, f b l = 1) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hd : ∀ i, A i i = 0) (hu : ∀ i j, i < j → A i j ∈ L) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + d).choose d := by
  obtain ⟨J, c, hJ, hc⟩ := greedy A
  let W := Submodule.span F (L : Set K)
  have : FiniteDimensional F W := FiniteDimensional.span_of_finite F L.finite_toSet
  let h : Fin n → (J → W) →ₗ[F] K := fun i =>
    ∑ k : J, if k.1 ≤ i then (LinearMap.mulLeft F (c i k)) ∘ₗ W.subtype ∘ₗ LinearMap.proj k else 0
  let pt : Fin n → J → W := fun j k =>
    if hk : k.1 < j then ⟨A k j, Submodule.subset_span (hu _ _ hk)⟩ else 0
  have key : ∀ i j, i ≤ j → h i (pt j) = A i j := by
    intro i j hij
    have e := congrFun (hc i) j
    rw [Finset.sum_apply, Finset.sum_filter, ← Finset.sum_coe_sort J] at e
    rw [← e]
    simp only [h, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
        LinearMap.mulLeft_apply, Pi.smul_apply, smul_eq_mul, pt]
      rcases (hk.trans hij).lt_or_eq with h1 | h1
      · rw [dif_pos h1]
      · rw [dif_neg (by rw [h1]; exact lt_irrefl _), h1, hd]; simp
    · rfl
  have hcount := count_affine (F := F) (X := J → W) (n := n) (d := d)
    (fun i b => -(f b ∘ₗ h i)) (fun _ _ => 1) pt
    (by
      intro i
      simp [key i i le_rfl, hd])
    (by
      intro i j hij
      obtain ⟨b, hb⟩ := hf _ (hu i j hij)
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      simp [key i j hij.le, hb])
  refine hcount.trans (Nat.choose_le_choose _ (Nat.add_le_add_right ?_ _))
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    mul_comm]
  exact Nat.mul_le_mul_left _ hJ

theorem cover [Algebra F K] (L : Finset K) (d : ℕ)
    (f : Fin d → Submodule.span F (L : Set K) →ₗ[F] F)
    (hf : ∀ l, ∀ hl : l ∈ L, ∃ b, f b ⟨l, Submodule.subset_span hl⟩ = 1) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hd : ∀ i, A i i = 0) (hu : ∀ i j, i < j → A i j ∈ L) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + d).choose d := by
  choose g hg using fun b => LinearMap.exists_extend (f b)
  refine cover' L d g (fun l hl => ?_) A hd hu
  obtain ⟨b, hb⟩ := hf l hl
  exact ⟨b, by rw [← hb, ← hg b]; rfl⟩

theorem one_on [Algebra F K] (s : Set K) (hs : LinearIndepOn F id s) :
    ∃ f : K →ₗ[F] F, ∀ v ∈ s, f v = 1 := by
  let β := Module.Basis.extend hs
  refine ⟨β.constr F fun _ => 1, fun v hv => ?_⟩
  have : β ⟨v, hs.subset_extend (Set.subset_univ s) hv⟩ = v := Module.Basis.extend_apply_self hs _
  conv_lhs => rw [← this]
  rw [Module.Basis.constr_basis]

theorem cover_two [Algebra F K] (L : Finset K) (h0 : (0:K) ∉ L)
    (hs : finrank F (Submodule.span F (L : Set K)) + 1 = L.card) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hd : ∀ i, A i i = 0) (hu : ∀ i j, i < j → A i j ∈ L) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + 2).choose 2 := by
  obtain ⟨b, hbL, hsp, hli⟩ := exists_linearIndependent F (L : Set K)
  have hbf : b.Finite := L.finite_toSet.subset hbL
  let := hbf.fintype
  have hcard : b.toFinset.card = finrank F (Submodule.span F (L : Set K)) := by
    rw [← hsp, finrank_span_set_eq_card hli]
  have hbL' : b.toFinset ⊆ L := fun x hx => by exact_mod_cast hbL (Set.mem_toFinset.1 hx)
  have hdiff : (L \ b.toFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hbL']; omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.1 hdiff
  have hl0 : l₀ ∈ L := (Finset.mem_sdiff.1 (hl₀ ▸ Finset.mem_singleton_self l₀)).1
  obtain ⟨f, hf⟩ := one_on b hli
  obtain ⟨g, hg⟩ := one_on (F := F) ({l₀} : Set K)
    (LinearIndepOn.singleton (v := id) (fun h => h0 (by simpa using h ▸ hl0)))
  refine cover' L 2 ![f, g] (fun l hl => ?_) A hd hu
  by_cases h : l ∈ b
  · exact ⟨0, hf l h⟩
  · have : l ∈ L \ b.toFinset := Finset.mem_sdiff.2 ⟨hl, by simpa using h⟩
    rw [hl₀, Finset.mem_singleton] at this
    exact ⟨1, this ▸ hg l₀ rfl⟩

end FiniteMath.SymmQuadratic
