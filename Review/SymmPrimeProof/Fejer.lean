module

public import Review.SymmPrimeProof.Sumsets
public import Review.SymmCountEncodingProof.Cube
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # The Fejér bound and short relations at a larger prime

The proof counts pairs of words directly: the sum of `∏ |∑_{k<B} e(k x_i)|²` over a coset of `D`
is at most `q^d` times the number of pairs of words whose difference is a short relation. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount FiniteMath.SymmNaming Finset Module Matrix
open scoped Classical

theorem abs_sum (B : ℕ) : 2 * ∑ k ∈ range B, |2*(k:ℝ) - ((B:ℝ)-1)| ≤ (B:ℝ)^2 := by
  induction B using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more B ih _ =>
    rw [sum_range_succ, sum_range_succ']
    have e : ∑ k ∈ range B, |2*((k+1 : ℕ):ℝ) - (((B+2 : ℕ):ℝ)-1)| =
        ∑ k ∈ range B, |2*(k:ℝ) - ((B:ℝ)-1)| :=
      sum_congr rfl fun k _ => by congr 1; push_cast; ring
    rw [e]
    have e1 : |2*((0 : ℕ):ℝ) - (((B+2 : ℕ):ℝ)-1)| = B+1 := by
      rw [abs_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)])]; push_cast; ring
    have e2 : |2*((B+1 : ℕ):ℝ) - (((B+2 : ℕ):ℝ)-1)| = B+1 := by
      rw [abs_of_nonneg (by push_cast; linarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)])]; push_cast; ring
    rw [e1, e2]; push_cast; nlinarith

variable {q : ℕ} [Fact q.Prime]

/-- The Dirichlet sum. -/
def dir (q : ℕ) [NeZero q] (B : ℕ) (z : ZMod q) : ℂ := ∑ k : Fin B, ZMod.stdAddChar (((k:ℕ) : ZMod q) * z)

theorem dir_ge {B m n : ℕ} (hB : 1 ≤ B) (hq : 2*B*m < q) (hn : n ≤ m) :
    (B:ℝ)/2 ≤ ‖dir q B (n : ZMod q)‖ := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have B0 : (0:ℝ) < B := by exact_mod_cast hB
  have h2 : 2*(B:ℝ)*n < q := by
    have : 2*B*n < q := lt_of_le_of_lt (Nat.mul_le_mul_left _ hn) hq
    exact_mod_cast this
  let ω : ℂ := Complex.exp (((-(Real.pi*((B:ℝ)-1)*n/q) : ℝ) : ℂ) * Complex.I)
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have e : ∀ k : ℕ, ω * ZMod.stdAddChar ((k : ZMod q) * (n : ZMod q)) =
      Complex.exp (((Real.pi*(2*(k:ℝ) - ((B:ℝ)-1))*n/q : ℝ) : ℂ) * Complex.I) := by
    intro k
    have h3 := ZMod.stdAddChar_coe (N := q) ((k*n : ℕ) : ℤ)
    push_cast at h3
    rw [h3, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h3 : ∑ k ∈ range B, Real.cos (Real.pi*(2*(k:ℝ) - ((B:ℝ)-1))*n/q) ≤ ‖dir q B (n : ZMod q)‖ := by
    calc _ = (ω * dir q B (n : ZMod q)).re := by
          unfold dir
          rw [mul_sum, Complex.re_sum, Finset.sum_range]
          refine sum_congr rfl fun k _ => ?_
          rw [e, Complex.exp_ofReal_mul_I_re]
      _ ≤ ‖ω * dir q B (n : ZMod q)‖ := Complex.re_le_norm _
      _ = _ := by rw [norm_mul, hω, one_mul]
  refine le_trans ?_ h3
  have h4 : ∀ k ∈ range B, 1 - |2*(k:ℝ) - ((B:ℝ)-1)|/B ≤ Real.cos (Real.pi*(2*(k:ℝ) - ((B:ℝ)-1))*n/q) := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ B := by exact_mod_cast mem_range.1 hk
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    set a := |2*(k:ℝ) - ((B:ℝ)-1)| with ha
    have a0 : 0 ≤ a := abs_nonneg _
    have aB : a ≤ B := by rw [ha, abs_le]; constructor <;> linarith
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have nq : (n:ℝ)/q ≤ 1/(2*B) := by
      rw [div_le_div_iff₀ q0 (by positivity)]; linarith
    have e1 : |Real.pi*(2*(k:ℝ) - ((B:ℝ)-1))*n/q| = Real.pi * (a * (n/q)) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg n0, abs_of_pos q0]; ring
    have h5 : a * (n/q) ≤ a/(2*B) := by
      calc a * ((n:ℝ)/q) ≤ a * (1/(2*B)) := by gcongr
        _ = _ := by ring
    have h6 : a/(2*B) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [← Real.cos_abs, e1]
    have h7 := Real.one_sub_mul_le_cos (x := Real.pi * (a * (n/q))) (by positivity)
      (by have := mul_le_mul_of_nonneg_left (h5.trans h6) Real.pi_pos.le; linarith)
    refine le_trans ?_ h7
    have e2 : 2/Real.pi * (Real.pi * (a * (n/q))) = 2*(a*(n/q)) := by
      have := Real.pi_ne_zero; field_simp
    have e3 : a/B = 2*(a/(2*B)) := by field_simp
    rw [e2, e3]; linarith
  refine le_trans ?_ (sum_le_sum h4)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div]
  have h5 : (∑ k ∈ range B, |2*(k:ℝ) - ((B:ℝ)-1)|)/B ≤ B/2 := by
    rw [div_le_iff₀ B0]; have := abs_sum B; nlinarith
  linarith

/-- The orthogonal space. -/
def perp {t : ℕ} (D : Submodule (ZMod q) (Fin t → ZMod q)) : Submodule (ZMod q) (Fin t → ZMod q) where
  carrier := {a | ∀ x ∈ D, a ⬝ᵥ x = 0}
  zero_mem' := fun x _ => zero_dotProduct x
  add_mem' := fun ha hb x hx => by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
  smul_mem' := fun c a ha x hx => by rw [smul_dotProduct, ha x hx, smul_zero]

theorem perp_dim {t : ℕ} (D : Submodule (ZMod q) (Fin t → ZMod q)) :
    finrank (ZMod q) D + finrank (ZMod q) (perp D) ≤ t := by
  let φ : perp D →ₗ[ZMod q] D.dualAnnihilator :=
    { toFun := fun x => ⟨
        { toFun := fun y => x.1 ⬝ᵥ y
          map_add' := fun a b => dotProduct_add _ _ _
          map_smul' := fun a b => dotProduct_smul _ _ _ }, by
        rw [Submodule.mem_dualAnnihilator]; exact fun y hy => x.2 y hy⟩
      map_add' := fun a b => Subtype.ext (LinearMap.ext fun y => by
        change (a.1 + b.1) ⬝ᵥ y = a.1 ⬝ᵥ y + b.1 ⬝ᵥ y
        rw [add_dotProduct])
      map_smul' := fun a b => Subtype.ext (LinearMap.ext fun y => by
        change (a • b.1) ⬝ᵥ y = a • (b.1 ⬝ᵥ y)
        rw [smul_dotProduct]) }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (dotProduct_eq_zero _ fun y => LinearMap.congr_fun (congrArg Subtype.val hx) y)
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  rw [Module.finrank_fin_fun] at h2
  omega

/-- Box points with differences in `C`. -/
theorem box_le {t B : ℕ} (hB : B ≤ q) (C : Submodule (ZMod q) (Fin t → ZMod q))
    (S : Finset (Fin t → Fin B))
    (h : ∀ a ∈ S, ∀ b ∈ S, (fun i => ((a i : ℕ) : ZMod q) - ((b i : ℕ) : ZMod q)) ∈ C) :
    S.card ≤ B ^ finrank (ZMod q) C := by
  have r := rankFn C
  obtain ⟨X, -, h1, h2, -, -⟩ := extend (lrank C) r ∅ ∅ (by simp [r.empty]) (by simp [r.empty])
  rw [empty_union] at h2
  have hX : X.card = finrank (ZMod q) C := by rw [← lrank_univ, ← h1]; simp
  have inj : ∀ a b : Fin B, ((a:ℕ) : ZMod q) = ((b:ℕ) : ZMod q) → a = b := by
    intro a b hab
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
    rw [Nat.mod_eq_of_lt (a.2.trans_le hB), Nat.mod_eq_of_lt (b.2.trans_le hB)] at this
    exact Fin.ext this
  calc S.card ≤ (univ : Finset (↥X → Fin B)).card := by
        refine card_le_card_of_injOn (fun a i => a i) (fun _ _ => mem_univ _) ?_
        intro a ha b hb hab
        have h3 := eq_zero_of_full C X h2 _ (h a ha b hb) (fun i hi => by
          have := congrFun hab ⟨i, hi⟩
          change a i = b i at this
          simp [this])
        funext i
        exact inj _ _ (sub_eq_zero.1 (congrFun h3 i))
    _ = _ := by simp [hX]

/-- Integer words with entries below `B` in absolute value which annihilate `D` modulo `q`. -/
def shortWords {t : ℕ} (B : ℕ) (D : Submodule (ZMod q) (Fin t → ZMod q)) :
    Submodule (ZMod q) (Fin t → ZMod q) :=
  Submodule.span (ZMod q) {a | ∃ h : Fin t → ℤ, (∀ i, |h i| < B) ∧ (∀ x ∈ D, red q t h ⬝ᵥ x = 0) ∧
    a = red q t h}

theorem short_le {t : ℕ} (B : ℕ) (D : Submodule (ZMod q) (Fin t → ZMod q)) :
    shortWords B D ≤ perp D := by
  refine Submodule.span_le.2 ?_
  rintro a ⟨h, -, h2, rfl⟩; exact h2

theorem coset_sum {t : ℕ} (D : Submodule (ZMod q) (Fin t → ZMod q)) (v a : Fin t → ZMod q) :
    ‖∑ x ∈ univ.filter (fun x => x - v ∈ D), (ZMod.stdAddChar (a ⬝ᵥ x) : ℂ)‖ ≤
      if a ∈ perp D then (q:ℝ)^finrank (ZMod q) D else 0 := by
  have cD : (univ.filter fun x => x - v ∈ D).card = q ^ finrank (ZMod q) D := by
    have h1 : Nat.card D = q ^ finrank (ZMod q) D := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod]
    rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_bij (fun x _ => x - v) (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
      (fun _ _ _ _ h => sub_left_injective h) (fun x hx => ⟨x + v, mem_filter.2 ⟨mem_univ _, by
        rw [add_sub_cancel_right]; exact (mem_filter.1 hx).2⟩, add_sub_cancel_right _ _⟩)
  split_ifs with ha
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_congr rfl fun x _ => AddChar.norm_apply _ _, sum_const, nsmul_eq_mul, mul_one, cD]
    push_cast; rfl
  · obtain ⟨y, hy, hne⟩ : ∃ y ∈ D, a ⬝ᵥ y ≠ 0 := by
      by_contra hcon; push Not at hcon; exact ha hcon
    set S := ∑ x ∈ univ.filter (fun x => x - v ∈ D), (ZMod.stdAddChar (a ⬝ᵥ x) : ℂ) with hS
    have h1 : S = ZMod.stdAddChar (a ⬝ᵥ y) * S := by
      conv_lhs => rw [hS]
      rw [hS, mul_sum]
      refine sum_bij' (fun x _ => x - y) (fun x _ => x + y) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have := D.sub_mem (mem_filter.1 hx).2 hy
        rwa [sub_right_comm] at this
      · intro x hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have := D.add_mem (mem_filter.1 hx).2 hy
        rwa [sub_add_eq_add_sub] at this
      · intro x _; exact sub_add_cancel _ _
      · intro x _; exact add_sub_cancel_right _ _
      · intro x _; rw [← AddChar.map_add_eq_mul, ← dotProduct_add, add_sub_cancel]
    have h2 : (ZMod.stdAddChar (a ⬝ᵥ y) : ℂ) ≠ 1 := by
      intro h
      refine hne (ZMod.injective_stdAddChar ?_)
      rw [h, AddChar.map_zero_eq_one]
    have h3 : (1 - (ZMod.stdAddChar (a ⬝ᵥ y) : ℂ)) * S = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h).symm h2
    · rw [h, norm_zero]

theorem fejer {t B m : ℕ} (hB : 1 ≤ B) (hm : 1 ≤ m) (hq : 2*B*m < q)
    (D : Submodule (ZMod q) (Fin t → ZMod q)) (v : Fin t → ZMod q) (Z : Finset (Fin t → ℤ))
    (hZ : ∀ z ∈ Z, (∀ i, 0 ≤ z i ∧ z i ≤ m) ∧ red q t z - v ∈ D) :
    (Z.card : ℝ) * (B:ℝ)^t ≤ (q:ℝ)^finrank (ZMod q) D * 4^t *
      (B:ℝ)^finrank (ZMod q) (shortWords B D) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have B0 : (0:ℝ) < B := by exact_mod_cast hB
  have Bq : B ≤ q := by nlinarith
  have mq : m < q := by nlinarith
  set S := univ.filter fun x : Fin t → ZMod q => x - v ∈ D with hS
  let F : (Fin t → ZMod q) → ℝ := fun x => ‖∏ i, dir q B (x i)‖^2
  let w : (Fin t → Fin B) → Fin t → ZMod q := fun k i => ((k i : ℕ) : ZMod q)
  have exp : ∀ x, ∏ i, dir q B (x i) = ∑ k : Fin t → Fin B, (ZMod.stdAddChar (w k ⬝ᵥ x) : ℂ) := by
    intro x
    unfold dir
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun k _ => ?_
    have : ∀ (T : Finset (Fin t)) (g : Fin t → ZMod q),
        (ZMod.stdAddChar (∑ i ∈ T, g i) : ℂ) = ∏ i ∈ T, ZMod.stdAddChar (g i) := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
    exact (this univ _).symm
  -- lower bound
  have low : (Z.card : ℝ) * ((B:ℝ)/2)^(2*t) ≤ ∑ x ∈ S, F x := by
    have inj : ∀ z ∈ Z, ∀ z' ∈ Z, red q t z = red q t z' → z = z' := by
      intro z hz z' hz' h
      funext i
      have h1 := (hZ z hz).1 i
      have h2 := (hZ z' hz').1 i
      have h3 : ((z i : ℤ) : ZMod q) = ((z' i : ℤ) : ZMod q) := congrFun h i
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by
        rw [abs_lt]; have : (m:ℤ) < q := by exact_mod_cast mq
        constructor <;> linarith)
      linarith
    calc (Z.card : ℝ) * ((B:ℝ)/2)^(2*t) = ∑ _x ∈ Z.image (red q t), ((B:ℝ)/2)^(2*t) := by
          rw [sum_const, nsmul_eq_mul, card_image_of_injOn fun a ha b hb h => inj a ha b hb h]
      _ ≤ ∑ x ∈ Z.image (red q t), F x := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
          simp only [F]
          rw [norm_prod, mul_comm 2 t, pow_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc ((B:ℝ)/2)^t = ∏ _i : Fin t, (B:ℝ)/2 := by rw [prod_const, card_univ, Fintype.card_fin]
            _ ≤ _ := by
              refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
              have h1 := (hZ z hz).1 i
              have e : red q t z i = (((z i).toNat : ℕ) : ZMod q) := by
                change ((z i : ℤ) : ZMod q) = _
                conv_lhs => rw [← Int.toNat_of_nonneg h1.1]
                push_cast; rfl
              rw [e]
              exact dir_ge hB hq (by omega)
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro x hx
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
          exact mem_filter.2 ⟨mem_univ _, (hZ z hz).2⟩
  -- upper bound
  have up : ∑ x ∈ S, F x ≤ (B:ℝ)^t * ((B:ℝ)^finrank (ZMod q) (shortWords B D) *
      (q:ℝ)^finrank (ZMod q) D) := by
    have e1 : ((∑ x ∈ S, F x : ℝ) : ℂ) =
        ∑ k' : Fin t → Fin B, ∑ k : Fin t → Fin B, ∑ x ∈ S, (ZMod.stdAddChar ((w k - w k') ⬝ᵥ x) : ℂ) := by
      push_cast
      have e2 : ∀ x, ((F x : ℝ) : ℂ) =
          ∑ k' : Fin t → Fin B, ∑ k : Fin t → Fin B, (ZMod.stdAddChar ((w k - w k') ⬝ᵥ x) : ℂ) := by
        intro x
        simp only [F]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, exp, map_sum, mul_sum]
        refine sum_congr rfl fun k' _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]
      rw [sum_congr rfl fun x _ => e2 x, sum_comm]
      exact sum_congr rfl fun k' _ => sum_comm
    have n0 : 0 ≤ ∑ x ∈ S, F x := sum_nonneg fun _ _ => by positivity
    calc ∑ x ∈ S, F x = ‖((∑ x ∈ S, F x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg n0]
      _ ≤ ∑ k' : Fin t → Fin B, ∑ k : Fin t → Fin B,
          (if w k - w k' ∈ perp D then (q:ℝ)^finrank (ZMod q) D else 0) := by
          rw [e1]
          refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ => (norm_sum_le _ _).trans
            (sum_le_sum fun k _ => coset_sum D v _))
      _ ≤ ∑ _k' : Fin t → Fin B, ((B:ℝ)^finrank (ZMod q) (shortWords B D) *
          (q:ℝ)^finrank (ZMod q) D) := by
          refine sum_le_sum fun k' _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          gcongr
          have mem : ∀ k, w k - w k' ∈ perp D → w k - w k' ∈ shortWords B D := by
            intro k hk
            have e3 : w k - w k' = red q t fun i => ((k i : ℕ) : ℤ) - ((k' i : ℕ) : ℤ) := by
              funext i
              change ((k i : ℕ) : ZMod q) - ((k' i : ℕ) : ZMod q) = (((((k i : ℕ) : ℤ) - ((k' i : ℕ) : ℤ)) : ℤ) : ZMod q)
              push_cast; rfl
            refine Submodule.subset_span ⟨_, fun i => ?_, ?_, e3⟩
            · have := (k i).2; have := (k' i).2; rw [abs_lt]; constructor <;> omega
            · rw [← e3]; exact hk
          have := box_le Bq (shortWords B D) (univ.filter fun k => w k - w k' ∈ perp D) (by
            intro a ha b hb
            have h1 := (shortWords B D).sub_mem (mem a (mem_filter.1 ha).2) (mem b (mem_filter.1 hb).2)
            rwa [sub_sub_sub_cancel_right] at h1)
          exact_mod_cast this
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; simp
  have h := low.trans up
  have e : ((B:ℝ)/2)^(2*t) = (B:ℝ)^t * (B:ℝ)^t / 4^t := by
    rw [pow_mul, div_pow, div_pow, ← pow_mul, mul_comm 2 t, pow_mul]
    norm_num; ring
  rw [e] at h
  have Bt : (0:ℝ) < (B:ℝ)^t := by positivity
  have h4 : (0:ℝ) < 4^t := by positivity
  refine le_of_mul_le_mul_left ?_ Bt
  have h5 : (Z.card : ℝ) * ((B:ℝ)^t * (B:ℝ)^t / 4^t) * 4^t = (B:ℝ)^t * (Z.card * (B:ℝ)^t) := by
    field_simp
  have h6 := mul_le_mul_of_nonneg_right h h4.le
  rw [h5] at h6
  refine h6.trans (le_of_eq ?_); ring

end FiniteMath.SymmPrime
