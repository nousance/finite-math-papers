module

public import Review.SymmTypesProof.Total
public import Review.SymmLawsWeightsProof.Upper
public import Review.SymmLawsGroupProof.Groups

@[expose] public section

/-! # Prescribed entry counts -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open FiniteMath.SymmLaws (cut levels ent free)
open FiniteMath.SymmCount (omega scaleT FreimanRuzsa)
open scoped Classical

variable {k : ℕ}

/-- The alphabet as a set. -/
abbrev alph (l : Fin k → ℂ) : Finset ℂ := univ.image l

/-- Letters by index. -/
def idx (l : Fin k → ℂ) (hl : Function.Injective l) : Fin k ≃ ↥(alph l) :=
  Equiv.ofBijective (fun i => ⟨l i, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ h => hl (congrArg Subtype.val h), fun x => by
      obtain ⟨i, -, hi⟩ := mem_image.1 x.2; exact ⟨i, Subtype.ext hi⟩⟩

/-- The three models with the multiplicities `m`. -/
def arrays (l : Fin k → ℂ) (T : Kind) (n : ℕ) (m : Fin k → ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | Aᵀ = T.sign • A ∧ (∀ i j, i < j → A i j ∈ Set.range l) ∧ (∀ i, T.diag (alph l) (A i i)) ∧
    ∀ s, {e : Fin n × Fin n | e.1 < e.2 ∧ A e.1 e.2 = l s}.ncard = m s}

theorem arrays_eq (hk : 2 ≤ k) (l : Fin k → ℂ) (hl : Function.Injective l) (T : Kind) (n : ℕ) (m : Fin k → ℕ) :
    arrays l T n m = allTables T n (m ∘ (idx l hl).symm) := by
  have val : ∀ x : ↥(alph l), l ((idx l hl).symm x) = x := fun x => congrArg Subtype.val ((idx l hl).apply_symm_apply x)
  have num : ∀ (ω : ℕ → ℕ → ↥(alph l)) (δ : ℕ → ℂ) (s : Fin k), {e : Fin n × Fin n | e.1 < e.2 ∧ tab T n ω δ e.1 e.2 = l s}.ncard =
      cnt n ω (idx l hl s) := by
    intro ω δ s
    unfold cnt
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (f := fun e : Fin n × Fin n => (e.1.1, e.2.1)) _
      (fun x y h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))]
    congr 1
    ext ⟨i, j⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, coe_filter, mem_prs]
    constructor
    · rintro ⟨⟨i', j'⟩, ⟨h1, h2⟩, h3⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      refine ⟨⟨h1, j'.2⟩, Subtype.ext ?_⟩
      have h1' : i' < j' := h1
      simp only [mat, of_apply, h1', ite_true] at h2
      exact h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨(⟨i, by omega⟩, ⟨j, h2⟩), ⟨h1, ?_⟩, rfl⟩
      simp only [mat, of_apply, Fin.lt_def, h1, ite_true, h3]; rfl
  ext A
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    let ω : ℕ → ℕ → ↥(alph l) := fun i j => if h : i < j ∧ j < n then
      ⟨A ⟨i, by omega⟩ ⟨j, h.2⟩, by obtain ⟨s, hs⟩ := h2 ⟨i, by omega⟩ ⟨j, h.2⟩ h.1; rw [← hs]; exact mem_image_of_mem _ (mem_univ _)⟩
      else idx l hl ⟨0, by omega⟩
    let δ : ℕ → ℂ := fun i => if h : i < n then A ⟨i, h⟩ ⟨i, h⟩ else 0
    have e : A = tab T n ω δ := by
      ext i j
      simp only [mat, of_apply]
      rcases lt_trichotomy i j with h | h | h
      · have h' : i.1 < j.1 ∧ j.1 < n := ⟨h, j.2⟩
        simp only [h, ite_true, ω, h', and_self, dite_true, Fin.eta]
      · subst h; simp only [lt_irrefl, ite_false, δ, i.2, dite_true, Fin.eta]
      · have h' : j.1 < i.1 ∧ i.1 < n := ⟨h, i.2⟩
        simp only [h, h.not_gt, ite_true, ite_false, ω, h', and_self, dite_true, Fin.eta]
        have := congrFun (congrFun h1 j) i
        simpa using this
    refine ⟨ω, δ, fun i hi => ?_, fun x => ?_, e⟩
    · simp only [δ, hi, dite_true]; exact h3 _
    · rw [Function.comp_apply, ← h4, e, num, Equiv.apply_symm_apply]
  · rintro ⟨ω, δ, h1, h2, rfl⟩
    refine ⟨tab_transpose T n ω δ h1, fun i j h => ?_, fun i => ?_, fun s => ?_⟩
    · simp only [mat, of_apply, h, ite_true]; exact ⟨_, val _⟩
    · simp only [mat, of_apply, lt_irrefl, ite_false]; exact h1 i i.2
    · rw [num, h2, Function.comp_apply, Equiv.symm_apply_apply]

theorem omega_absorb {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) : (n:ℝ)^((19:ℝ)/10) ≤ 45*((n:ℝ)^2*omega t) := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tn : (t:ℝ) ≤ n := by exact_mod_cast htn
  have n0 : (0:ℝ) < n := by linarith
  have h1 := SymmCount.inv_le_omega (by linarith : (0:ℝ) ≤ t)
  have h3 := SymmCount.one_le_scaleT (by linarith : (0:ℝ) ≤ t)
  have h4 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have h5 : scaleT t ≤ 45*(n:ℝ)^((1:ℝ)/10) := by
    have l2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have a1 := Real.log_le_rpow_div (x := t+2) (ε := 1/10) (by linarith) (by norm_num)
    have a2 : ((t:ℝ)+2)^((1:ℝ)/10) ≤ 3*(n:ℝ)^((1:ℝ)/10) := by
      calc ((t:ℝ)+2)^((1:ℝ)/10) ≤ (3*n)^((1:ℝ)/10) := by gcongr; linarith
        _ = (3:ℝ)^((1:ℝ)/10) * (n:ℝ)^((1:ℝ)/10) := Real.mul_rpow (by norm_num) n0.le
        _ ≤ (3:ℝ)^(1:ℝ) * (n:ℝ)^((1:ℝ)/10) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_one]
    unfold SymmCount.scaleT Real.logb
    rw [div_le_iff₀ (by linarith)]
    have p0 : 0 < (n:ℝ)^((1:ℝ)/10) := by positivity
    calc Real.log (t+2) ≤ 30*(n:ℝ)^((1:ℝ)/10) := by refine a1.trans ?_; rw [div_le_iff₀ (by norm_num)]; linarith
      _ ≤ _ := by nlinarith
  have h6 : 1 ≤ omega t * (45*(n:ℝ)^((1:ℝ)/10)) := h4.trans (by gcongr)
  have h7 : (n:ℝ)^((19:ℝ)/10) * (n:ℝ)^((1:ℝ)/10) = (n:ℝ)^2 := by
    rw [← Real.rpow_add n0]; norm_num
  calc (n:ℝ)^((19:ℝ)/10) = (n:ℝ)^((19:ℝ)/10) * 1 := (mul_one _).symm
    _ ≤ (n:ℝ)^((19:ℝ)/10) * (omega t * (45*(n:ℝ)^((1:ℝ)/10))) := by gcongr
    _ = 45*((n:ℝ)^((19:ℝ)/10) * (n:ℝ)^((1:ℝ)/10)*omega t) := by ring
    _ = _ := by rw [h7]

theorem ground (hk : 2 ≤ k) (l : Fin k → ℂ) (hl : Function.Injective l) (T : Kind)
    (hh : T = .hollow → ∃ z : Fin k → ℤ, ∑ i, z i = 1 ∧ ∑ i, (z i : ℂ) * l i = 0) (ha : T = .alternating → ∃ i, l i = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ Ground (alph l) T C := by
  have hL : 2 ≤ (alph l).card := by rw [card_image_of_injective _ hl, card_univ, Fintype.card_fin]; exact hk
  cases T with
  | free => exact ⟨1, zero_le_one, ground_free hL⟩
  | alternating =>
    obtain ⟨i, hi⟩ := ha rfl
    exact ⟨1, zero_le_one, ground_zero (by rw [← hi]; exact mem_image_of_mem _ (mem_univ _)) _⟩
  | hollow =>
    obtain ⟨z, z1, z0⟩ := hh rfl
    obtain ⟨C, hC⟩ := SymmLaws.small_group l z hl z1 z0
    refine ⟨C+1, by positivity, fun b hb => ?_⟩
    obtain ⟨g, hg⟩ := hC b
    refine ⟨fun i j => if h : i < b ∧ j < b then idx l hl (g (⟨i, h.1⟩, ⟨j, h.2⟩)) else idx l hl ⟨0, by omega⟩, fun _ => 0, fun _ _ => rfl, ?_⟩
    have e : tab .hollow b (fun i j => if h : i < b ∧ j < b then idx l hl (g (⟨i, h.1⟩, ⟨j, h.2⟩)) else idx l hl ⟨0, by omega⟩) (fun _ => 0) =
        SymmLaws.matrixOf l .hollow g := by
      ext i j
      simp only [mat, SymmLaws.matrixOf, of_apply, i.2, j.2, and_self, dite_true, Fin.eta, Kind.sign, one_mul]; rfl
    rw [e]
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    have h1 : ((SymmLaws.matrixOf l .hollow g).rank:ℝ)^2 ≤ C*b := by exact_mod_cast hg
    refine le_of_sq_le_sq ?_ (by positivity)
    refine h1.trans ?_
    have h2 : ((b:ℝ)^((2:ℝ)/3))^2 = (b:ℝ)^((4:ℝ)/3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : (b:ℝ) ≤ (b:ℝ)^((4:ℝ)/3) := by
      conv_lhs => rw [← Real.rpow_one (b:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le b1 (by norm_num)
    rw [mul_pow, h2]
    have : (C:ℝ) ≤ (C+1)^2 := by have : (0:ℝ) ≤ C := Nat.cast_nonneg _
                                 nlinarith
    exact mul_le_mul this h3 (by positivity) (by positivity)

theorem ent_eq {x : Fin k → ℝ} {f : ℝ} (f0 : f ≠ 0) :
    f * ent (fun i => x i / f) = (∑ i, x i * Real.log (f / x i)) / Real.log 2 := by
  unfold SymmLaws.ent SymmLaws.lg Real.logb
  rw [mul_neg, mul_sum, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have : Real.log (f / x i) = - Real.log (x i / f) := by rw [← Real.log_inv, inv_div]
  rw [this]; field_simp

theorem withCounts_finite (l : Fin k → ℂ) (D : Finset ℂ) (ε : ℂ) (n t : ℕ) (m : Fin k → ℕ) : (SymmLaws.withCounts l D ε n t m).Finite := by
  let P : Finset ℂ := D ∪ (alph l ∪ (alph l).image fun x => ε * x)
  refine (Set.Finite.pi' (t := fun _ : Fin n => {f : Fin n → ℂ | ∀ j, f j ∈ (P : Set ℂ)}) fun _ => Set.Finite.pi' fun _ => P.finite_toSet).subset ?_
  rintro A ⟨h1, h2, h3, -, -⟩ i j
  have mem : ∀ i j, i < j → A i j ∈ alph l := fun i j h => by
    obtain ⟨s, hs⟩ := h2 i j h; rw [← hs]; exact mem_image_of_mem _ (mem_univ _)
  simp only [SetLike.mem_coe, P, mem_union]
  rcases lt_trichotomy i j with h | h | h
  · exact Or.inr (Or.inl (mem i j h))
  · subst h; exact Or.inl (h3 i)
  · refine Or.inr (Or.inr (mem_image.2 ⟨_, mem j i h, ?_⟩))
    exact (congrFun (congrFun h1 j) i).symm

set_option maxHeartbeats 1600000 in
theorem prescribed {p c : ℕ} [Fact p.Prime] (hFR : FreimanRuzsa p c) (hk : 2 ≤ k) (l : Fin k → ℂ) (hl : Function.Injective l) (T : Kind)
    (hh : T = .hollow → ∃ z : Fin k → ℤ, ∑ i, z i = 1 ∧ ∑ i, (z i : ℂ) * l i = 0) (ha : T = .alternating → ∃ i, l i = 0)
    {η : ℝ} (η0 : 0 < η) : ∃ (n₀ : ℕ) (K : ℝ), ∀ (n t : ℕ) (m : Fin k → ℕ) (ex : Bool), n₀ ≤ n → η*n ≤ t → t ≤ n →
      ∑ s, m s = n.choose 2 → (∀ s, η * (n.choose 2 : ℕ) ≤ m s) → (T = .alternating → ex = true → Even t) →
      IsLeast (levels (fun i => (m i : ℝ)) (free n t)) (cut (fun i => (m i : ℝ)) (free n t)) ∧
      0 < {A ∈ arrays l T n m | if ex then A.rank = t else A.rank ≤ t}.ncard ∧
      free n t * ent (fun i => min (m i : ℝ) (cut (fun i => (m i : ℝ)) (free n t)) / free n t) - K*(n:ℝ)^((19:ℝ)/10) ≤
        Real.logb 2 {A ∈ arrays l T n m | if ex then A.rank = t else A.rank ≤ t}.ncard ∧
      Real.logb 2 {A ∈ arrays l T n m | if ex then A.rank = t else A.rank ≤ t}.ncard ≤
        free n t * ent (fun i => min (m i : ℝ) (cut (fun i => (m i : ℝ)) (free n t)) / free n t) + K*((n:ℝ)^2*omega t) ∧
      |-Real.logb 2 ({A ∈ arrays l T n m | if ex then A.rank = t else A.rank ≤ t}.ncard / (arrays l T n m).ncard) -
        ((n.choose 2 : ℕ) * ent (fun i => (m i : ℝ) / (n.choose 2 : ℕ)) -
          free n t * ent (fun i => min (m i : ℝ) (cut (fun i => (m i : ℝ)) (free n t)) / free n t))| ≤ K*((n:ℝ)^2*omega t) := by
  have hL : 2 ≤ (alph l).card := by rw [card_image_of_injective _ hl, card_univ, Fintype.card_fin]; exact hk
  obtain ⟨C, hC, hG⟩ := ground hk l hl T hh ha
  obtain ⟨n₀, K₁, K10, low⟩ := lower hL T (fun h => by obtain ⟨i, hi⟩ := ha h; rw [← hi]; exact mem_image_of_mem _ (mem_univ _)) hC hG
    (lt_min η0 one_pos) (min_le_right η 1)
  obtain ⟨K₂, up⟩ := SymmLaws.optimal_upper hFR l hl hk (insert 0 (alph l)) η0
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : (0:ℝ) ≤ (alph l).card := Nat.cast_nonneg _
  set K₃ := (4*((alph l).card:ℝ) + (alph l).card)/Real.log 2 with hK3
  have K30 : 0 ≤ K₃ := by positivity
  refine ⟨max n₀ (max 3 ⌈3/η⌉₊), K₁/Real.log 2*45 + K₁/Real.log 2 + max K₂ 0 + 45*K₃, fun n t m ex h1 h2 h3 h4 h5 h6 => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans h1
  have hn3 : 3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have hnη : 3/η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans h1))
  have t3 : 3 ≤ t := by
    rw [div_le_iff₀ η0] at hnη
    have : (3:ℝ) ≤ t := by linarith
    exact_mod_cast this
  have M0 : (0:ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have f0 : 0 < free n t := by
    refine lt_min M0 (lt_of_lt_of_le ?_ (le_max_left _ _))
    have : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have sm : ∑ s, (m s : ℝ) = (n.choose 2 : ℕ) := by exact_mod_cast h4
  have ll := SymmLaws.cut_least (m := fun i => (m i : ℝ)) (fun i => Nat.cast_nonneg _) f0.le (by rw [sm]; exact min_le_left _ _)
  refine ⟨ll, ?_⟩
  set lam := cut (fun i => (m i : ℝ)) (free n t) with hlam
  set f := free n t with hf
  have mp : ∀ s, 0 < m s := fun s => by
    have : (0:ℝ) < m s := lt_of_lt_of_le (by positivity) (h5 s)
    exact_mod_cast this
  let e := idx l hl
  let m' : ↥(alph l) → ℕ := m ∘ e.symm
  have trans : ∀ F : ℕ → ℝ, ∑ x, F (m' x) = ∑ s, F (m s) := fun F => Equiv.sum_comp e.symm fun s => F (m s)
  have hm' : ∑ x, m' x = n.choose 2 := by rw [← h4]; exact Equiv.sum_comp e.symm m
  -- lower half
  obtain ⟨T₀, hT0, hTe, hTex⟩ : ∃ T₀, (T₀ = t ∨ T₀ + 1 = t) ∧ (T = .alternating → Even T₀) ∧ (ex = true → T₀ = t) := by
    by_cases h : T = .alternating ∧ ¬ Even t
    · have o := Nat.not_even_iff_odd.1 h.2
      obtain ⟨r, hr⟩ := o
      exact ⟨2*r, Or.inr hr.symm, fun _ => even_two_mul r, fun h' => absurd (h6 h.1 h') h.2⟩
    · push Not at h; exact ⟨t, Or.inl rfl, h, fun _ => rfl⟩
  obtain ⟨g1, g2⟩ := low n t T₀ m' f lam hn0 (le_trans (by gcongr; exact min_le_left _ _) h2) h3 hT0 hTe hm'
    (fun x => le_trans (by gcongr; exact min_le_left _ _) (h5 _)) rfl (by rw [trans fun a => min (a:ℝ) lam]; exact ll.1.2)
  rw [trans fun a => min (a:ℝ) lam * Real.log (f / min (a:ℝ) lam)] at g2
  have eqA : arrays l T n m = allTables T n m' := arrays_eq hk l hl T n m
  have finA : (arrays l T n m).Finite := by rw [eqA]; exact allTables_finite T n m'
  set S := {A ∈ arrays l T n m | if ex then A.rank = t else A.rank ≤ t} with hS
  have SA : S ⊆ arrays l T n m := fun A hA => hA.1
  have sub : exactly T n m' T₀ ⊆ S := by
    rintro A ⟨ω, δ, a1, a2, a3, a4⟩
    refine ⟨by rw [eqA]; exact ⟨ω, δ, a1, a2, a3⟩, ?_⟩
    cases ex with
    | true => simp only [ite_true]; rw [a4]; exact hTex rfl
    | false => simp only [Bool.false_eq_true, ite_false]; omega
  have card1 := Set.ncard_le_ncard sub (finA.subset SA)
  have S0 : 0 < S.ncard := g1.trans_le card1
  have E := ent_eq (x := fun i => min (m i : ℝ) lam) f0.ne'
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have nω : 0 ≤ (n:ℝ)^2*omega t := by positivity
  have ab := omega_absorb (n := n) (t := t) (by omega) h3
  have n19 : 0 ≤ (n:ℝ)^((19:ℝ)/10) := by positivity
  have KM : 0 ≤ max K₂ 0 := le_max_right _ _
  set E₀ := f * ent (fun i => min (m i : ℝ) lam / f) with hE0
  have L1 : E₀ - K₁/Real.log 2*(n:ℝ)^((19:ℝ)/10) ≤ Real.logb 2 S.ncard := by
    have : Real.log (exactly T n m' T₀).ncard ≤ Real.log S.ncard := Real.log_le_log (by exact_mod_cast g1) (by exact_mod_cast card1)
    rw [E]; unfold Real.logb
    rw [div_mul_eq_mul_div, ← sub_div]
    gcongr; exact g2.trans this
  -- upper half
  have L2 : Real.logb 2 S.ncard ≤ E₀ + max K₂ 0*((n:ℝ)^2*omega t) := by
    have a1 := up n t m T.sign (by cases T <;> simp [Kind.sign]) (by omega) h3 h4 h5
    have a2 : S ⊆ SymmLaws.withCounts l (insert 0 (alph l)) T.sign n t m := by
      rintro A ⟨⟨b1, b2, b3, b4⟩, b5⟩
      refine ⟨b1, b2, fun i => ?_, b4, ?_⟩
      · have := b3 i
        cases T
        · exact mem_insert_of_mem this
        · exact mem_insert.2 (Or.inl this)
        · exact mem_insert.2 (Or.inl this)
      · cases ex with
        | true => simp only [ite_true] at b5; exact b5.le
        | false => simpa only [Bool.false_eq_true, ite_false] using b5
    have a3 : (S.ncard:ℝ) ≤ _ := le_trans (by exact_mod_cast Set.ncard_le_ncard a2 (withCounts_finite _ _ _ _ _ _)) a1
    have a4 := Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast S0) a3
    rw [Real.logb_rpow two_pos (by norm_num)] at a4
    refine a4.trans (add_le_add le_rfl ?_)
    have tn : (t:ℝ) ≤ n := by exact_mod_cast h3
    calc K₂*((n:ℝ)*t*omega t) ≤ max K₂ 0*((n:ℝ)*t*omega t) := by gcongr; exact le_max_left _ _
      _ ≤ max K₂ 0*((n:ℝ)^2*omega t) := by rw [sq]; gcongr
  -- all arrays
  obtain ⟨a0, a1⟩ := total_log hL T (by omega : 2 ≤ n) m' hm' (fun x => mp _)
  rw [← eqA] at a0 a1
  rw [trans fun a => (a:ℝ) * Real.log ((n.choose 2 : ℕ) / a)] at a1
  have E' := ent_eq (x := fun i => (m i : ℝ)) M0.ne'
  have L3 : |Real.logb 2 (arrays l T n m).ncard - (n.choose 2 : ℕ) * ent (fun i => (m i : ℝ) / (n.choose 2 : ℕ))| ≤ K₃*n := by
    rw [E']; unfold Real.logb
    rw [← sub_div, abs_div, abs_of_pos l2, hK3, div_mul_eq_mul_div]
    gcongr
  have K1l : 0 ≤ K₁/Real.log 2 := by positivity
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have nn : (n:ℝ) ≤ (n:ℝ)^((19:ℝ)/10) := by
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have c1 : K₁/Real.log 2*(n:ℝ)^((19:ℝ)/10) ≤ K₁/Real.log 2*45*((n:ℝ)^2*omega t) := by
    calc _ ≤ K₁/Real.log 2*(45*((n:ℝ)^2*omega t)) := by gcongr
      _ = _ := by ring
  have c3 : K₃*n ≤ 45*K₃*((n:ℝ)^2*omega t) := by
    calc K₃*n ≤ K₃*(45*((n:ℝ)^2*omega t)) := by gcongr; exact nn.trans ab
      _ = _ := by ring
  have z1 : 0 ≤ K₁/Real.log 2*((n:ℝ)^2*omega t) := by positivity
  have z2 : 0 ≤ max K₂ 0*((n:ℝ)^2*omega t) := by positivity
  have z3 : 0 ≤ K₃*((n:ℝ)^2*omega t) := by positivity
  have z4 : 0 ≤ K₁/Real.log 2*45*((n:ℝ)^2*omega t) := by positivity
  refine ⟨S0, ?_, ?_, ?_⟩
  · have : 0 ≤ (K₁/Real.log 2*45 + max K₂ 0 + 45*K₃)*(n:ℝ)^((19:ℝ)/10) := by positivity
    nlinarith
  · linarith
  · rw [Real.logb_div (by exact_mod_cast S0.ne') (by exact_mod_cast a0.ne')]
    obtain ⟨d1, d2⟩ := abs_le.1 L3
    rw [abs_le]
    constructor <;> linarith

end FiniteMath.SymmTypes
