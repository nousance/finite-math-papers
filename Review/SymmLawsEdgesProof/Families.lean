module

public import Review.SymmLawsEdgesProof.Build
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The two families of graphs -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {a b h : ℕ}

abbrev Pairs (a : ℕ) : Type := {p : Fin a × Fin a // p.1 < p.2}

theorem sym_sum (f : Fin a → Fin a → ℕ) (hs : ∀ i j, f i j = f j i) (h0 : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ p : Pairs a, f p.1.1 p.1.2 := by
  have h1 : ∀ p : Fin a × Fin a, f p.1 p.2 = (if p.1 < p.2 then f p.1 p.2 else 0) + if p.2 < p.1 then f p.1 p.2 else 0 := by
    rintro ⟨i, j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h0]
    · simp [h, h.not_gt]
  have h2 : ∑ p : Fin a × Fin a, (if p.2 < p.1 then f p.1 p.2 else 0) = ∑ p : Fin a × Fin a, if p.1 < p.2 then f p.1 p.2 else 0 := by
    rw [← (Equiv.prodComm (Fin a) (Fin a)).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hs]
    congr
  have h3 : ∑ p : Pairs a, f p.1.1 p.1.2 = ∑ p : Fin a × Fin a, if p.1 < p.2 then f p.1 p.2 else 0 := by
    rw [← sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun p : Fin a × Fin a => f p.1 p.2).symm
  rw [← Fintype.sum_prod_type', sum_congr rfl fun p _ => h1 p, sum_add_distrib, h2, h3]
  ring

theorem card_pairs (a : ℕ) : Fintype.card (Pairs a) = a.choose 2 := by
  have h1 := sym_sum (a := a) (fun i j => if i = j then 0 else 1) (fun i j => by simp [eq_comm]) (by simp)
  have h2 : ∑ p : Pairs a, (if p.1.1 = p.1.2 then 0 else 1) = Fintype.card (Pairs a) := by
    rw [sum_congr rfl fun p _ => ite_eq_right p.2.ne]; simp
  have h3 : ∀ i : Fin a, ∑ j, (if i = j then 0 else 1) = a - 1 := by
    intro i
    have : ∑ j, (if i = j then 0 else 1) = (univ.erase i).card := by
      simp [Finset.sum_ite, Finset.filter_ne]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [h2, sum_congr rfl fun i _ => h3 i] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [Nat.choose_two_right, h1]; omega

/-- Symmetric table with given bits above the diagonal. -/
def tab (x : Pairs a → Bool) (i j : Fin a) : Bool :=
  if h : i < j then x ⟨(i, j), h⟩ else if h : j < i then x ⟨(j, i), h⟩ else false

theorem tab_pair (x : Pairs a → Bool) (p : Pairs a) : tab x p.1.1 p.1.2 = x p := by
  unfold tab; rw [dite_eq_left p.2]

theorem tab_symm (x : Pairs a → Bool) (i j : Fin a) : tab x i j = tab x j i := by
  unfold tab
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; rfl
  · simp [h, h.not_gt]

theorem tab_self (x : Pairs a → Bool) (i : Fin a) : tab x i i = false := by simp [tab]

theorem tab_sum (x : Pairs a → Bool) : ∑ i, ∑ j, (if tab x i j = true then 1 else 0) = 2 * ones x := by
  rw [sym_sum (fun i j => if tab x i j = true then 1 else 0) (fun i j => by rw [tab_symm]) (fun i => by rw [tab_self]; simp)]
  unfold ones
  congr 1; exact sum_congr rfl fun p _ => by rw [tab_pair]

/-- The number of edges of the complete multipartite graph with colouring `c`. -/
def partite (c : Fin b → Fin h) : ℕ :=
  (univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ c p.1 ≠ c p.2).card

theorem partite_sum (c : Fin b → Fin h) : ∑ i, ∑ j, (if decide (c i ≠ c j) = true then 1 else 0) = 2 * partite c := by
  simp only [bit_nat]
  rw [sym_sum (fun i j => (decide (c i ≠ c j)).toNat) (fun i j => by simp only [ne_comm]) (by simp)]
  unfold partite
  congr 1
  have e : ∀ p : Fin b × Fin b, (if p.1 < p.2 ∧ c p.1 ≠ c p.2 then 1 else 0) =
      if p.1 < p.2 then (decide (c p.1 ≠ c p.2)).toNat else 0 := by
    intro p; by_cases h1 : p.1 < p.2 <;> by_cases h2 : c p.1 = c p.2 <;> simp [h1, h2]
  rw [card_filter, sum_congr rfl fun p _ => e p, ← sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun p : Fin b × Fin b => (decide (c p.1 ≠ c p.2)).toNat).symm

theorem core_sum (A : Fin a → Fin a → Bool) (Y : Fin a → Fin b → Bool) (c : Fin b → Fin h) :
    ∑ i, ∑ j, (if core A Y c i j = true then 1 else 0) =
      ∑ i, ∑ j, (if A i j = true then 1 else 0) + 2 * (∑ i, ∑ j, if Y i j = true then 1 else 0) + 2 * partite c := by
  rw [← partite_sum]
  simp only [bit_nat]
  simp only [Fintype.sum_sum_type, core, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin b)))]
  ring

theorem core_symm {A : Fin a → Fin a → Bool} (hA : ∀ i j, A i j = A j i) (Y : Fin a → Fin b → Bool)
    (c : Fin b → Fin h) (i j) : core A Y c i j = core A Y c j i := by
  rcases i with i | i <;> rcases j with j | j <;> simp [core, eq_comm]
  exact hA i j

theorem core_self {A : Fin a → Fin a → Bool} (hA : ∀ i, A i i = false) (Y : Fin a → Fin b → Bool)
    (c : Fin b → Fin h) (i) : core A Y c i i = false := by
  rcases i with i | i <;> simp [core, hA]

theorem det_ne {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : ∀ v, M.mulVec v = 0 → v = 0) : M.det ≠ 0 := by
  intro h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact v0 (hM v hv)

/-- The complete graph on the active vertices is a witness. -/
theorem complete_witness (ha : 2 ≤ a) (hh : 2 ≤ h) (s : Fin a → Bool) :
    (real (tab fun _ : Pairs a => true) - Matrix.of fun i j => (h/(h-1) : ℝ) * ((if s i = true then 1 else 0) * (if s j = true then 1 else 0))).det ≠ 0 := by
  apply det_ne
  intro v hv
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have a2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  set l : ℝ := h/(h-1) with hl
  have l1 : 1 < l := by rw [hl, lt_div_iff₀ (by linarith)]; linarith
  set σ : Fin a → ℝ := fun i => if s i = true then 1 else 0 with hσ
  set S := ∑ j, v j with hS
  set U := ∑ j, σ j * v j with hU
  have r : ∀ i, S - v i - l * σ i * U = 0 := by
    intro i
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, sum_sub_distrib, Pi.zero_apply, of_apply] at this
    have e1 : ∑ j, real (tab fun _ : Pairs a => true) i j * v j = S - v i := by
      rw [← ne_sum i v]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      simp only [real, of_apply, tab]
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    have e2 : ∑ j, l * (σ i * σ j) * v j = l * σ i * U := by
      rw [hU, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e1] at this
    rw [← e2]; exact this
  set k := (univ.filter fun i => s i = true).card with hk
  have ks : ∑ i, σ i = k := by simp [hσ, hk]
  have ka : k ≤ a := by simpa using card_le_univ (univ.filter fun i => s i = true)
  have t1 : (a-1)*S = l*k*U := by
    have := Finset.sum_eq_zero (s := (univ : Finset (Fin a))) fun i _ => r i
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ks] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have t2 : k*S = (1+l*k)*U := by
    have h3 : ∀ i, σ i * S - σ i * v i - l * σ i * U = 0 := by
      intro i
      have := r i
      by_cases hi : s i = true
      · simp only [hσ, hi, ite_true] at this ⊢; linarith
      · simp only [hσ, hi]; simp
    have := Finset.sum_eq_zero (s := (univ : Finset (Fin a))) fun i _ => h3 i
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ks] at this
    linarith
  have key : ((a-1) + l*k*(a-1-k)) * U = 0 := by linear_combination (k:ℝ)*t1 - ((a:ℝ)-1)*t2
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have U0 : U = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exfalso
      rcases Nat.lt_or_ge k a with hka | hka
      · have : (k:ℝ) + 1 ≤ a := by exact_mod_cast hka
        have : 0 ≤ l*k*(a-1-k) := mul_nonneg (by positivity) (by linarith)
        linarith
      · have : (k:ℝ) = a := by exact_mod_cast le_antisymm ka hka
        rw [this] at h
        nlinarith
    · exact h
  have S0 : S = 0 := by
    rw [U0, mul_zero] at t1
    rcases mul_eq_zero.1 t1 with h | h
    · linarith
    · exact h
  funext i
  have := r i
  rw [S0, U0] at this
  simp only [Pi.zero_apply]; linarith

theorem internal (ha : 3 ≤ a) (hh : 2 ≤ h) (c : Fin b → Fin h) (hc : Function.Surjective c) (s : Fin a → Bool)
    {n m y : ℕ} (hn : n = a + b + 2) (hm : m = partite c + b * ones s + 1 + a + y) :
    (a.choose 2 + (a + b) - 2*a).choose y ≤ count n m (a + h + 2) true := by
  let C : (Pairs a → Bool) → Fin a ⊕ Fin b → Fin a ⊕ Fin b → Bool := fun x => core (tab x) (fun i _ => s i) c
  obtain ⟨R0, _, _, hR0, hrep⟩ := FiniteMath.Verification.SymmetricRepair.repair_det (ι := Pairs a) (B := fun _ => Bool)
    (I := Fin a) (K := ℝ)
    (fun x => real (tab x) - Matrix.of fun i j => (h/(h-1) : ℝ) * ((if s i = true then 1 else 0) * (if s j = true then 1 else 0)))
    (fun i j => by
      by_cases h1 : i < j
      · refine ⟨{⟨(i, j), h1⟩}, by simp, fun x y hxy => ?_⟩
        have : tab x i j = tab y i j := by simp only [tab, h1, dite_true]; exact hxy _ (by simp)
        simp [real, this]
      by_cases h2 : j < i
      · refine ⟨{⟨(j, i), h2⟩}, by simp, fun x y hxy => ?_⟩
        have : tab x i j = tab y i j := by simp only [tab, h1, h2, dite_true, dite_false]; exact hxy _ (by simp)
        simp [real, this]
      · refine ⟨∅, by simp, fun x y _ => ?_⟩
        have : tab x i j = tab y i j := by simp only [tab, h1, h2, dite_false]
        simp [real, this])
    (fun _ => true) (complete_witness (by omega) hh s)
  rw [Fintype.card_fin] at hR0
  have ca : a ≤ Fintype.card (Pairs a) := by
    rw [card_pairs, Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨R, hRR, hR⟩ := exists_superset_card_eq hR0 ca
  have := family_count (n := n) (m := m) (r := a+h) (y := y) (z := partite c + b * ones s) (by simp [hn]) C
    (fun x => core_symm (tab_symm x) _ c) (fun x => core_self (tab_self x) _ c)
    (fun x x' hx => funext fun p => by
      rw [← tab_pair x, ← tab_pair x']; exact congrFun (congrFun hx (.inl p.1.1)) (.inl p.1.2))
    (fun x => by
      rw [core_sum, tab_sum]
      have : ∑ i, ∑ _j : Fin b, (if s i = true then 1 else 0) = b * ones s := by
        simp only [ones, bit_nat]; simp [mul_sum]
      rw [this]; ring)
    R (by simp [hR]) (fun x => by
      obtain ⟨x', h1, -, h2⟩ := hrep x
      exact ⟨x', fun f hf => h1 f fun h => hf (hRR h), rank_internal hh _ s hc h2⟩) (by rw [hR]; exact hm)
  rw [hR, card_pairs] at this
  simpa using this

theorem incident (hh : 2 ≤ h) (hb : a + h ≤ b) (c : Fin b → Fin h) (hc : Function.Surjective c)
    {n m y : ℕ} (hn : n = a + b + 2) (hm : m = partite c + 1 + a + y) :
    (a.choose 2 + a*b + (a + b) - 2*a).choose y ≤ count n m (2*a + h + 2) true := by
  obtain ⟨ρ, hρ⟩ := hc.hasRightInverse
  have ρi : Function.Injective ρ := hρ.injective
  obtain ⟨e⟩ : Nonempty (Fin a ↪ {j : Fin b // j ∉ univ.image ρ}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injective _ ρi]; simp; omega)
  have eρ : ∀ k q, (e k).1 ≠ ρ q := fun k q h => (e k).2 (by rw [h]; exact mem_image_of_mem _ (mem_univ _))
  let C : (Pairs a ⊕ (Fin a × Fin b) → Bool) → Fin a ⊕ Fin b → Fin a ⊕ Fin b → Bool :=
    fun x => core (tab fun p => x (.inl p)) (fun i j => x (.inr (i, j))) c
  let f : Fin a → Pairs a ⊕ (Fin a × Fin b) := fun i => .inr (i, (e i).1)
  have fi : Function.Injective f := fun i j h => by simp only [f, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1
  have hR : (univ.image f).card = a := by rw [card_image_of_injective _ fi]; simp
  have := family_count (n := n) (m := m) (r := 2*a+h) (y := y) (z := partite c) (by simp [hn]) C
    (fun x => core_symm (tab_symm _) _ c) (fun x => core_self (tab_self _) _ c)
    (fun x x' hx => funext fun p => by
      rcases p with p | ⟨i, j⟩
      · rw [← tab_pair (fun p => x (.inl p)), ← tab_pair fun p => x' (.inl p)]
        exact congrFun (congrFun hx (.inl p.1.1)) (.inl p.1.2)
      · exact congrFun (congrFun hx (.inl i)) (.inr j))
    (fun x => by
      rw [core_sum, tab_sum]
      have : ones x = ones (fun p => x (.inl p)) + ∑ i, ∑ j, if x (.inr (i, j)) = true then 1 else 0 := by
        unfold ones; rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      rw [this]; ring)
    (univ.image f) (by rw [hR]; simp) (fun x => by
      obtain ⟨ε, hε⟩ := diagonal_choice (Matrix.of fun i k : Fin a =>
        (if i = k then (0:ℝ) else if x (.inr (i, (e k).1)) = true then 1 else 0) - if x (.inr (i, ρ (c (e k).1))) = true then 1 else 0)
      let x' : Pairs a ⊕ (Fin a × Fin b) → Bool := fun p => if hp : ∃ i, f i = p then ε hp.choose else x p
      have x1 : ∀ i, x' (f i) = ε i := by
        intro i
        have hp : ∃ j, f j = f i := ⟨i, rfl⟩
        simp only [x', hp, dite_true]
        rw [fi hp.choose_spec]
      have x2 : ∀ p, (∀ i, f i ≠ p) → x' p = x p := by
        intro p hp
        simp only [x', not_exists.2 hp, dite_false]
      refine ⟨x', fun p hp => x2 p fun i hi => hp (mem_image.2 ⟨i, mem_univ _, hi⟩), ?_⟩
      refine rank_incident hh _ _ hρ (fun k => (e k).1) ?_
      convert hε using 2
      ext i k
      simp only [real, of_apply, Matrix.add_apply, diagonal_apply]
      have h1 : x' (.inr (i, ρ (c (e k).1))) = x (.inr (i, ρ (c (e k).1))) := x2 _ fun j hj => by
        simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hj; exact eρ _ _ hj.2
      have h1' : (if x' (.inr (i, ρ (c (e k).1))) = true then (1:ℝ) else 0) =
          if x (.inr (i, ρ (c (e k).1))) = true then 1 else 0 := if_congr (by rw [h1]) rfl rfl
      refine (congrArg₂ (· - ·) rfl h1').trans ?_
      by_cases hik : i = k
      · subst hik
        have : (if x' (.inr (i, (e i).1)) = true then (1:ℝ) else 0) = if ε i = true then 1 else 0 :=
          if_congr (by rw [← x1 i]) rfl rfl
        refine (congrArg₂ (· - ·) this rfl).trans ?_
        simp only [ite_true]; ring
      · have h2 : x' (.inr (i, (e k).1)) = x (.inr (i, (e k).1)) := x2 _ fun j hj => by
          simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hj
          exact hik (by rw [← hj.1]; exact e.injective (Subtype.ext hj.2))
        have h2' : (if x' (.inr (i, (e k).1)) = true then (1:ℝ) else 0) =
            if x (.inr (i, (e k).1)) = true then 1 else 0 := if_congr (by rw [h2]) rfl rfl
        refine (congrArg₂ (· - ·) h2' rfl).trans ?_
        simp only [hik, ite_false]; ring) (by rw [hR]; exact hm)
  rw [hR] at this
  simpa [card_pairs] using this

end FiniteMath.SymmLaws
