module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

/-! # Single blocks of zero and equal rows -/

noncomputable section
namespace FiniteMath.SingleBlock

open Finset
open scoped Classical

variable {n k : ℕ}

/-- A pattern: the equal block J and the zero lines Z. -/
abbrev Pat (n : ℕ) := Finset (Fin n) × Finset (Fin n)

/-- The columns allowed by a pattern on the rows. -/
def Sol (p : Pat n) : Finset (Fin n → Bool) :=
  univ.filter fun c => (∀ i ∈ p.2, c i = false) ∧ ∀ i ∈ p.1, ∀ i' ∈ p.1, c i = c i'

theorem mem_sol {p : Pat n} {c : Fin n → Bool} :
    c ∈ Sol p ↔ (∀ i ∈ p.2, c i = false) ∧ ∀ i ∈ p.1, ∀ i' ∈ p.1, c i = c i' := by simp [Sol]

/-- Either k zero lines, or k+1 lines of which at least two are equal and the others zero. -/
def Valid (k : ℕ) (p : Pat n) : Prop :=
  Disjoint p.1 p.2 ∧ ((p.1 = ∅ ∧ p.2.card = k) ∨ (2 ≤ p.1.card ∧ p.1.card + p.2.card = k + 1))

def pats (n k : ℕ) : Finset (Pat n) := univ.filter (Valid k)

/-- Solutions of a retraction of the coordinates. -/
theorem card_retract (e : Fin n → Option (Fin n)) (he : ∀ i f, e i = some f → e f = some f) :
    (univ.filter fun c : Fin n → Bool => ∀ i, c i = (e i).elim false c).card =
      2 ^ (univ.filter fun i => e i = some i).card := by
  let F := univ.filter fun i => e i = some i
  let Φ (g : F → Bool) : Fin n → Bool := fun i =>
    (e i).elim false fun f => if h : f ∈ F then g ⟨f, h⟩ else false
  have hF (i f : Fin n) (h : e i = some f) : f ∈ F := mem_filter.mpr ⟨mem_univ _, he i f h⟩
  have hΦ (g : F → Bool) (i : F) : Φ g i = g i := by
    have := (mem_filter.mp i.2).2
    simp [Φ, this]
  have hinj : Function.Injective Φ := fun g g' h => funext fun i => by
    rw [← hΦ g i, ← hΦ g' i, h]
  have himg : (univ.filter fun c : Fin n → Bool => ∀ i, c i = (e i).elim false c) =
      univ.image Φ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨fun i => c i, funext fun i => ?_⟩
      rw [h i]
      cases hi : e i with
      | none => simp [Φ, hi]
      | some f => simp [Φ, hi, hF i f hi]
    · rintro ⟨g, rfl⟩ i
      cases hi : e i with
      | none => simp [Φ, hi]
      | some f => simp [Φ, hi, he i f hi]
  rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

theorem card_sol {p : Pat n} (hp : Valid k p) : (Sol p).card = 2 ^ (n - k) := by
  obtain ⟨hdis, ⟨hJ, hZ⟩ | ⟨hJ, hZ⟩⟩ := hp
  · let e (i : Fin n) : Option (Fin n) := if i ∈ p.2 then none else some i
    have h₁ : Sol p = univ.filter fun c : Fin n → Bool => ∀ i, c i = (e i).elim false c := by
      ext c
      simp only [mem_sol, hJ, notMem_empty, false_imp_iff, implies_true, and_true, mem_filter,
        mem_univ, true_and]
      refine forall_congr' fun i => ?_
      by_cases h : i ∈ p.2 <;> simp [e, h]
    rw [h₁, card_retract e (by intro i f h; by_cases hi : i ∈ p.2 <;> simp_all [e])]
    congr 1
    have h₂ : (univ.filter fun i => e i = some i) = p.2ᶜ := by
      ext i; by_cases h : i ∈ p.2 <;> simp [e, h]
    rw [h₂, card_compl, Fintype.card_fin, hZ]
  · obtain ⟨j₀, hj₀⟩ : p.1.Nonempty := card_pos.mp (by omega)
    have hj₀Z : j₀ ∉ p.2 := disjoint_left.mp hdis hj₀
    let e (i : Fin n) : Option (Fin n) :=
      if i ∈ p.2 then none else if i ∈ p.1 then some j₀ else some i
    have h₁ : Sol p = univ.filter fun c : Fin n → Bool => ∀ i, c i = (e i).elim false c := by
      ext c
      simp only [mem_sol, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hz, hj⟩ i
        by_cases h : i ∈ p.2
        · simp [e, h, hz i h]
        · by_cases h' : i ∈ p.1
          · simpa [e, h, h'] using hj i h' j₀ hj₀
          · simp [e, h, h']
      · intro h
        have hz : ∀ i ∈ p.2, c i = false := fun i hi => by simpa [e, hi] using h i
        have hj : ∀ i ∈ p.1, c i = c j₀ := fun i hi => by
          simpa [e, disjoint_left.mp hdis hi, hi] using h i
        exact ⟨hz, fun i hi i' hi' => (hj i hi).trans (hj i' hi').symm⟩
    have he : ∀ i f, e i = some f → e f = some f := by
      intro i f h
      by_cases hi : i ∈ p.2
      · simp [e, hi] at h
      · by_cases hi' : i ∈ p.1
        · have : f = j₀ := by simpa [e, hi, hi'] using h.symm
          simp [this, e, hj₀, hj₀Z]
        · have : f = i := by simpa [e, hi, hi'] using h.symm
          simp [this, e, hi, hi']
    rw [h₁, card_retract e he]
    congr 1
    have h₂ : (univ.filter fun i => e i = some i) = (p.2 ∪ p.1.erase j₀)ᶜ := by
      ext i
      by_cases h : i ∈ p.2
      · simp [e, h]
      · by_cases h' : i ∈ p.1
        · simp [e, h, h', eq_comm]
        · simp [e, h, h']
    rw [h₂, card_compl, Fintype.card_fin, card_union_of_disjoint, card_erase_of_mem hj₀]
    · congr 1; omega
    · exact (hdis.mono_left (erase_subset _ _)).symm

/-- The zero lines are read off from the solutions. -/
theorem mem_zero_iff (p : Pat n) (hp : Disjoint p.1 p.2) (i : Fin n) :
    i ∈ p.2 ↔ ∀ c ∈ Sol p, c i = false := by
  constructor
  · exact fun h c hc => (mem_sol.mp hc).1 i h
  · intro h
    by_contra hi
    have hc : (fun i => decide (i ∉ p.2)) ∈ Sol p := by
      refine mem_sol.mpr ⟨fun j hj => by simp [hj], fun j hj j' hj' => ?_⟩
      simp [disjoint_left.mp hp hj, disjoint_left.mp hp hj']
    have := h _ hc
    simp [hi] at this

theorem mem_block_iff {p : Pat n} (hp : Valid k p) (i : Fin n) :
    i ∈ p.1 ↔ i ∉ p.2 ∧ ∃ i', i' ≠ i ∧ i' ∉ p.2 ∧ ∀ c ∈ Sol p, c i = c i' := by
  obtain ⟨hdis, hc⟩ := hp
  constructor
  · intro h
    have h2 : 2 ≤ p.1.card := by
      rcases hc with ⟨h0, _⟩ | ⟨h2, _⟩
      · rw [h0] at h; exact absurd h (notMem_empty i)
      · exact h2
    obtain ⟨i', hi', hne⟩ := exists_mem_ne (show 1 < p.1.card by omega) i
    exact ⟨disjoint_left.mp hdis h, i', hne, disjoint_left.mp hdis hi',
      fun c hc => (mem_sol.mp hc).2 i h i' hi'⟩
  · rintro ⟨hz, i', hne, _, h⟩
    by_contra hi
    have hc : (fun j => decide (j = i)) ∈ Sol p := by
      refine mem_sol.mpr ⟨fun j hj => ?_, fun j hj j' hj' => ?_⟩
      · have : j ≠ i := fun e => hz (e ▸ hj)
        simp [this]
      · have h₁ : j ≠ i := fun e => hi (e ▸ hj)
        have h₂ : j' ≠ i := fun e => hi (e ▸ hj')
        simp [h₁, h₂]
    have := h _ hc
    simp [hne] at this

theorem sol_injective {p q : Pat n} (hp : Valid k p) (hq : Valid k q) (h : Sol p = Sol q) :
    p = q := by
  have hZ : p.2 = q.2 := by
    ext i; rw [mem_zero_iff p hp.1, mem_zero_iff q hq.1, h]
  have hJ : p.1 = q.1 := by
    ext i; rw [mem_block_iff hp, mem_block_iff hq, h, hZ]
  exact Prod.ext hJ hZ

/-- Two different patterns share at most half of the solutions. -/
theorem two_mul_inter_le {p q : Pat n} (hp : Valid k p) (hq : Valid k q) (hne : p ≠ q) :
    2 * (Sol p ∩ Sol q).card ≤ 2 ^ (n - k) := by
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ Sol p, c ∉ Sol q := by
    by_contra! h
    have hsub : Sol p ⊆ Sol q := h
    exact hne (sol_injective hp hq
      (eq_of_subset_of_card_le hsub (by rw [card_sol hp, card_sol hq])))
  have h₁ : (Sol p ∩ Sol q).card ≤ (Sol p \ Sol q).card := by
    refine card_le_card_of_injOn (fun d i => xor (d i) (c i)) ?_ ?_
    · intro d hd
      obtain ⟨hd₁, hd₂⟩ := mem_inter.mp (mem_coe.mp hd)
      obtain ⟨a₁, a₂⟩ := mem_sol.mp hd₁
      obtain ⟨b₁, b₂⟩ := mem_sol.mp hc
      refine mem_coe.mpr (mem_sdiff.mpr ⟨mem_sol.mpr ⟨fun i hi => ?_, fun i hi i' hi' => ?_⟩, ?_⟩)
      · simp [a₁ i hi, b₁ i hi]
      · simp only [a₂ i hi i' hi', b₂ i hi i' hi']
      · intro hx
        apply hc'
        obtain ⟨e₁, e₂⟩ := mem_sol.mp hd₂
        obtain ⟨f₁, f₂⟩ := mem_sol.mp hx
        refine mem_sol.mpr ⟨fun i hi => ?_, fun i hi i' hi' => ?_⟩
        · have := f₁ i hi
          simpa [e₁ i hi] using this
        · have := f₂ i hi i' hi'
          dsimp only at this
          rw [e₂ i hi i' hi'] at this
          simpa using this
    · intro d _ d' _ h
      funext i
      have := congrFun h i
      simpa using this
  have h₂ := card_sdiff_add_card_inter (Sol p) (Sol q)
  rw [card_sol hp] at h₂
  omega

/-! ## Arrays -/

/-- All columns are allowed by the pattern. -/
def Holds (p : Pat n) (x : Fin n → Fin n → Bool) : Prop := ∀ j, (fun i => x i j) ∈ Sol p

def swap (x : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun i j => x j i

theorem card_columns (S : Finset (Fin n → Bool)) :
    (univ.filter fun x : Fin n → Fin n → Bool => ∀ j, (fun i => x i j) ∈ S).card = S.card ^ n := by
  have h : (Fintype.piFinset fun _ : Fin n => S).card = S.card ^ n := by simp
  rw [← h]
  refine card_bij (fun x _ => swap x) (fun x hx => ?_) (fun x _ y _ h => ?_) fun y hy => ?_
  · exact Fintype.mem_piFinset.mpr fun j => (mem_filter.mp hx).2 j
  · funext i j; exact congrFun (congrFun h j) i
  · exact ⟨swap y, mem_filter.mpr ⟨mem_univ _, fun j => Fintype.mem_piFinset.mp hy j⟩, rfl⟩

theorem card_swap (P : (Fin n → Fin n → Bool) → Prop) [DecidablePred P] :
    (univ.filter fun x => P (swap x)).card = (univ.filter P).card :=
  card_bij (fun x _ => swap x) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    (fun x _ y _ h => by funext i j; exact congrFun (congrFun h j) i)
    fun y hy => ⟨swap y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩

theorem card_holds {p : Pat n} (hp : Valid k p) :
    (univ.filter (Holds p)).card = 2 ^ ((n - k) * n) := by
  have h := card_columns (Sol p)
  rw [card_sol hp, ← pow_mul] at h
  rw [← h]
  congr 1
  ext x
  rw [mem_filter, mem_filter]
  rfl

theorem card_two_rows {p q : Pat n} (hp : Valid k p) (hq : Valid k q) (hne : p ≠ q) :
    2 ^ n * (univ.filter fun x => Holds p x ∧ Holds q x).card ≤ 2 ^ ((n - k) * n) := by
  have h : (univ.filter fun x => Holds p x ∧ Holds q x) =
      univ.filter fun x : Fin n → Fin n → Bool => ∀ j, (fun i => x i j) ∈ Sol p ∩ Sol q := by
    ext x
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, Holds, mem_inter, forall_and]
  rw [h, card_columns, ← mul_pow, pow_mul]
  exact Nat.pow_le_pow_left (two_mul_inter_le hp hq hne) n

theorem card_support_ge {p : Pat n} (hp : Valid k p) : k ≤ (p.1 ∪ p.2).card := by
  obtain ⟨hdis, ⟨hJ, hZ⟩ | ⟨hJ, hZ⟩⟩ := hp
  · rw [hJ, empty_union, hZ]
  · rw [card_union_of_disjoint hdis]; omega

/-- A row pattern and a column pattern are almost independent. -/
theorem card_row_column {p q : Pat n} (hp : Valid k p) (hq : Valid k q) :
    (univ.filter fun x => Holds p x ∧ Holds q (swap x)).card ≤
      2 ^ ((n - k) * (n - k)) * 2 ^ n := by
  let U := q.1 ∪ q.2
  let R : Finset (Fin n → Bool) := {fun _ => false, fun j => decide (j ∈ q.1)}
  let T := (Fintype.piFinset fun j : Fin n => if j ∈ U then {fun _ => false} else Sol p) ×ˢ
    (Fintype.piFinset fun _ : Fin n => R)
  have hT : T.card ≤ 2 ^ ((n - k) * (n - k)) * 2 ^ n := by
    rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    apply Nat.mul_le_mul
    · have h₁ : ∀ j : Fin n, (if j ∈ U then ({fun _ => false} : Finset (Fin n → Bool))
          else Sol p).card = if j ∈ U then 1 else 2 ^ (n - k) := by
        intro j; split
        · simp
        · exact card_sol hp
      simp only [h₁]
      rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      apply Nat.mul_le_mul_left
      have h₂ : (univ.filter fun j => j ∉ U) = Uᶜ := by ext; simp
      rw [h₂, card_compl, Fintype.card_fin]
      have := card_support_ge hq
      exact Nat.sub_le_sub_left this n
    · rw [prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left card_le_two n
  refine le_trans (card_le_card_of_injOn (fun x => (fun j i => if j ∈ U then false else x i j,
    fun i j => if j ∈ U then x i j else false)) ?_ ?_) hT
  · intro x hx
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp (mem_coe.mp hx)).2
    refine mem_coe.mpr (mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
      Fintype.mem_piFinset.mpr fun i => ?_⟩)
    · dsimp only
      by_cases h : j ∈ U
      · simp [h]
      · simp only [h, ite_false]; exact h₁ j
    · obtain ⟨hz, hj⟩ := mem_sol.mp (h₂ i)
      dsimp only [swap] at hz hj ⊢
      have key : ∀ b, (∀ j ∈ q.1, x i j = b) →
          (fun j => if j ∈ U then x i j else false) = fun j => if j ∈ q.1 then b else false := by
        intro b hb
        funext j
        by_cases h : j ∈ q.1
        · simp [U, h, hb j h]
        · by_cases h' : j ∈ q.2
          · simp [U, h, h', hz j h']
          · simp [U, h, h']
      rcases q.1.eq_empty_or_nonempty with h0 | ⟨j₀, hj₀⟩
      · rw [key false (by simp [h0])]
        simp [R]
      · rw [key (x i j₀) fun j hj' => hj j hj' j₀ hj₀]
        cases x i j₀ <;> simp [R]
  · intro x _ y _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    funext i j
    by_cases hj : j ∈ U
    · have := congrFun (congrFun h₂ i) j
      simpa [hj] using this
    · have := congrFun (congrFun h₁ j) i
      simpa [hj] using this

/-! ## The number of patterns -/

theorem card_pats (n k : ℕ) :
    (pats n k).card = n.choose k + n.choose (k+1) * (2^(k+1) - k - 2) := by
  have hsplit : pats n k =
      ((powersetCard k (univ : Finset (Fin n))).image fun Z => ((∅ : Finset (Fin n)), Z)) ∪
      ((powersetCard (k+1) (univ : Finset (Fin n))).sigma fun U =>
        U.powerset.filter fun J => 2 ≤ J.card).image fun z => (z.2, z.1 \ z.2) := by
    ext ⟨J, Z⟩
    simp only [pats, Valid, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_sigma,
      mem_powersetCard, subset_univ, mem_powerset, Prod.mk.injEq, Sigma.exists]
    constructor
    · rintro ⟨hd, ⟨rfl, hZ⟩ | ⟨h2, hc⟩⟩
      · exact Or.inl ⟨Z, hZ, rfl, rfl⟩
      · right
        refine ⟨J ∪ Z, J, ⟨by rw [card_union_of_disjoint hd, hc], subset_union_left, h2⟩, rfl, ?_⟩
        rw [union_sdiff_cancel_left hd]
    · rintro (⟨Z', hZ, rfl, rfl⟩ | ⟨U, J', ⟨hU, hJ, h2⟩, rfl, rfl⟩)
      · exact ⟨disjoint_empty_left _, Or.inl ⟨rfl, hZ⟩⟩
      · refine ⟨disjoint_sdiff, Or.inr ⟨h2, ?_⟩⟩
        rw [card_sdiff_of_subset hJ, hU]
        have := card_le_card hJ
        omega
  rw [hsplit, card_union_of_disjoint, card_image_of_injective, card_image_of_injOn, card_sigma]
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
    congr 1
    have h (U : Finset (Fin n)) (hU : U ∈ powersetCard (k+1) (univ : Finset (Fin n))) :
        (U.powerset.filter fun J => 2 ≤ J.card).card = 2^(k+1) - k - 2 := by
      have hU := (mem_powersetCard.mp hU).2
      have h₁ := card_filter_add_card_filter_not (s := U.powerset) (fun J => 2 ≤ J.card)
      rw [card_powerset, hU] at h₁
      have h₂ : (U.powerset.filter fun J => ¬ 2 ≤ J.card) = powersetCard 0 U ∪ powersetCard 1 U := by
        ext J
        simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard, ← and_or_left]
        refine and_congr_right fun _ => by omega
      rw [h₂, card_union_of_disjoint, card_powersetCard, card_powersetCard, hU, Nat.choose_zero_right,
        Nat.choose_one_right] at h₁
      · omega
      · rw [disjoint_left]
        intro J h₃ h₄
        have := (mem_powersetCard.mp h₃).2
        have := (mem_powersetCard.mp h₄).2
        omega
    rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · rintro ⟨U, J⟩ hz ⟨U', J'⟩ hz' h
    simp only [Prod.mk.injEq] at h
    have h₁ := (mem_powerset.mp (mem_filter.mp (mem_sigma.mp (mem_coe.mp hz)).2).1)
    have h₂ := (mem_powerset.mp (mem_filter.mp (mem_sigma.mp (mem_coe.mp hz')).2).1)
    dsimp only at h₁ h₂
    obtain ⟨rfl, h⟩ := h
    have : U = U' := by rw [← union_sdiff_of_subset h₁, h, union_sdiff_of_subset h₂]
    subst this
    rfl
  · intro Z Z' h; exact (Prod.mk.inj h).2
  · rw [disjoint_left]
    rintro z hz hz'
    obtain ⟨Z, _, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨U, J⟩, hw, he⟩ := mem_image.mp hz'
    have h₁ := (mem_filter.mp (mem_sigma.mp hw).2).2
    have h₂ : J = ∅ := congrArg Prod.fst he
    dsimp only at h₁
    rw [h₂, card_empty] at h₁
    omega

/-! ## Bonferroni -/

/-- A union of events compared with the sum of their sizes. -/
theorem union_bounds {ι Ω : Type*} [Fintype Ω] (I : Finset ι) (A : ι → Ω → Prop) {M : ℕ}
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (univ.filter fun x => A i x ∧ A j x).card ≤ M) :
    (univ.filter fun x => ∃ i ∈ I, A i x).card ≤ ∑ i ∈ I, (univ.filter (A i)).card ∧
      ∑ i ∈ I, (univ.filter (A i)).card ≤
        (univ.filter fun x => ∃ i ∈ I, A i x).card + I.card ^ 2 * M := by
  constructor
  · refine le_trans (card_le_card fun x hx => ?_) card_biUnion_le
    obtain ⟨i, hi, h⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  · have hpt (x : Ω) : (I.filter fun i => A i x).card ≤ (if ∃ i ∈ I, A i x then 1 else 0) +
        ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ A i x ∧ A j x then 1 else 0 := by
      set c := (I.filter fun i => A i x).card with hc
      have h₁ : ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j ∧ A i x ∧ A j x then 1 else 0) = c * c - c := by
        rw [← sum_product', ← card_filter]
        have h₂ : ((I ×ˢ I).filter fun z => z.1 ≠ z.2 ∧ A z.1 x ∧ A z.2 x) =
            (I.filter fun i => A i x).offDiag := by
          ext z
          simp only [mem_filter, mem_product, mem_offDiag]
          tauto
        rw [h₂, offDiag_card]
      rw [h₁]
      by_cases h : ∃ i ∈ I, A i x
      · rw [ite_eq_left h]
        have hcpos : 0 < c := by
          obtain ⟨i, hi, hA⟩ := h
          exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hA⟩⟩
        rcases Nat.lt_or_ge 1 c with h1 | h1
        · have : 2 * c ≤ c * c := Nat.mul_le_mul_right c h1
          omega
        · omega
      · have : c = 0 := by
          rw [hc, card_eq_zero, filter_eq_empty_iff]
          exact fun i hi hA => h ⟨i, hi, hA⟩
        omega
    have hsum : ∑ i ∈ I, (univ.filter (A i)).card = ∑ x : Ω, (I.filter fun i => A i x).card := by
      simp only [card_filter]
      exact sum_comm
    rw [hsum]
    refine (sum_le_sum fun x _ => hpt x).trans ?_
    rw [sum_add_distrib, ← card_filter]
    apply Nat.add_le_add_left
    rw [sum_comm]
    calc ∑ i ∈ I, ∑ x : Ω, ∑ j ∈ I, (if i ≠ j ∧ A i x ∧ A j x then 1 else 0)
        ≤ ∑ _i ∈ I, ∑ _j ∈ I, M := by
          refine sum_le_sum fun i hi => ?_
          rw [sum_comm]
          refine sum_le_sum fun j hj => ?_
          rw [← card_filter]
          by_cases hij : i = j
          · simp [hij]
          · simpa [hij] using hM i hi j hj hij
      _ = _ := by simp [sq, mul_assoc]

end FiniteMath.SingleBlock
end
