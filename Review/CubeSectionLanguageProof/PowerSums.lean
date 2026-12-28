module

public import Review.CubeSectionLanguageProof.Ratio

@[expose] public section

/-! # Theorem 11.3: controls, and counts as sums of powers of two

The exposure of the paper. A chain is a list of constraints, each eligible when it is added: its relation
is not affine, at least two of its variables are not yet exposed, and no values of the exposed variables
satisfy it. Each step multiplies the number of assignments that satisfy the chain by at most `3/4`
(`average` and Lemma 11.2), so a chain has at most `t` steps. A chain that cannot be extended exposes the
controls: on each cylinder of them every constraint is affine, so the solutions there are zero or a power
of two. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset Real
open scoped Classical

/-! ## Averaging over the cylinders of `E` -/

section Average

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- If `C` fills at most `3/4` of every cylinder of `E`, it fills at most `3/4` of every set that depends
only on `E`. -/
theorem average {C S : Set (Y → ZMod 2)} {E : Finset Y} (hS : DependsOn S E)
    (hC : ∀ γ, 4 * (C ∩ cyl E γ).ncard ≤ 3 * (cyl E γ).ncard) : 4 * (C ∩ S).ncard ≤ 3 * S.ncard := by
  suffices h : ∀ n (F : Finset Y), F ⊆ E → #(E \ F) = n → ∀ γ,
      4 * ((C ∩ S) ∩ cyl F γ).ncard ≤ 3 * (S ∩ cyl F γ).ncard by
    have := h _ ∅ (empty_subset E) rfl 0
    have e : cyl (∅ : Finset Y) 0 = Set.univ := by ext x; simp [cyl]
    rwa [e, Set.inter_univ, Set.inter_univ] at this
  intro n
  induction n with
  | zero =>
    intro F hF hn γ
    have hFE : F = E := Subset.antisymm hF (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn))
    subst hFE
    rcases (S ∩ cyl F γ).eq_empty_or_nonempty with h | ⟨x, hxS, hx⟩
    · rw [Set.inter_assoc, Set.inter_comm S, ← Set.inter_assoc, Set.inter_assoc, Set.inter_comm _ S,
        h, Set.inter_empty]
      simp
    · have hsub : cyl F γ ⊆ S := fun y hy => hS x y (fun i hi => (hx i hi).trans (hy i hi).symm) hxS
      rw [Set.inter_eq_right.2 hsub, Set.inter_assoc, Set.inter_eq_right.2 hsub]
      exact hC γ
  | succ n ih =>
    intro F hF hn γ
    obtain ⟨i, hi⟩ : (E \ F).Nonempty := card_pos.1 (by omega)
    have hiF := (mem_sdiff.1 hi).2
    have hF' : insert i F ⊆ E := insert_subset (mem_sdiff.1 hi).1 hF
    have hn' : #(E \ insert i F) = n := by rw [sdiff_insert, card_erase_of_mem hi, hn]; rfl
    rw [ncard_split _ hiF γ, ncard_split _ hiF γ]
    have a0 := ih _ hF' hn' (Function.update γ i 0)
    have a1 := ih _ hF' hn' (Function.update γ i 1)
    omega

end Average

/-! ## Chains of eligible constraints -/

variable {k : ℕ} (φ : Formula k)

/-- The set of assignments that satisfy constraint `j`. -/
def ccons (j : Fin φ.size) : Set (Fin k → ZMod 2) := cons (φ.rel j) (φ.var j)

/-- The variables of constraint `j`. -/
def cvars (j : Fin φ.size) : Finset (Fin k) := vars (φ.rel j) (φ.var j)

/-- The variables of the constraints of a list. -/
def exposed (l : List (Fin φ.size)) : Finset (Fin k) := l.toFinset.biUnion (cvars φ)

/-- The assignments that satisfy all constraints of a list. -/
def holdAll (l : List (Fin φ.size)) : Set (Fin k → ZMod 2) := {x | ∀ j ∈ l, x ∈ ccons φ j}

/-- Constraint `j` is eligible when `E` is exposed. -/
def Eligible (E : Finset (Fin k)) (j : Fin φ.size) : Prop :=
  ¬ IsAffine (φ.rel j).tuples ∧ 2 ≤ #(cvars φ j \ E) ∧ ∀ γ, ¬ cyl E γ ⊆ ccons φ j

/-- A chain: each constraint is eligible when the constraints after it in the list are exposed. -/
def Chain : List (Fin φ.size) → Prop
  | [] => True
  | j :: l => Chain l ∧ Eligible φ (exposed φ l) j

theorem exposed_cons (j : Fin φ.size) (l : List (Fin φ.size)) :
    exposed φ (j :: l) = cvars φ j ∪ exposed φ l := by
  simp only [exposed, List.toFinset_cons, biUnion_insert]

theorem holdAll_cons (j : Fin φ.size) (l : List (Fin φ.size)) :
    holdAll φ (j :: l) = ccons φ j ∩ holdAll φ l := by
  ext x; simp [holdAll]

theorem holdAll_depends (l : List (Fin φ.size)) : DependsOn (holdAll φ l) (exposed φ l) := by
  intro x y h hx j hj
  refine cons_depends _ _ x y (fun i hi => h i ?_) (hx j hj)
  exact mem_biUnion.2 ⟨j, List.mem_toFinset.2 hj, hi⟩

theorem solutions_sub_holdAll (l : List (Fin φ.size)) : (φ.solutions : Set (Fin k → ZMod 2)) ⊆ holdAll φ l := by
  intro x hx j _
  exact (mem_filter.1 hx).2 j

variable {φ}

/-- Each step of a chain multiplies the number of assignments that satisfy it by at most `3/4`. -/
theorem chain_count {L : Set Relation} (hL : CA L) (hφ : ∀ j, φ.rel j ∈ L) :
    ∀ l, Chain φ l → 4^l.length * (holdAll φ l).ncard ≤ 3^l.length * 2^k
  | [], _ => by
    have : holdAll φ [] = Set.univ := by ext x; simp [holdAll]
    rw [this, Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp
  | j :: l, ⟨hl, _, _, hel⟩ => by
    have ih := chain_count hL hφ l hl
    have hstep : 4 * (ccons φ j ∩ holdAll φ l).ncard ≤ 3 * (holdAll φ l).ncard :=
      average (holdAll_depends φ l) fun γ =>
        ratio_local hL (hφ j) (φ.var j) _ (exposed φ l) γ rfl (hel γ)
    rw [holdAll_cons, List.length_cons, pow_succ, pow_succ]
    calc 4^l.length * 4 * (ccons φ j ∩ holdAll φ l).ncard
        = 4^l.length * (4 * (ccons φ j ∩ holdAll φ l).ncard) := by ring
      _ ≤ 4^l.length * (3 * (holdAll φ l).ncard) := Nat.mul_le_mul_left _ hstep
      _ = 3 * (4^l.length * (holdAll φ l).ncard) := by ring
      _ ≤ 3 * (3^l.length * 2^k) := Nat.mul_le_mul_left _ ih
      _ = 3^l.length * 3 * 2^k := by ring

/-- The exposed variables of a chain number at most `r` per step. -/
theorem chain_exposed {r : ℕ} {L : Set Relation} (hφ : ∀ j, φ.rel j ∈ L)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) :
    ∀ l, Chain φ l → #(exposed φ l) ≤ r * l.length
  | [], _ => by simp [exposed]
  | j :: l, ⟨hl, hnot, _⟩ => by
    rw [exposed_cons, List.length_cons, mul_add, mul_one]
    have h1 : #(cvars φ j) ≤ r := (card_vars _ _).trans (hr _ (hφ j) hnot)
    have h2 := chain_exposed hφ hr l hl
    have := card_union_le (cvars φ j) (exposed φ l)
    omega

/-- A chain of length `n` gives `α ≤ (3/4)^n`, so `n ≤ t`. -/
theorem chain_length {L : Set Relation} (hL : CA L) (hφ : ∀ j, φ.rel j ∈ L) {α : ℝ} (h0 : 0 < α)
    (hc : α * 2^k ≤ #φ.solutions) (l : List (Fin φ.size)) (hl : Chain φ l) : l.length ≤ steps α := by
  set n := l.length
  have h1 := chain_count hL hφ l hl
  have h2 : #φ.solutions ≤ (holdAll φ l).ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard (solutions_sub_holdAll φ l)
  have h3 : (4:ℝ)^n * #φ.solutions ≤ 3^n * 2^k := by
    have : 4^n * #φ.solutions ≤ 3^n * 2^k := (Nat.mul_le_mul_left _ h2).trans h1
    exact_mod_cast this
  have h4 : α * 4^n ≤ 3^n := by
    have hk : (0:ℝ) < 2^k := by positivity
    have : α * 4^n * 2^k ≤ 3^n * 2^k := by
      calc α * 4^n * 2^k = 4^n * (α * 2^k) := by ring
        _ ≤ 4^n * #φ.solutions := by gcongr
        _ ≤ 3^n * 2^k := h3
    exact le_of_mul_le_mul_right this hk
  have h5 : ((4:ℝ)/3)^n ≤ 1/α := by
    rw [div_pow, le_div_iff₀ h0, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  unfold steps
  apply Nat.le_floor
  rw [le_logb_iff_rpow_le (by norm_num) (by positivity), rpow_natCast]
  exact h5

/-- A chain that cannot be extended exists, since chains have bounded length. -/
theorem exists_stuck (T : ℕ) (hT : ∀ l, Chain φ l → l.length ≤ T) :
    ∃ l, Chain φ l ∧ ∀ j, ¬ Eligible φ (exposed φ l) j := by
  by_contra h
  push Not at h
  have : ∀ n, ∃ l, Chain φ l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], trivial, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      obtain ⟨j, hj⟩ := h l hl
      exact ⟨j :: l, ⟨hl, hj⟩, rfl⟩
  obtain ⟨l, hl, hlen⟩ := this (T + 1)
  have := hT l hl
  omega

/-- When no constraint is eligible, every constraint is affine on every cylinder of the exposed set. -/
theorem closed3_stuck {L : Set Relation} (hL : CA L) (hφ : ∀ j, φ.rel j ∈ L) {E : Finset (Fin k)}
    (hE : ∀ j, ¬ Eligible φ E j) (j : Fin φ.size) (γ : Fin k → ZMod 2) :
    Closed3 (ccons φ j ∩ cyl E γ) := by
  by_cases ha : IsAffine (φ.rel j).tuples
  · exact (closed3_cons ha _).inter (closed3_cyl E γ)
  by_cases h2 : 2 ≤ #(cvars φ j \ E)
  · have : ∃ γ₀, cyl E γ₀ ⊆ ccons φ j := by
      by_contra h
      push Not at h
      exact hE j ⟨ha, h2, fun γ₀ => h γ₀⟩
    obtain ⟨γ₀, hγ₀⟩ := this
    exact closed3_of_full hL (hφ j) _ E hγ₀ γ
  · exact closed3_small (cons_depends _ _) (by unfold cvars at h2; omega) γ

theorem solutions_cyl (E : Finset (Fin k)) (γ : Fin k → ZMod 2) :
    (({x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} : Finset (Fin k → ZMod 2)) : Set (Fin k → ZMod 2)) =
      (⋂ j, ccons φ j ∩ cyl E γ) ∩ cyl E γ := by
  ext x
  simp only [coe_filter, Formula.solutions, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨h, hγ⟩; exact ⟨fun j => ⟨h j, hγ⟩, hγ⟩
  · rintro ⟨h, hγ⟩; exact ⟨fun j => (h j).1, hγ⟩

/-- Theorem 11.3, the controls. -/
theorem controls {L : Set Relation} (hL : CA L) (r : ℕ)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) {α : ℝ} (h0 : 0 < α)
    (hφ : ∀ j, φ.rel j ∈ L) (hc : α * 2^k ≤ #φ.solutions) :
    ∃ E : Finset (Fin k), #E ≤ r * steps α ∧ ∀ γ : Fin k → ZMod 2,
      #{x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} = 0 ∨
      ∃ e : ℕ, #{x ∈ φ.solutions | ∀ i ∈ E, x i = γ i} = 2^e := by
  obtain ⟨l, hl, hstuck⟩ := exists_stuck (steps α) (chain_length hL hφ h0 hc)
  refine ⟨exposed φ l, ?_, fun γ => ?_⟩
  · exact (chain_exposed hφ hr l hl).trans (Nat.mul_le_mul_left _ (chain_length hL hφ h0 hc l hl))
  · have hcl : Closed3 ((⋂ j, ccons φ j ∩ cyl (exposed φ l) γ) ∩ cyl (exposed φ l) γ) :=
      (closed3_iInter fun j => closed3_stuck hL hφ hstuck j γ).inter (closed3_cyl _ γ)
    rw [← Set.ncard_coe_finset, solutions_cyl]
    rcases Set.eq_empty_or_nonempty ((⋂ j, ccons φ j ∩ cyl (exposed φ l) γ) ∩ cyl (exposed φ l) γ)
      with h | h
    · left; rw [h, Set.ncard_empty]
    · right; exact closed3_card hcl h

/-! ## The counts -/

/-- A sum over a finite set of powers of two, as a list of exponents. -/
theorem exists_list_sum {β : Type} (T : Finset β) (f : β → ℕ) (hf : ∀ b ∈ T, ∃ e, f b = 2^e) :
    ∃ E : List ℕ, E.length = #T ∧ ∑ b ∈ T, f b = (E.map (2 ^ ·)).sum := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[], rfl, by simp⟩
  | insert b T hb ih =>
    obtain ⟨E, hE, h⟩ := ih fun c hc => hf c (mem_insert_of_mem hc)
    obtain ⟨e, he⟩ := hf b (mem_insert_self b T)
    refine ⟨e :: E, by rw [List.length_cons, hE, card_insert_of_notMem hb], ?_⟩
    rw [sum_insert hb, h, he, List.map_cons, List.sum_cons]

theorem isPowerSum_sum {β : Type} (T : Finset β) (f : β → ℕ) (hf : ∀ b ∈ T, ∃ e, f b = 2^e) {N : ℕ}
    (hT : #T ≤ N) : IsPowerSum N (∑ b ∈ T, f b) := by
  obtain ⟨E, hE, h⟩ := exists_list_sum T f hf
  exact ⟨E, hE ▸ hT, h⟩

/-- Theorem 11.3, the counts: each count at least `α 2^k` is a sum of at most `2^(r t)` powers of two. -/
theorem power_counts {L : Set Relation} (hL : CA L) (r : ℕ)
    (hr : ∀ R ∈ L, ¬ IsAffine R.tuples → R.arity ≤ r) {α : ℝ} (h0 : 0 < α) (k : ℕ) :
    ∀ c ∈ counts L k, α * 2^k ≤ c → IsPowerSum (2^(r * steps α)) c := by
  rintro c ⟨φ, hφ, rfl⟩ hc
  obtain ⟨E, hE, hγ⟩ := controls hL r hr h0 hφ hc
  let ρ : (Fin k → ZMod 2) → (E → ZMod 2) := fun x i => x i.1
  rw [card_eq_sum_card_image ρ φ.solutions]
  refine isPowerSum_sum _ _ ?_ ?_
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    have e : ({a ∈ φ.solutions | ρ a = ρ x} : Finset _) =
        {a ∈ φ.solutions | ∀ i ∈ E, a i = x i} := by
      ext a; simp only [mem_filter, ρ, funext_iff, Subtype.forall]
    rw [e]
    rcases hγ x with h | h
    · have hmem : x ∈ ({a ∈ φ.solutions | ∀ i ∈ E, a i = x i} : Finset _) :=
        mem_filter.2 ⟨hx, fun _ _ => rfl⟩
      have := card_pos.2 ⟨x, hmem⟩
      omega
    · exact h
  · calc #(φ.solutions.image ρ) ≤ #(univ : Finset (E → ZMod 2)) := card_le_univ _
      _ = 2^#E := by rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
      _ ≤ 2^(r * steps α) := Nat.pow_le_pow_right (by norm_num) hE

end FiniteMath.Verification.CubeSectionLanguages.Lang
