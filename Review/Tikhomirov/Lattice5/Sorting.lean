module

public import Review.Tikhomirov.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A small family of permutations that sorts every vector at dyadic scales

The counting core of Lemma 5.4 of Tikhomirov's paper (TeX 1810-1836), with no
reference to the paper's objects.

`sortPerms n` is a set of at most `16^n` permutations of `Fin n`
(`card_sortPerms_le`) such that for every `g : Fin n → ℝ` and every `m ≤ n`
some `σ` in it puts, for every `j`, `m / 2^j` largest values of `g` on the
first `m / 2^j` positions (`exists_mem_sortPerms`):
`g (σ b) ≤ g (σ a)` whenever `a < m / 2^j ≤ b` (natural-number division).

The paper (TeX 1826-1835) takes one permutation for every chain
`[n] ⊃ I_0 ⊃ ⋯ ⊃ I_{j₀}` with `|I_j| = ⌊2^{-j} δ n⌋` and says that the number of
chains is at most `C^n`. Here the same family is built as a product: a chain is
chosen one step at a time, the step from a set of `k` positions to its subset
being one of at most `2^k` permutations that fix every position `≥ k`
(`stepPerms n k`, one permutation for each subset of the first `k` positions).
The product over the scales `n, m, m/2, m/4, …` has at most
`2^n · 2^m · 2^{m/2} ⋯ ≤ 2^n · 4^m` elements (`card_chainPerms_le`), and the
union over `m ≤ n` at most `(n+1) · 8^n ≤ 16^n`. The union over `m` is what
makes the family depend on `n` only, as in the statement of Lemma 5.4; the
paper's proof builds the family from `⌊δ n⌋` (TeX 1826-1832).
-/

namespace Tikhomirov.Lattice5

open Finset

noncomputable section

variable {n : ℕ}

/-- `σ` fixes every position `≥ k`. -/
def FixesFrom (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, k ≤ (i : ℕ) → σ i = i

/-- Among the first `k` positions, the first `l` carry values of `g ∘ σ` at
least as large as the others. -/
def SortedAt (g : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (l k : ℕ) : Prop :=
  ∀ a b : Fin n, (a : ℕ) < l → l ≤ (b : ℕ) → (b : ℕ) < k → g (σ b) ≤ g (σ a)

theorem FixesFrom.lt {k : ℕ} {σ : Equiv.Perm (Fin n)} (h : FixesFrom k σ) {a : Fin n}
    (ha : (a : ℕ) < k) : ((σ a : Fin n) : ℕ) < k := by
  by_contra hc
  have h1 : σ (σ a) = σ a := h (σ a) (not_lt.mp hc)
  have h2 : σ a = a := σ.injective h1
  rw [h2] at hc
  exact hc ha

theorem FixesFrom.mono {k k' : ℕ} {σ : Equiv.Perm (Fin n)} (h : FixesFrom k σ)
    (hk : k ≤ k') : FixesFrom k' σ :=
  fun i hi => h i (hk.trans hi)

theorem FixesFrom.mul {k : ℕ} {σ τ : Equiv.Perm (Fin n)} (h1 : FixesFrom k σ)
    (h2 : FixesFrom k τ) : FixesFrom k (σ * τ) := by
  intro i hi
  rw [Equiv.Perm.mul_apply, h2 i hi, h1 i hi]

/-- Refining a sorted arrangement: if `τ` sorts `g` at `l` within the first
`k` positions and `σ` moves only the first `l` positions and sorts `g ∘ τ` at
`l' ≤ l` within them, then `τ σ` sorts `g` at `l'` within the first `k`
positions. -/
theorem SortedAt.comp {g : Fin n → ℝ} {τ σ : Equiv.Perm (Fin n)} {l' l k : ℕ}
    (hτ : SortedAt g τ l k) (hσ : FixesFrom l σ) (hl : l' ≤ l)
    (hs : SortedAt (fun i => g (τ i)) σ l' l) : SortedAt g (τ * σ) l' k := by
  intro a b ha hb hbk
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases lt_or_ge (b : ℕ) l with hbl | hbl
  · exact hs a b ha hb hbl
  · rw [hσ b hbl]
    exact hτ (σ a) b (hσ.lt (lt_of_lt_of_le ha hl)) hbl hbk

/-- Selection of `l` largest values among the first `k` positions, together
with a permutation that moves only the first `k` positions and puts the
selected set `J` on the first `l` positions. -/
theorem exists_top (g : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∀ l : ℕ, l ≤ k → ∃ (J : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      J.card = l ∧ FixesFrom k τ ∧ (∀ a : Fin n, (a : ℕ) < l ↔ τ a ∈ J) ∧
      (∀ a ∈ J, (a : ℕ) < k) ∧
      ∀ u ∈ J, ∀ v : Fin n, (v : ℕ) < k → v ∉ J → g v ≤ g u := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨∅, 1, Finset.card_empty, fun i _ => Equiv.Perm.one_apply i, fun a => ?_,
      fun a ha => absurd ha (Finset.notMem_empty a),
      fun u hu => absurd hu (Finset.notMem_empty u)⟩
    constructor
    · intro h
      exact absurd h (Nat.not_lt_zero _)
    · intro h
      exact absurd h (Finset.notMem_empty _)
  | succ l ih =>
    intro hl
    obtain ⟨J, τ, hJc, hτ, hiff, hJk, htop⟩ := ih (Nat.le_of_succ_le hl)
    have hlk : l < k := hl
    have hln : l < n := lt_of_lt_of_le hlk hk
    obtain ⟨e, he⟩ : ∃ e : Fin n, (e : ℕ) = l := ⟨⟨l, hln⟩, rfl⟩
    have hR : (univ.filter fun v : Fin n => (v : ℕ) < k ∧ v ∉ J).Nonempty := by
      refine ⟨τ e, ?_⟩
      rw [mem_filter]
      refine ⟨mem_univ _, hτ.lt (by omega), ?_⟩
      intro hmem
      have := (hiff e).mpr hmem
      omega
    obtain ⟨v, hvR, hvmax⟩ := Finset.exists_max_image _ g hR
    rw [mem_filter] at hvR
    obtain ⟨-, hvk, hvJ⟩ := hvR
    obtain ⟨c, hτc⟩ : ∃ c : Fin n, τ c = v := ⟨τ.symm v, τ.apply_symm_apply v⟩
    have hcl : l ≤ (c : ℕ) := by
      by_contra h
      have h2 := (hiff c).mp (not_le.mp h)
      rw [hτc] at h2
      exact hvJ h2
    have hck : (c : ℕ) < k := by
      by_contra h
      have h2 := hτ c (not_lt.mp h)
      rw [hτc] at h2
      rw [h2] at hvk
      exact h hvk
    refine ⟨insert v J, τ * Equiv.swap e c, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hvJ, hJc]
    · intro i hi
      have hie : i ≠ e := by
        intro h
        have := congrArg Fin.val h
        omega
      have hic : i ≠ c := by
        intro h
        have := congrArg Fin.val h
        omega
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hie hic]
      exact hτ i hi
    · intro a
      rw [Equiv.Perm.mul_apply, mem_insert]
      by_cases hae : a = e
      · rw [hae, Equiv.swap_apply_left, hτc]
        exact ⟨fun _ => Or.inl rfl, fun _ => by omega⟩
      · by_cases hac : a = c
        · rw [hac, Equiv.swap_apply_right]
          have hce : c ≠ e := fun h => hae (hac.trans h)
          constructor
          · intro h
            exact absurd (Fin.ext (by omega)) hce
          · rintro (h | h)
            · exact absurd (τ.injective (h.trans hτc.symm)) (Ne.symm hce)
            · have := (hiff e).mpr h
              omega
        · rw [Equiv.swap_apply_of_ne_of_ne hae hac]
          have hal : (a : ℕ) ≠ l := fun h' => hae (Fin.ext (h'.trans he.symm))
          constructor
          · intro h
            exact Or.inr ((hiff a).mp (by omega))
          · rintro (h | h)
            · exact absurd (τ.injective (h.trans hτc.symm)) hac
            · have := (hiff a).mpr h
              omega
    · intro a ha
      rcases mem_insert.mp ha with h | h
      · rw [h]
        exact hvk
      · exact hJk a h
    · intro u hu w hwk hwJ
      have hwJ' : w ∉ J := fun h => hwJ (mem_insert_of_mem h)
      rcases mem_insert.mp hu with h | h
      · rw [h]
        exact hvmax w (mem_filter.mpr ⟨mem_univ _, hwk, hwJ'⟩)
      · exact htop u h w hwk hwJ'

open Classical in
/-- One permutation for each set `J` of positions: a permutation that moves
only the first `k` positions and puts `J` on the first `|J|` positions, if
there is one (there is one when `J` is contained in the first `k` positions;
only that case is used). -/
def selPerm (n k : ℕ) (J : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  if h : ∃ τ : Equiv.Perm (Fin n), FixesFrom k τ ∧ ∀ a : Fin n, (a : ℕ) < J.card ↔ τ a ∈ J
  then h.choose else 1

theorem selPerm_spec {k : ℕ} {J : Finset (Fin n)}
    (h : ∃ τ : Equiv.Perm (Fin n), FixesFrom k τ ∧ ∀ a : Fin n, (a : ℕ) < J.card ↔ τ a ∈ J) :
    FixesFrom k (selPerm n k J) ∧ ∀ a : Fin n, (a : ℕ) < J.card ↔ selPerm n k J a ∈ J := by
  unfold selPerm
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The permutations of one step: one for each subset of the first `k`
positions. -/
def stepPerms (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  ((univ.filter fun a : Fin n => (a : ℕ) < k).powerset).image (selPerm n k)

theorem card_stepPerms_le (n k : ℕ) : (stepPerms n k).card ≤ 2 ^ k := by
  unfold stepPerms
  refine card_image_le.trans ?_
  rw [card_powerset]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  refine (card_le_card_of_injOn (fun a : Fin n => (a : ℕ)) (t := range k) ?_ ?_).trans_eq
    (card_range k)
  · intro a ha
    exact mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp ha)).2)
  · intro a _ b _ h
    exact Fin.ext h

/-- One step: for every `g` and every `l ≤ k ≤ n`, some permutation of
`stepPerms n k` moves only the first `k` positions and puts `l` largest values
of `g` among them on the first `l` positions. -/
theorem exists_step (g : Fin n → ℝ) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ k) :
    ∃ τ ∈ stepPerms n k, FixesFrom k τ ∧ SortedAt g τ l k := by
  obtain ⟨J, τ, hJc, hτ, hiff, hJk, htop⟩ := exists_top g k hk l hl
  have hex : ∃ τ : Equiv.Perm (Fin n),
      FixesFrom k τ ∧ ∀ a : Fin n, (a : ℕ) < J.card ↔ τ a ∈ J := by
    refine ⟨τ, hτ, ?_⟩
    rw [hJc]
    exact hiff
  obtain ⟨hfix, hmem⟩ := selPerm_spec hex
  rw [hJc] at hmem
  refine ⟨selPerm n k J, ?_, hfix, ?_⟩
  · unfold stepPerms
    exact mem_image_of_mem _
      (mem_powerset.mpr fun a ha => mem_filter.mpr ⟨mem_univ _, hJk a ha⟩)
  · intro a b ha hb hbk
    have h1 : selPerm n k J a ∈ J := (hmem a).mp ha
    have h2 : selPerm n k J b ∉ J := fun h => absurd ((hmem b).mpr h) (not_lt.mpr hb)
    exact htop _ h1 _ (hfix.lt hbk) h2

/-- Products of step permutations along the scales `k, k/2, k/4, …`
(`f` steps). -/
def chainPerms (n : ℕ) : ℕ → ℕ → Finset (Equiv.Perm (Fin n))
  | 0, _ => {1}
  | f + 1, k => image₂ (fun τ σ => τ * σ) (stepPerms n k) (chainPerms n f (k / 2))

theorem card_chainPerms_le (n : ℕ) : ∀ f k : ℕ, (chainPerms n f k).card ≤ 4 ^ k := by
  intro f
  induction f with
  | zero =>
    intro k
    rw [chainPerms, card_singleton]
    exact Nat.one_le_pow _ _ (by norm_num)
  | succ f ih =>
    intro k
    rw [chainPerms]
    have h4 : 4 ^ (k / 2) ≤ 2 ^ k := by
      calc 4 ^ (k / 2) = (2 ^ 2) ^ (k / 2) := by norm_num
        _ = 2 ^ (2 * (k / 2)) := (pow_mul 2 2 (k / 2)).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le k 2)
    calc _ ≤ (stepPerms n k).card * (chainPerms n f (k / 2)).card := card_image₂_le _ _ _
      _ ≤ 2 ^ k * 4 ^ (k / 2) := Nat.mul_le_mul (card_stepPerms_le n k) (ih _)
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ h4
      _ = 4 ^ k := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]

/-- Along the scales `k, k/2, k/4, …`: some product of step permutations moves
only the first `k` positions and sorts `g` at every scale `k / 2^j`,
`1 ≤ j ≤ f`, within the first `k` positions. -/
theorem exists_chain : ∀ (f k : ℕ), k ≤ n → ∀ g : Fin n → ℝ,
    ∃ σ ∈ chainPerms n f k, FixesFrom k σ ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ f → SortedAt g σ (k / 2 ^ j) k := by
  intro f
  induction f with
  | zero =>
    intro k _ g
    refine ⟨1, ?_, fun i _ => Equiv.Perm.one_apply i, fun j h1 h0 => absurd h1 (by omega)⟩
    rw [chainPerms]
    exact mem_singleton_self _
  | succ f ih =>
    intro k hk g
    obtain ⟨τ, hτmem, hτfix, hτsort⟩ := exists_step g hk (Nat.div_le_self k 2)
    obtain ⟨σ, hσmem, hσfix, hσsort⟩ :=
      ih (k / 2) ((Nat.div_le_self k 2).trans hk) (fun i => g (τ i))
    refine ⟨τ * σ, ?_, ?_, ?_⟩
    · rw [chainPerms]
      exact mem_image₂_of_mem hτmem hσmem
    · exact hτfix.mul (hσfix.mono (Nat.div_le_self k 2))
    · intro j hj1 hjf
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hdiv : k / 2 ^ (j' + 1) = k / 2 / 2 ^ j' := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]
      refine hτsort.comp hσfix (Nat.div_le_self _ _) ?_
      rcases Nat.eq_zero_or_pos j' with h0 | h0
      · subst h0
        intro a b ha hb hbk
        rw [pow_zero, Nat.div_one] at ha hb
        omega
      · exact hσsort j' h0 (by omega)

/-- The family of permutations: for every `m ≤ n`, a first step among all `n`
positions followed by the chain along `m, m/2, m/4, …`. -/
def sortPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (range (n + 1)).biUnion fun m =>
    image₂ (fun τ σ => τ * σ) (stepPerms n n) (chainPerms n n m)

/-- `|sortPerms n| ≤ 16^n`. -/
theorem card_sortPerms_le (n : ℕ) : (sortPerms n).card ≤ 16 ^ n := by
  unfold sortPerms
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _m ∈ range (n + 1), 2 ^ n * 4 ^ n := by
        refine sum_le_sum fun m hm => ?_
        refine (card_image₂_le _ _ _).trans (Nat.mul_le_mul (card_stepPerms_le n n) ?_)
        exact (card_chainPerms_le n n m).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (mem_range.mp hm)))
    _ = (n + 1) * (2 ^ n * 4 ^ n) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 2 ^ n * (2 ^ n * 4 ^ n) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = 16 ^ n := by rw [show (16 : ℕ) = 2 * (2 * 4) from rfl, mul_pow, mul_pow]

/-- **The counting core of Lemma 5.4.** For every `g : Fin n → ℝ` and every
`m ≤ n` some `σ ∈ sortPerms n` sorts `g` at all the scales `m / 2^j`: the first
`m / 2^j` positions carry `m / 2^j` largest values of `g ∘ σ`. -/
theorem exists_mem_sortPerms (g : Fin n → ℝ) {m : ℕ} (hm : m ≤ n) :
    ∃ σ ∈ sortPerms n, ∀ j : ℕ, ∀ a b : Fin n,
      (a : ℕ) < m / 2 ^ j → m / 2 ^ j ≤ (b : ℕ) → g (σ b) ≤ g (σ a) := by
  obtain ⟨τ, hτmem, hτfix, hτsort⟩ := exists_step g (le_refl n) hm
  obtain ⟨σ, hσmem, hσfix, hσsort⟩ := exists_chain n m hm (fun i => g (τ i))
  refine ⟨τ * σ, ?_, ?_⟩
  · unfold sortPerms
    exact mem_biUnion.mpr
      ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm), mem_image₂_of_mem hτmem hσmem⟩
  · intro j a b ha hb
    rcases Nat.lt_or_ge n j with hj | hj
    · have h0 : m / 2 ^ j = 0 :=
        Nat.div_eq_of_lt (lt_of_le_of_lt hm (lt_trans hj Nat.lt_two_pow_self))
      rw [h0] at ha
      exact absurd ha (Nat.not_lt_zero _)
    · have hs : SortedAt (fun i => g (τ i)) σ (m / 2 ^ j) m := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          intro a b ha hb hbm
          rw [pow_zero, Nat.div_one] at ha hb
          omega
        · exact hσsort j h0 hj
      exact (hτsort.comp hσfix (Nat.div_le_self _ _) hs) a b ha hb b.isLt

end

end Tikhomirov.Lattice5
