module

public import Review.CubeSectionThresholdProof.ThresholdBase
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! # Circuits of bounded depth and size

`Decides N h e P`: a circuit of depth at most `h` and size at most `N^e` accepts exactly the inputs
with the property `P`. For `N ≥ 2` this is closed under NOT, under AND and OR of at most `N^c`
arguments, and under every Boolean function of `n` arguments, written as the OR over its true points
of the AND of `n` literals (depth three). The exponents grow by amounts that depend only on `c` and
`n`. Also: the number of sets of at most `w` elements of `Fin k` is at most `N^(2w)` for `k ≤ N`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

variable {ι : Type} {N : ℕ}

/-- Some circuit of depth at most `h` and size at most `N^e` accepts exactly the inputs with `P`. -/
def Decides (N h e : ℕ) (P : (ι → Bool) → Prop) : Prop :=
  ∃ C : Circuit ι, C.depth ≤ h ∧ C.size ≤ N ^ e ∧ ∀ z, C.eval z = true ↔ P z

theorem pow_succ_ge (hN : 2 ≤ N) (a : ℕ) : N ^ a + 1 ≤ N ^ (a + 1) := by
  have h1 : 1 ≤ N ^ a := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

theorem Decides.mono {h e h' e' : ℕ} {P : (ι → Bool) → Prop} (hN : 1 ≤ N) (d : Decides N h e P)
    (hh : h ≤ h') (he : e ≤ e') : Decides N h' e' P := by
  obtain ⟨C, hd, hs, hC⟩ := d
  exact ⟨C, hd.trans hh, hs.trans (Nat.pow_le_pow_right hN he), hC⟩

theorem Decides.congr {h e : ℕ} {P Q : (ι → Bool) → Prop} (d : Decides N h e P)
    (hPQ : ∀ z, P z ↔ Q z) : Decides N h e Q := by
  obtain ⟨C, hd, hs, hC⟩ := d
  exact ⟨C, hd, hs, fun z => (hC z).trans (hPQ z)⟩

theorem decides_input (i : ι) : Decides N 0 0 (fun z => z i = true) :=
  ⟨.input i, by simp [Circuit.depth], by simp [Circuit.size], fun z => by simp [Circuit.eval]⟩

theorem decides_true (hN : 1 ≤ N) : Decides N 1 1 (fun _ : ι → Bool => True) :=
  ⟨.and 0 Fin.elim0, by simp [Circuit.depth], by simpa [Circuit.size] using hN,
    fun z => by simp [Circuit.eval]⟩

theorem decides_false (hN : 1 ≤ N) : Decides N 1 1 (fun _ : ι → Bool => False) :=
  ⟨.or 0 Fin.elim0, by simp [Circuit.depth], by simpa [Circuit.size] using hN,
    fun z => by simp [Circuit.eval]⟩

theorem Decides.not {h e : ℕ} {P : (ι → Bool) → Prop} (hN : 2 ≤ N) (d : Decides N h e P) :
    Decides N (h + 1) (e + 1) (fun z => ¬ P z) := by
  obtain ⟨C, hd, hs, hC⟩ := d
  refine ⟨.not C, ?_, ?_, fun z => ?_⟩
  · simp only [Circuit.depth]; omega
  · simp only [Circuit.size]; have := pow_succ_ge hN e; omega
  · simp only [Circuit.eval]
    rw [← hC z]
    cases C.eval z <;> simp

/-- AND of `n ≤ N^c` arguments. -/
theorem decides_allFin (hN : 2 ≤ N) {h e n c : ℕ} (hn : n ≤ N ^ c) {Q : Fin n → (ι → Bool) → Prop}
    (hQ : ∀ i, Decides N h e (Q i)) : Decides N (h + 1) (e + c + 1) (fun z => ∀ i, Q i z) := by
  choose C hd hs hC using hQ
  refine ⟨.and n C, ?_, ?_, ?_⟩
  · simp only [Circuit.depth]
    have : (univ.sup fun i => (C i).depth) ≤ h := Finset.sup_le fun i _ => hd i
    omega
  · simp only [Circuit.size]
    have h1 : ∑ i, (C i).size ≤ n * N ^ e := by
      calc ∑ i, (C i).size ≤ ∑ _i : Fin n, N ^ e := sum_le_sum fun i _ => hs i
        _ = n * N ^ e := by simp
    have h2 : n * N ^ e ≤ N ^ (e + c) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hn
    have h3 := pow_succ_ge hN (e + c)
    omega
  · intro z
    simp only [Circuit.eval, decide_eq_true_eq]
    exact forall_congr' fun i => hC i z

/-- OR of `n ≤ N^c` arguments. -/
theorem decides_anyFin (hN : 2 ≤ N) {h e n c : ℕ} (hn : n ≤ N ^ c) {Q : Fin n → (ι → Bool) → Prop}
    (hQ : ∀ i, Decides N h e (Q i)) : Decides N (h + 1) (e + c + 1) (fun z => ∃ i, Q i z) := by
  choose C hd hs hC using hQ
  refine ⟨.or n C, ?_, ?_, ?_⟩
  · simp only [Circuit.depth]
    have : (univ.sup fun i => (C i).depth) ≤ h := Finset.sup_le fun i _ => hd i
    omega
  · simp only [Circuit.size]
    have h1 : ∑ i, (C i).size ≤ n * N ^ e := by
      calc ∑ i, (C i).size ≤ ∑ _i : Fin n, N ^ e := sum_le_sum fun i _ => hs i
        _ = n * N ^ e := by simp
    have h2 : n * N ^ e ≤ N ^ (e + c) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hn
    have h3 := pow_succ_ge hN (e + c)
    omega
  · intro z
    simp only [Circuit.eval, decide_eq_true_eq]
    exact exists_congr fun i => hC i z

/-- AND over a finite set of at most `N^c` elements. -/
theorem decides_all (hN : 2 ≤ N) {α : Type} {h e c : ℕ} (s : Finset α) (hs : #s ≤ N ^ c)
    {P : α → (ι → Bool) → Prop} (hP : ∀ a ∈ s, Decides N h e (P a)) :
    Decides N (h + 1) (e + c + 1) (fun z => ∀ a ∈ s, P a z) := by
  have := decides_allFin hN hs (Q := fun i z => P (s.equivFin.symm i) z)
    (fun i => hP _ (s.equivFin.symm i).2)
  refine this.congr fun z => ⟨fun H a ha => ?_, fun H i => H _ (s.equivFin.symm i).2⟩
  simpa using H (s.equivFin ⟨a, ha⟩)

/-- OR over a finite set of at most `N^c` elements. -/
theorem decides_any (hN : 2 ≤ N) {α : Type} {h e c : ℕ} (s : Finset α) (hs : #s ≤ N ^ c)
    {P : α → (ι → Bool) → Prop} (hP : ∀ a ∈ s, Decides N h e (P a)) :
    Decides N (h + 1) (e + c + 1) (fun z => ∃ a ∈ s, P a z) := by
  have := decides_anyFin hN hs (Q := fun i z => P (s.equivFin.symm i) z)
    (fun i => hP _ (s.equivFin.symm i).2)
  refine this.congr fun z => ⟨fun ⟨i, hi⟩ => ⟨_, (s.equivFin.symm i).2, hi⟩, fun ⟨a, ha, H⟩ => ?_⟩
  exact ⟨s.equivFin ⟨a, ha⟩, by simpa using H⟩

theorem Decides.and {h e : ℕ} {P Q : (ι → Bool) → Prop} (hN : 2 ≤ N) (dP : Decides N h e P)
    (dQ : Decides N h e Q) : Decides N (h + 1) (e + 2) (fun z => P z ∧ Q z) := by
  have := decides_allFin hN (n := 2) (c := 1) (by simpa using hN) (Q := ![P, Q])
    (Fin.forall_fin_two.2 ⟨dP, dQ⟩)
  exact this.congr fun z => by simp [Fin.forall_fin_two]

theorem Decides.or {h e : ℕ} {P Q : (ι → Bool) → Prop} (hN : 2 ≤ N) (dP : Decides N h e P)
    (dQ : Decides N h e Q) : Decides N (h + 1) (e + 2) (fun z => P z ∨ Q z) := by
  have := decides_anyFin hN (n := 2) (c := 1) (by simpa using hN) (Q := ![P, Q])
    (Fin.forall_fin_two.2 ⟨dP, dQ⟩)
  exact this.congr fun z => by simp [Fin.exists_fin_two]

theorem decides_ite {h e : ℕ} (c : Prop) [Decidable c] {P Q : (ι → Bool) → Prop}
    (h1 : c → Decides N h e P) (h2 : ¬ c → Decides N h e Q) :
    Decides N h e (fun z => if c then P z else Q z) := by
  by_cases hc : c
  · exact (h1 hc).congr fun z => by simp [hc]
  · exact (h2 hc).congr fun z => by simp [hc]

theorem le_pow_self (hN : 2 ≤ N) (n : ℕ) : n ≤ N ^ n :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hN n)

/-- A Boolean function `g` of at most `n` arguments, as an OR of ANDs of literals. -/
theorem decides_comb (hN : 2 ≤ N) {κ : Type} [Fintype κ] {n h e : ℕ} (hκ : Fintype.card κ ≤ n)
    (g : (κ → Bool) → Bool) {Q : κ → (ι → Bool) → Bool}
    (hQ : ∀ i, Decides N h e (fun z => Q i z = true)) :
    Decides N (h + 3) (e + 2 * n + 3) (fun z => g (fun i => Q i z) = true) := by
  have hN1 : 1 ≤ N := by omega
  have hlit : ∀ (β : κ → Bool) i, Decides N (h + 1) (e + 1)
      (fun z => if β i = true then Q i z = true else ¬ Q i z = true) := fun β i =>
    decides_ite _ (fun _ => (hQ i).mono hN1 (by omega) (by omega)) (fun _ => (hQ i).not hN)
  have hterm : ∀ β : κ → Bool, Decides N (h + 2) (e + 1 + n + 1)
      (fun z => ∀ i ∈ (univ : Finset κ), if β i = true then Q i z = true else ¬ Q i z = true) :=
    fun β => decides_all hN univ (by rw [card_univ]; exact hκ.trans (le_pow_self hN n))
      fun i _ => hlit β i
  have hcard : #(univ.filter fun β : κ → Bool => g β = true) ≤ N ^ n := by
    calc _ ≤ #(univ : Finset (κ → Bool)) := card_filter_le _ _
      _ = 2 ^ Fintype.card κ := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hκ
      _ ≤ N ^ n := Nat.pow_le_pow_left hN n
  have := decides_any hN _ hcard fun β _ => hterm β
  refine (this.mono hN1 (by omega) (by omega)).congr fun z => ?_
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨β, hg, hβ⟩
    have hb : β = fun i => Q i z := by
      funext i
      have := hβ i
      cases hx : β i <;> cases hy : Q i z <;> simp_all
    rw [← hb]
    exact hg
  · intro hg
    exact ⟨fun i => Q i z, hg, fun i => by cases hq : Q i z <;> simp [hq]⟩

/-- The sets of at most `w` elements of `Fin k`. -/
def smallSets (k w : ℕ) : Finset (Finset (Fin k)) := univ.filter fun Y => #Y ≤ w

theorem card_smallSets {k w : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) : #(smallSets k w) ≤ N ^ (2 * w) := by
  have hsub : smallSets k w ⊆ (range (w + 1)).biUnion fun i => powersetCard i univ := by
    intro Y hY
    simp only [smallSets, mem_filter, mem_univ, true_and] at hY
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨#Y, by omega, subset_univ _, rfl⟩
  calc #(smallSets k w) ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range (w + 1), #(powersetCard i (univ : Finset (Fin k))) := card_biUnion_le
    _ ≤ ∑ _i ∈ range (w + 1), N ^ w := by
        refine sum_le_sum fun i hi => ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        have hi' : i ≤ w := by simp at hi; omega
        calc k.choose i ≤ k ^ i := Nat.choose_le_pow k i
          _ ≤ N ^ i := Nat.pow_le_pow_left hk i
          _ ≤ N ^ w := Nat.pow_le_pow_right (by omega) hi'
    _ = (w + 1) * N ^ w := by simp
    _ ≤ N ^ w * N ^ w :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hN w)))
    _ = N ^ (2 * w) := by ring

end FiniteMath.Verification.CubeSectionThresholds.Thr
