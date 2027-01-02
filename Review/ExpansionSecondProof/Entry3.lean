module

public import Review.ExpansionSecondProof.Bridge

@[expose] public section

/-! # Independent letters 0, 1, −1: exposure of entries, blocks and rows -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]

/-- The coordinates in J are tested one by one against conditions chosen from the others,
together with an event on the others. -/
theorem expose_event {w : ι → R → ℝ} (hw : ∀ i, Law (w i)) (J : Finset ι)
    (G : (ι → R) → Prop) (T : (ι → R) → ι → R → Prop)
    (hG : ∀ A B, (∀ i ∉ J, A i = B i) → (G A ↔ G B))
    (hT : ∀ A B, (∀ i ∉ J, A i = B i) → T A = T B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A, G A → ∀ i ∈ J, mass (w i) (T A i) ≤ c) :
    mass (weight w) (fun A => G A ∧ ∀ i ∈ J, T A i (A i)) ≤ c ^ J.card * mass (weight w) G := by
  have key : ∀ K ⊆ J, mass (weight w) (fun A => G A ∧ ∀ i ∈ K, T A i (A i)) ≤
      c ^ K.card * mass (weight w) G := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _
      simp only [notMem_empty, false_imp_iff, implies_true, and_true, card_empty, pow_zero, one_mul]
      exact le_rfl
    | insert i K hi ih =>
      intro hK
      have hiJ := hK (mem_insert_self i K)
      have hKJ : K ⊆ J := (subset_insert i K).trans hK
      have hupd (A : ι → R) (y : R) : ∀ j ∉ J, update A i y j = A j := fun j hj =>
        update_of_ne (fun e => hj (by rw [e]; exact hiJ)) _ _
      have h₁ := mass_fresh hw i (fun A => G A ∧ ∀ j ∈ K, T A j (A j)) (fun A => T A i)
        (fun A y => by
          rw [hG _ _ (hupd A y), hT _ _ (hupd A y)]
          refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
          rw [update_of_ne (fun e => hi (by rw [← e]; exact hj))])
        (fun A y => by rw [hT _ _ (hupd A y)]) (fun A hA => h A hA.1 i hiJ)
      rw [card_insert_of_notMem hi, pow_succ]
      calc _ ≤ mass (weight w) (fun A => (G A ∧ ∀ j ∈ K, T A j (A j)) ∧ T A i (A i)) :=
            mass_mono (Law.weight hw).nonneg fun A hA =>
              ⟨⟨hA.1, fun j hj => hA.2 j (mem_insert_of_mem hj)⟩, hA.2 i (mem_insert_self i K)⟩
        _ ≤ c * mass (weight w) (fun A => G A ∧ ∀ j ∈ K, T A j (A j)) := h₁
        _ ≤ c * (c ^ K.card * mass (weight w) G) := mul_le_mul_of_nonneg_left (ih hKJ) hc
        _ = _ := by ring
  exact key J subset_rfl

/-- A bound for every fixed value off a block bounds the whole probability. -/
theorem mass_block {w : ι → R → ℝ} (hw : ∀ i, Law (w i)) (I : Finset ι) (E : (ι → R) → Prop)
    {c : ℝ} (h : ∀ y : {i // i ∉ I} → R, mass (weight fun i : {i // i ∈ I} => w i)
      (fun x => E fun i => if hi : i ∈ I then x ⟨i, hi⟩ else y ⟨i, hi⟩) ≤ c) :
    mass (weight w) E ≤ c := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ : ι => R)
  have hlawc := Law.weight (ι := {i // i ∉ I}) fun i => hw i
  have hsplit (A : ι → R) : weight w A =
      weight (fun i : {i // i ∈ I} => w i) (e A).1 * weight (fun i : {i // i ∉ I} => w i) (e A).2 := by
    unfold weight
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)]
    congr 1
    exact prod_congr (by ext; simp) fun _ _ => rfl
  have h₁ : mass (weight w) E = ∑ z : ({i // i ∈ I} → R) × ({i // i ∉ I} → R),
      weight (fun i : {i // i ∉ I} => w i) z.2 *
        (if E (fun i => if hi : i ∈ I then z.1 ⟨i, hi⟩ else z.2 ⟨i, hi⟩) then
          weight (fun i : {i // i ∈ I} => w i) z.1 else 0) := by
    unfold mass
    rw [← e.sum_comp]
    refine sum_congr rfl fun A _ => ?_
    have hA : (fun i => if hi : i ∈ I then (e A).1 ⟨i, hi⟩ else (e A).2 ⟨i, hi⟩) = A := by
      funext i; by_cases hi : i ∈ I <;> simp [e, hi, Equiv.piEquivPiSubtypeProd]
    rw [hA, hsplit]
    split
    · rw [mul_comm]
    · rw [mul_zero]
  rw [h₁, Fintype.sum_prod_type, sum_comm]
  calc _ = ∑ y : {i // i ∉ I} → R, weight (fun i : {i // i ∉ I} => w i) y *
        mass (weight fun i : {i // i ∈ I} => w i)
          (fun x => E fun i => if hi : i ∈ I then x ⟨i, hi⟩ else y ⟨i, hi⟩) := by
        refine sum_congr rfl fun y _ => ?_
        unfold mass; rw [mul_sum]
    _ ≤ ∑ y : {i // i ∉ I} → R, weight (fun i : {i // i ∉ I} => w i) y * c :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hlawc.nonneg y)
    _ = c := by rw [← sum_mul, hlawc.sum_one, one_mul]

/-- Relabelling the coordinates. -/
theorem mass_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (l : R → ℝ)
    (E : (ι → R) → Prop) :
    mass (weight fun _ : κ => l) (fun A => E (A ∘ e.symm)) = mass (weight fun _ : ι => l) E := by
  unfold mass
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl R))
    (fun B => if E B then weight (fun _ : ι => l) B else 0)]
  refine sum_congr rfl fun A _ => ?_
  have h₁ : (Equiv.arrowCongr e (Equiv.refl R)) A = A ∘ e.symm := rfl
  have h₂ : weight (fun _ : ι => l) (A ∘ e.symm) = weight (fun _ : κ => l) A := by
    unfold weight
    exact Equiv.prod_comp e.symm fun i => l (A i)
  rw [h₁, h₂]

/-- Arrays of rows as functions on the entries. -/
theorem mass_uncurry {κ : Type} [Fintype κ] [DecidableEq κ] (l : R → ℝ)
    (E : (ι → κ → R) → Prop) :
    mass (weight fun _ : ι => weight fun _ : κ => l) E =
      mass (weight fun _ : ι × κ => l) (fun A => E fun i j => A (i, j)) := by
  unfold mass
  rw [← Equiv.sum_comp (Equiv.curry ι κ R)
    (fun x => if E x then weight (fun _ : ι => weight fun _ : κ => l) x else 0)]
  refine sum_congr rfl fun A _ => ?_
  have h : weight (fun _ : ι => weight fun _ : κ => l) (Equiv.curry ι κ R A) =
      weight (fun _ : ι × κ => l) A := by
    unfold weight
    rw [Fintype.prod_prod_type]; rfl
  rw [h]; rfl

/-- Exchange of rows and columns. -/
theorem mass_flip {κ : Type} [Fintype κ] [DecidableEq κ] (l : R → ℝ) (E : (κ → ι → R) → Prop) :
    mass (weight fun _ : ι => weight fun _ : κ => l) (fun x => E fun j i => x i j) =
      mass (weight fun _ : κ => weight fun _ : ι => l) E := by
  rw [mass_uncurry, mass_uncurry]
  exact mass_reindex (Equiv.prodComm ι κ) l fun A => E fun j i => A (j, i)

/-- An event on all rows but one. -/
theorem mass_drop {m : ℕ} {p : R → ℝ} (hp : Law p) (i : Fin (m+1)) (E : (Fin m → R) → Prop) :
    mass (weight fun _ : Fin (m+1) => p) (fun A => E fun a => A (i.succAbove a)) =
      mass (weight fun _ : Fin m => p) E := by
  unfold mass
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => R) i)
    (fun A => if E (fun a => A (i.succAbove a)) then weight (fun _ : Fin (m+1) => p) A else 0),
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  have h₁ (r : R) : (fun a => Fin.insertNthEquiv (fun _ => R) i (r, B) (i.succAbove a)) = B := by
    funext a; simp [Fin.insertNthEquiv]
  have h₂ (r : R) : weight (fun _ : Fin (m+1) => p) (Fin.insertNthEquiv (fun _ => R) i (r, B)) =
      p r * weight (fun _ : Fin m => p) B := by
    unfold weight
    rw [Fin.prod_univ_succAbove _ i]
    simp [Fin.insertNthEquiv]
  simp only [h₁, h₂]
  by_cases h : E B
  · simp only [h, ite_true]
    rw [← sum_mul, hp.sum_one, one_mul]
  · simp [h]

/-! ## The letter law -/

theorem law3 {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) : Law (entry3 ρ δ) where
  nonneg a := by
    have := abs_le.mp hδ
    fin_cases a
    · exact hρ
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  sum_one := by simp [entry3, Fin.sum_univ_three]; ring

/-- The laws within distance w of the fair signs. -/
def Win (w ρ δ : ℝ) : Prop := 0 ≤ ρ ∧ ρ ≤ w ∧ |δ| ≤ w

theorem Win.law {w ρ δ : ℝ} (h : Win w ρ δ) (hw : w ≤ 1/2) : Law (entry3 ρ δ) :=
  law3 h.1 (by linarith [h.2.1]) (h.2.2.trans hw)

theorem Win.mono {w w' ρ δ : ℝ} (h : Win w ρ δ) (hw : w ≤ w') : Win w' ρ δ :=
  ⟨h.1, h.2.1.trans hw, h.2.2.trans hw⟩

theorem Win.letter_le {w ρ δ : ℝ} (h : Win w ρ δ) (hw : w ≤ 1/2) (a : Fin 3) :
    entry3 ρ δ a ≤ 1/2 + w := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₄ := abs_le.mp h₃
  fin_cases a
  · change ρ ≤ _; linarith
  · change (1-ρ)*(1/2+δ) ≤ _; nlinarith
  · change (1-ρ)*(1/2-δ) ≤ _; nlinarith

variable {m N : ℕ}

/-- The value of an integral row on a word. -/
def dot3 (z : Fin m → ℤ) (y : Fin m → Fin 3) : ℤ := ∑ i, z i * letter3 (y i)

theorem letter3_injective : Injective letter3 := by decide

theorem dot3_update (z : Fin m → ℤ) (y : Fin m → Fin 3) (j : Fin m) (a : Fin 3) :
    dot3 z (update y j a) = dot3 z y + z j * (letter3 a - letter3 (y j)) := by
  have h (i : Fin m) : z i * letter3 (update y j a i) =
      z i * letter3 (y i) + if i = j then z j * (letter3 a - letter3 (y j)) else 0 := by
    by_cases h : i = j
    · rw [h, update_self, ite_eq_left rfl]; ring
    · rw [update_of_ne h, ite_eq_right h, add_zero]
  unfold dot3
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem prob3_eq_mass (ρ δ : ℝ) (E : (Fin N → Fin m → Fin 3) → Prop) :
    prob3 m N ρ δ E = mass (weight fun _ : Fin N => weight fun _ : Fin m => entry3 ρ δ) E := rfl

/-- At most one letter works, so its mass bounds the event. -/
theorem mass_single {l : Fin 3 → ℝ} {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c) (E : Fin 3 → Prop)
    (h : ∀ a b, E a → E b → a = b) : mass l E ≤ c := by
  by_cases hex : ∃ a, E a
  · obtain ⟨a₀, h₀⟩ := hex
    refine le_trans (le_of_eq ?_) (hc a₀)
    unfold mass
    exact (sum_eq_single a₀ (fun a _ ha => ite_eq_right fun h' => ha (h a a₀ h' h₀))
      fun h' => absurd (mem_univ _) h').trans (ite_eq_left h₀)
  · refine le_trans (le_of_eq ?_) hc₀
    exact sum_eq_zero fun a _ => ite_eq_right fun h' => hex ⟨a, h'⟩

/-- A nonzero test costs at most one letter at every value. -/
theorem mass_dot3_le {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (hc₀ : 0 ≤ c)
    (z : Fin m → ℤ) (hz : z ≠ 0) (t : ℤ) :
    mass (weight fun _ : Fin m => l) (fun y => dot3 z y = t) ≤ c := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have h := mass_fresh (fun _ : Fin m => hl) j (fun _ => True)
    (fun A a => dot3 z (update A j a) = t)
    (fun _ _ => Iff.rfl) (fun A y => by funext a; rw [update_idem]) (c := c)
    fun A _ => mass_single hc hc₀ _ fun a b ha hb => by
      rw [dot3_update] at ha hb
      have : z j * (letter3 a - letter3 b) = 0 := by linear_combination ha - hb
      exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hj))
  simp only [true_and, update_eq_self] at h
  refine h.trans ?_
  have := mass_le_one (Law.weight fun _ : Fin m => hl) fun _ => True
  nlinarith

end FiniteMath.SecondTerm
end
