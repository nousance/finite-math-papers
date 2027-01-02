module

public import Review.CorankLowProof.Basic
public import Review.CorankLowProof.Surjections

@[expose] public section

/-! # Counting arrays by their row types -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {m n p : ℕ}

/-- The descriptions of an array: the type of each row, its sign, and the representatives. -/
abbrev Desc (m n p : ℕ) := (Fin m → Fin p) × (Fin m → Bool) × (Fin p → Fin n → Bool)

def Desc.arr (d : Desc m n p) : Rows m n := build d.1 d.2.1 d.2.2

/-- Exchange the types and change their signs. -/
def move (g : Equiv.Perm (Fin p) × (Fin p → Bool)) (V : Fin p → Fin n → Bool) : Fin p → Fin n → Bool :=
  fun a j => xor (g.2 a) (V (g.1 a) j)

def act (g : Equiv.Perm (Fin p) × (Fin p → Bool)) (d : Desc m n p) : Desc m n p :=
  (g.1.symm ∘ d.1, fun i => xor (d.2.1 i) (g.2 (g.1.symm (d.1 i))), move g d.2.2)

theorem act_arr (g : Equiv.Perm (Fin p) × (Fin p → Bool)) (d : Desc m n p) :
    (act g d).arr = d.arr := by
  funext i j
  change xor (xor (d.2.1 i) (g.2 (g.1.symm (d.1 i))))
    (xor (g.2 (g.1.symm (d.1 i))) (d.2.2 (g.1 (g.1.symm (d.1 i))) j)) = xor (d.2.1 i) (d.2.2 (d.1 i) j)
  rw [Equiv.apply_symm_apply]
  cases d.2.1 i <;> cases g.2 (g.1.symm (d.1 i)) <;> simp

theorem act_inj {d : Desc m n p} (hd : Function.Surjective d.1) :
    Function.Injective fun g => act g d := by
  rintro ⟨σ, e⟩ ⟨τ, k⟩ h
  have h1 := congrFun (congrArg Prod.fst h)
  have h2 := congrFun (congrArg (fun d => d.2.1) h)
  have st : σ = τ := by
    have : σ.symm = τ.symm := Equiv.ext fun a => by
      obtain ⟨i, rfl⟩ := hd a
      exact h1 i
    rw [← Equiv.symm_symm σ, this, Equiv.symm_symm]
  subst st
  refine Prod.ext rfl (funext fun a => ?_)
  obtain ⟨i, hi⟩ := hd (σ a)
  have h2 := h2 i
  change xor (d.2.1 i) (e (σ.symm (d.1 i))) = xor (d.2.1 i) (k (σ.symm (d.1 i))) at h2
  rw [hi, Equiv.symm_apply_apply] at h2
  simpa using h2

/-- The descriptions with representatives in `Q`. -/
def descs (m : ℕ) (Q : Finset (Fin p → Fin n → Bool)) : Finset (Desc m n p) :=
  (univ.filter fun f : Fin m → Fin p => Function.Surjective f) ×ˢ (univ ×ˢ Q)

theorem descs_card (m : ℕ) (Q : Finset (Fin p → Fin n → Bool)) :
    #(descs m Q) = p.factorial * Nat.stirlingSecond m p * (2^m * #Q) := by
  rw [descs, card_product, card_product, ← onto_eq]
  simp [onto]

/-- The arrays with representatives in `Q`. -/
def fam (m : ℕ) (Q : Finset (Fin p → Fin n → Bool)) : Finset (Rows m n) := (descs m Q).image Desc.arr

theorem mem_fam {Q : Finset (Fin p → Fin n → Bool)} {x : Rows m n} :
    x ∈ fam m Q ↔ ∃ f s, ∃ V ∈ Q, Function.Surjective f ∧ x = build f s V := by
  simp only [fam, descs, mem_image, mem_product, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, s, V⟩, ⟨hf, hV⟩, rfl⟩
    exact ⟨f, s, V, hV, hf, rfl⟩
  · rintro ⟨f, s, V, hV, hf, rfl⟩
    exact ⟨⟨f, s, V⟩, ⟨hf, hV⟩, rfl⟩

def Closed (Q : Finset (Fin p → Fin n → Bool)) : Prop := ∀ V ∈ Q, ∀ g, move g V ∈ Q

theorem group_card (p : ℕ) :
    #(univ : Finset (Equiv.Perm (Fin p) × (Fin p → Bool))) = p.factorial * 2^p := by
  simp [Fintype.card_perm]

theorem act_mem {Q : Finset (Fin p → Fin n → Bool)} (hQ : Closed Q) {d : Desc m n p}
    (hd : d ∈ descs m Q) (g) : act g d ∈ descs m Q := by
  simp only [descs, mem_product, mem_filter, mem_univ, true_and] at hd ⊢
  exact ⟨g.1.symm.surjective.comp hd.1, hQ _ hd.2 g⟩

theorem fam_upper {Q : Finset (Fin p → Fin n → Bool)} (hQ : Closed Q) :
    #(fam m Q) * 2^p ≤ Nat.stirlingSecond m p * (2^m * #Q) := by
  have h : #(fam m Q) * (p.factorial * 2^p) ≤ #(descs m Q) := by
    rw [card_eq_sum_card_fiberwise (f := Desc.arr) (t := fam m Q)
      (fun d hd => mem_image_of_mem _ hd), ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
    rw [← group_card, ← card_image_of_injective _
      (act_inj (mem_filter.1 (mem_product.1 hd).1).2)]
    refine card_le_card fun z hz => ?_
    obtain ⟨g, -, rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨act_mem hQ hd g, act_arr g d⟩
  rw [descs_card] at h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos p)
  linarith

theorem xor_solve {a b c d : Bool} (h : xor a b = xor c d) : b = xor (xor a c) d := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two descriptions of an array with distinct types differ by an exchange. -/
theorem act_all {d d' : Desc m n p} (hn : 0 < n) (hd : Function.Surjective d.1)
    (hd' : Function.Surjective d'.1) (dd : Distinct d.2.2) (dd' : Distinct d'.2.2)
    (h : d'.arr = d.arr) : ∃ g, act g d = d' := by
  obtain ⟨f, s, V⟩ := d
  obtain ⟨f', s', V'⟩ := d'
  have row (i j) : xor (s' i) (V' (f' i) j) = xor (s i) (V (f i) j) := congrFun (congrFun h i) j
  have key (i i') : f' i = f' i' ↔ f i = f i' := by
    have a : Same (V' (f' i)) (V (f i)) := same_iff.2 ⟨xor (s' i) (s i), fun j => xor_solve (row i j)⟩
    have b : Same (V' (f' i')) (V (f i')) := same_iff.2 ⟨xor (s' i') (s i'), fun j => xor_solve (row i' j)⟩
    constructor
    · intro e
      exact dd _ _ (a.symm.trans (e ▸ b))
    · intro e
      exact dd' _ _ (a.trans (e ▸ b.symm))
  choose u hu using hd'
  change ∀ a, f' (u a) = a at hu
  have inj : Function.Injective fun a => f (u a) := fun a b e => by
    have := (key _ _).2 e
    rwa [hu, hu] at this
  let σ : Equiv.Perm (Fin p) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  have hσ (a) : σ a = f (u a) := rfl
  have ff (i) : σ (f' i) = f i := by rw [hσ, ← key, hu]
  let e : Fin p → Bool := fun a => xor (s' (u a)) (s (u a))
  have hV (a j) : V' a j = xor (e a) (V (σ a) j) := by
    have := row (u a) j
    rw [hu] at this
    exact xor_solve this
  refine ⟨(σ, e), Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (funext fun a => funext fun j => (hV a j).symm))⟩
  · change σ.symm (f i) = f' i
    rw [← ff, Equiv.symm_apply_apply]
  · change xor (s i) (e (σ.symm (f i))) = s' i
    have := row i ⟨0, hn⟩
    rw [hV, ff] at this
    rw [← ff, Equiv.symm_apply_apply]
    revert this
    generalize V (f i) ⟨0, hn⟩ = v
    generalize s i = a
    generalize s' i = b
    generalize e (f' i) = c
    cases a <;> cases b <;> cases c <;> cases v <;> decide

theorem fam_lower (hn : 0 < n) {Q : Finset (Fin p → Fin n → Bool)} (hQ : ∀ V ∈ Q, Distinct V) :
    Nat.stirlingSecond m p * (2^m * #Q) ≤ #(fam m Q) * 2^p := by
  have h : #(descs m Q) ≤ #(fam m Q) * (p.factorial * 2^p) := by
    rw [card_eq_sum_card_fiberwise (f := Desc.arr) (t := fam m Q)
      (fun d hd => mem_image_of_mem _ hd), ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
    rw [← group_card]
    refine (card_le_card (t := univ.image fun g => act g d) fun z hz => ?_).trans card_image_le
    obtain ⟨hz, e⟩ := mem_filter.1 hz
    have a := mem_product.1 hd
    have b := mem_product.1 hz
    obtain ⟨g, hg⟩ := act_all hn (mem_filter.1 a.1).2 (mem_filter.1 b.1).2
      (hQ _ (mem_product.1 a.2).2) (hQ _ (mem_product.1 b.2).2) e
    exact mem_image.2 ⟨g, mem_univ _, hg⟩
  rw [descs_card] at h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos p)
  linarith

end CorankLow
