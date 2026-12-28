module

public import Review.CubeSectionLanguageProof.CocloneStatement

@[expose] public section

/-! # Post's classification: clones that contain a conjunction

A clone on `{0,1}` that contains `x ∧ y`, but neither `maj` nor `x + y + z`, lies in `S₁³` or in `E`.
If it is not contained in `S₁³`, it has a ternary operation with the value one at `011`, `101` and
`110`. Its values at `000` and `111` give `maj`, `x + y + z`, `¬` or the constant one. With `∧` and the
constant one, every operation that is not constant is monotone, and its ones are closed under `∧`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones.Post

open Finset
open scoped Classical

theorem z01 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem ne0 {a : ZMod 2} (h : a ≠ 0) : a = 1 := (z01 a).resolve_left h
theorem ne1 {a : ZMod 2} (h : a ≠ 1) : a = 0 := (z01 a).resolve_right h
theorem oneone : (1 : ZMod 2) + 1 = 0 := by decide

variable {C : ∀ m, Set (Operation m)}

/-- `b`, a function of two arguments, is a binary operation of `C`. -/
def In2 (C : ∀ m, Set (Operation m)) (b : ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  (fun x : Fin 2 → ZMod 2 => b (x 0) (x 1)) ∈ C 2

/-- `t`, a function of three arguments, is a ternary operation of `C`. -/
def In3 (C : ∀ m, Set (Operation m)) (t : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  (fun x : Fin 3 → ZMod 2 => t (x 0) (x 1) (x 2)) ∈ C 3

theorem comp2 (hC : IsClone C) {b} (hb : In2 C b) {m : ℕ} {g h : Operation m} (hg : g ∈ C m)
    (hh : h ∈ C m) : (fun x => b (g x) (h x)) ∈ C m :=
  hC.comp _ ![g, h] hb (by intro i; fin_cases i <;> assumption)

theorem comp3 (hC : IsClone C) {t} (ht : In3 C t) {m : ℕ} {g h k : Operation m} (hg : g ∈ C m)
    (hh : h ∈ C m) (hk : k ∈ C m) : (fun x => t (g x) (h x) (k x)) ∈ C m :=
  hC.comp _ ![g, h, k] ht (by intro i; fin_cases i <;> assumption)

/-- A function with the values of a binary operation of `C` is an operation of `C`. -/
theorem in2_congr {b b'} (h : ∀ a c, b a c = b' a c) (hb : In2 C b) : In2 C b' := by
  have : b = b' := funext fun a => funext fun c => h a c
  exact this ▸ hb

/-- A ternary operation of `C` with the values of `maj` is `maj`. -/
theorem maj_of (_ : IsClone C) {t} (ht : In3 C t)
    (h : t 0 0 0 = 0 ∧ t 1 1 1 = 1 ∧ t 0 1 1 = 1 ∧ t 1 0 1 = 1 ∧ t 1 1 0 = 1 ∧
      t 1 0 0 = 0 ∧ t 0 1 0 = 0 ∧ t 0 0 1 = 0) : maj ∈ C 3 := by
  obtain ⟨h0, h7, h3, h5, h6, h1, h2, h4⟩ := h
  have : maj = fun x : Fin 3 → ZMod 2 => t (x 0) (x 1) (x 2) := by
    funext x
    simp only [maj]
    rcases z01 (x 0) with a | a <;> rcases z01 (x 1) with b | b <;> rcases z01 (x 2) with c | c <;>
      simp [a, b, c, *]
  rw [this]; exact ht

/-- A ternary operation of `C` with the values of `x + y + z` is `x + y + z`. -/
theorem min_of (_ : IsClone C) {t} (ht : In3 C t)
    (h : t 0 0 0 = 0 ∧ t 1 1 1 = 1 ∧ t 0 1 1 = 0 ∧ t 1 0 1 = 0 ∧ t 1 1 0 = 0 ∧
      t 1 0 0 = 1 ∧ t 0 1 0 = 1 ∧ t 0 0 1 = 1) : minority ∈ C 3 := by
  obtain ⟨h0, h7, h3, h5, h6, h1, h2, h4⟩ := h
  have : minority = fun x : Fin 3 → ZMod 2 => t (x 0) (x 1) (x 2) := by
    funext x
    simp only [minority]
    rcases z01 (x 0) with a | a <;> rcases z01 (x 1) with b | b <;> rcases z01 (x 2) with c | c <;>
      simp [a, b, c, oneone, *]
  rw [this]; exact ht

/-- The conjunction `x ∧ y`. -/
abbrev AND : ZMod 2 → ZMod 2 → ZMod 2 := fun a b => a * b
/-- The disjunction `x ∨ y`. -/
abbrev OR : ZMod 2 → ZMod 2 → ZMod 2 := fun a b => 1 + (1 + a) * (1 + b)

theorem p0 (hC : IsClone C) {m : ℕ} (i : Fin m) : (fun x : Fin m → ZMod 2 => x i) ∈ C m := hC.proj m i

/-- `∧` and `∨` give `maj`. -/
theorem maj_and_or (hC : IsClone C) (ha : In2 C AND) (ho : In2 C OR) : maj ∈ C 3 := by
  have h1 := comp2 hC ha (p0 hC (0 : Fin 3)) (p0 hC 1)
  have h2 := comp2 hC ha (p0 hC (0 : Fin 3)) (p0 hC 2)
  have h3 := comp2 hC ha (p0 hC (1 : Fin 3)) (p0 hC 2)
  have h := comp2 hC ho (comp2 hC ho h1 h2) h3
  refine maj_of (t := fun a b c => OR (OR (AND a b) (AND a c)) (AND b c)) hC h ?_
  decide

/-- `∧` and `¬` give `∨`, hence `maj`. -/
theorem maj_and_not (hC : IsClone C) (ha : In2 C AND) (hn : (fun x : Fin 1 → ZMod 2 => 1 + x 0) ∈ C 1) :
    maj ∈ C 3 := by
  have n : ∀ {m} {g : Operation m}, g ∈ C m → (fun x => 1 + g x) ∈ C m := fun {m g} hg =>
    hC.comp _ ![g] hn (by intro i; fin_cases i; exact hg)
  exact maj_and_or hC ha (n (comp2 hC ha (n (p0 hC (0 : Fin 2))) (n (p0 hC 1))))

/-- Conjunctions of nonempty sets. -/
theorem prod_mem (hC : IsClone C) (ha : In2 C AND) {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) :
    (fun x : Fin m → ZMod 2 => ∏ i ∈ S, x i) ∈ C m := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using p0 hC a
  | cons a s h hs ih => simpa only [prod_cons] using comp2 hC ha (p0 hC a) ih

/-- With `∧` and the constant one, but without `maj` and `x + y + z`, `C` lies in `E`. -/
theorem in_E (hC : IsClone C) (ha : In2 C AND) (h1 : (fun _ : Fin 1 → ZMod 2 => (1 : ZMod 2)) ∈ C 1)
    (hmaj : maj ∉ C 3) (hmin : minority ∉ C 3) (m : ℕ) (_ : 1 ≤ m) : C m ⊆ cloneE m := by
  intro f hf
  have one : ∀ n, 1 ≤ n → (fun _ : Fin n → ZMod 2 => (1 : ZMod 2)) ∈ C n := fun n hn =>
    hC.comp _ (fun _ x => x ⟨0, hn⟩) h1 fun _ => p0 hC _
  by_cases hc : ∃ c, ∀ x, f x = c
  · exact Or.inl hc
  right
  push Not at hc
  have hnot : (fun x : Fin 1 → ZMod 2 => 1 + x 0) ∉ C 1 := fun h => hmaj (maj_and_not hC ha h)
  have hor : ¬ In2 C OR := fun h => hmaj (maj_and_or hC ha h)
  -- `f (1, …, 1) = 1`
  have f1 : f (fun _ => 1) = 1 := by
    by_contra h0
    have h0 := ne1 h0
    obtain ⟨a, haa⟩ := hc 0
    have haa := ne0 haa
    apply hnot
    have := hC.comp f (fun i x => if a i = 1 then 1 else x (0 : Fin 1)) hf (fun i => by
      by_cases h : a i = 1
      · simpa [h] using one 1 le_rfl
      · simpa [h] using p0 hC (0 : Fin 1))
    convert this using 1
    funext x
    rcases z01 (x 0) with h | h
    · rw [h]
      have : (fun i => if a i = 1 then 1 else (0 : ZMod 2)) = a := by
        funext i; rcases z01 (a i) with h | h <;> simp [h]
      rw [this, haa]; rfl
    · rw [h]
      simp only [ite_self]
      rw [h0]; rfl
  -- `f` is monotone
  have mono : ∀ a b : Fin m → ZMod 2, (∀ i, a i = 1 → b i = 1) → f a = 1 → f b = 1 := by
    intro a b hab fa
    by_contra fb
    have fb := ne1 fb
    let v : ZMod 2 → ZMod 2 → ZMod 2 := fun s t => f fun i => if a i = 1 then 1 else if b i = 1 then s else t
    have hv : In2 C v := hC.comp f (fun i x => if a i = 1 then 1 else if b i = 1 then x (0 : Fin 2) else x 1) hf
      (fun i => by
        by_cases h : a i = 1
        · simpa [h] using one 2 (by norm_num)
        · by_cases h' : b i = 1
          · simpa [h, h'] using p0 hC (0 : Fin 2)
          · simpa [h, h'] using p0 hC (1 : Fin 2))
    have v00 : v 0 0 = 1 := by
      refine (congrArg f (funext fun i => ?_)).trans fa
      rcases z01 (a i) with h | h <;> simp [h]
    have v10 : v 1 0 = 0 := by
      refine (congrArg f (funext fun i => ?_)).trans fb
      rcases z01 (a i) with h | h
      · rcases z01 (b i) with h' | h' <;> simp [h, h']
      · simp [h, hab i h]
    have v11 : v 1 1 = 1 := by
      refine (congrArg f (funext fun i => ?_)).trans f1
      simp
    rcases z01 (v 0 1) with v01 | v01
    · -- `v` is `x + y + 1`
      apply hmin
      refine min_of (t := fun a b c => v a (v b c)) hC
        (comp2 hC hv (p0 hC 0) (comp2 hC hv (p0 hC 1) (p0 hC 2))) ?_
      simp [v00, v10, v11, v01]
    · -- `v` is `x → y`
      apply hor
      refine in2_congr (b := fun a c => v (v a c) c) ?_ (comp2 hC hv (comp2 hC hv (p0 hC 0) (p0 hC 1)) (p0 hC 1))
      intro a c
      rcases z01 a with rfl | rfl <;> rcases z01 c with rfl | rfl <;> simp [OR, v00, v10, v11, v01, oneone]
  -- the ones of `f` are closed under `∧`
  have meet : ∀ a b : Fin m → ZMod 2, f a = 1 → f b = 1 → f (fun i => a i * b i) = 1 := by
    intro a b fa fb
    by_contra fm
    have fm := ne1 fm
    let v : ZMod 2 → ZMod 2 → ZMod 2 := fun s t => f fun i =>
      if a i = 1 then (if b i = 1 then 1 else s) else (if b i = 1 then t else s * t)
    have hv : In2 C v := hC.comp f (fun i x => if a i = 1 then (if b i = 1 then 1 else x (0 : Fin 2)) else
        (if b i = 1 then x 1 else x 0 * x 1)) hf (fun i => by
        by_cases h : a i = 1 <;> by_cases h' : b i = 1
        · simpa [h, h'] using one 2 (by norm_num)
        · simpa [h, h'] using p0 hC (0 : Fin 2)
        · simpa [h, h'] using p0 hC (1 : Fin 2)
        · simpa [h, h', In2, AND] using ha)
    have e : ∀ s t c, (∀ i, (if a i = 1 then (if b i = 1 then 1 else s) else (if b i = 1 then t else s * t)) = c i) →
        v s t = f c := fun s t c h => congrArg f (funext h)
    have v00 : v 0 0 = 0 := by
      rw [e 0 0 (fun i => a i * b i), fm]
      intro i; rcases z01 (a i) with h | h <;> rcases z01 (b i) with h' | h' <;> simp [h, h']
    have v10 : v 1 0 = 1 := by
      rw [e 1 0 a, fa]
      intro i; rcases z01 (a i) with h | h <;> rcases z01 (b i) with h' | h' <;> simp [h, h']
    have v01 : v 0 1 = 1 := by
      rw [e 0 1 b, fb]
      intro i; rcases z01 (a i) with h | h <;> rcases z01 (b i) with h' | h' <;> simp [h, h']
    have v11 : v 1 1 = 1 := by
      rw [e 1 1 (fun _ => 1), f1]
      intro i; simp
    apply hor
    refine in2_congr (b := v) ?_ hv
    intro a c
    rcases z01 a with rfl | rfl <;> rcases z01 c with rfl | rfl <;> simp [OR, v00, v10, v11, v01, oneone]
  -- the least one of `f`
  obtain ⟨a, haF, hmina⟩ := exists_min_image (univ.filter fun a => f a = 1)
    (fun a => #(univ.filter fun i => a i = 1)) ⟨fun _ => 1, by simp [f1]⟩
  have fa : f a = 1 := (mem_filter.mp haF).2
  have least : ∀ b, f b = 1 → ∀ i, a i = 1 → b i = 1 := by
    intro b fb i hi
    by_contra hb
    have hlt : #(univ.filter fun i => a i * b i = 1) < #(univ.filter fun i => a i = 1) := by
      apply card_lt_card
      refine ⟨fun l hl => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hl ⊢
        rcases z01 (a l) with h | h
        · simp [h] at hl
        · exact h
      · have := h (mem_filter.mpr ⟨mem_univ i, hi⟩)
        simp only [mem_filter, mem_univ, true_and, hi, one_mul] at this
        exact hb this
    exact absurd (hmina _ (mem_filter.mpr ⟨mem_univ _, meet a b fa fb⟩)) (not_le.mpr hlt)
  refine ⟨univ.filter fun i => a i = 1, ?_, fun x => ?_⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    obtain ⟨b, hb⟩ := hc 1
    refine hb (mono a b (fun i hi => ?_) fa)
    have : i ∈ (∅ : Finset (Fin m)) := he ▸ mem_filter.mpr ⟨mem_univ i, hi⟩
    simp at this
  · rcases z01 (f x) with h | h
    · rw [h]; symm
      by_contra hp
      have hall : ∀ i, a i = 1 → x i = 1 := by
        intro i hi
        by_contra hx
        exact hp (prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hi⟩) (ne1 hx))
      rw [mono a x hall fa] at h
      exact one_ne_zero h
    · rw [h]; symm
      exact prod_eq_one fun i hi => least x h i (mem_filter.mp hi).2

/-- With `∧`, but without `maj` and `x + y + z`, `C` lies in `S₁³` or in `E`. -/
theorem with_and (hC : IsClone C) (ha : In2 C AND) (hmaj : maj ∉ C 3) (hmin : minority ∉ C 3) :
    (∀ m, 1 ≤ m → C m ⊆ S13 m) ∨ (∀ m, 1 ≤ m → C m ⊆ cloneE m) := by
  by_cases h : ∀ m, 1 ≤ m → C m ⊆ S13 m
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨m, hm, hsub⟩ := h
  obtain ⟨f, hf, hfs⟩ := Set.not_subset.mp hsub
  have hfs : ¬ Preserves f nand3 := hfs
  unfold Preserves at hfs
  push Not at hfs
  obtain ⟨t, ht, hft⟩ := hfs
  let u : Fin m → Fin 3 → ZMod 2 := t
  have hv : ∀ j : Fin 3, f (fun i => u i j) = 1 := by
    have h' : ¬ (f (fun i => u i 0) = 0 ∨ f (fun i => u i 1) = 0 ∨ f (fun i => u i 2) = 0) := hft
    push Not at h'
    intro j; fin_cases j
    · exact ne0 h'.1
    · exact ne0 h'.2.1
    · exact ne0 h'.2.2
  let G : Operation 3 := fun x => f fun i => ∏ l ∈ univ.filter (fun l => u i l = 0), x l
  have hG : G ∈ C 3 := hC.comp f (fun i x => ∏ l ∈ univ.filter (fun l => u i l = 0), x l) hf (fun i => by
    refine prod_mem hC ha ?_
    rcases ht i with h | h | h
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · exact ⟨1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · exact ⟨2, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  have hGj : ∀ j : Fin 3, G (fun l => if l = j then 0 else 1) = 1 := by
    intro j
    refine (congrArg f (funext fun i => ?_)).trans (hv j)
    rcases z01 (u i j) with h | h
    · rw [h]; exact prod_eq_zero (mem_filter.mpr ⟨mem_univ j, h⟩) (by simp)
    · rw [h]
      refine prod_eq_one fun l hl => ?_
      have hl := (mem_filter.mp hl).2
      have : l ≠ j := by rintro rfl; rw [h] at hl; exact one_ne_zero hl
      simp [this]
  let g : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 := fun a b c => G ![a, b, c]
  have hg : In3 C g := by
    have : (fun x : Fin 3 → ZMod 2 => g (x 0) (x 1) (x 2)) = G := by
      funext x; show G _ = G x; congr 1; funext i; fin_cases i <;> rfl
    unfold In3; rw [this]; exact hG
  have g3 : g 0 1 1 = 1 := by
    refine (congrArg G (funext fun i => ?_)).trans (hGj 0); fin_cases i <;> rfl
  have g5 : g 1 0 1 = 1 := by
    refine (congrArg G (funext fun i => ?_)).trans (hGj 1); fin_cases i <;> rfl
  have g6 : g 1 1 0 = 1 := by
    refine (congrArg G (funext fun i => ?_)).trans (hGj 2); fin_cases i <;> rfl
  have hor : ¬ In2 C OR := fun h => hmaj (maj_and_or hC ha h)
  have pa := p0 hC (0 : Fin 2)
  have pb := p0 hC (1 : Fin 2)
  rcases z01 (g 0 0 0) with g0 | g0 <;> rcases z01 (g 1 1 1) with g7 | g7
  · -- `g` vanishes at `000` and `111`
    exfalso
    have q1 : g 1 0 0 = 0 := by
      by_contra h; have h := ne0 h
      have b : In2 C (fun x y => g x y y) := comp3 hC hg pa pb pb
      exact hmin (min_of (t := fun x y z => g x (g y z z) (g y z z)) hC
        (comp2 hC b (p0 hC 0) (comp2 hC b (p0 hC 1) (p0 hC 2))) (by simp [h, g3, g0, g7]))
    have q2 : g 0 1 0 = 0 := by
      by_contra h; have h := ne0 h
      have b : In2 C (fun x y => g x y x) := comp3 hC hg pa pb pa
      exact hmin (min_of (t := fun x y z => g x (g y z y) x) hC
        (comp2 hC b (p0 hC 0) (comp2 hC b (p0 hC 1) (p0 hC 2))) (by simp [h, g5, g0, g7]))
    have q4 : g 0 0 1 = 0 := by
      by_contra h; have h := ne0 h
      have b : In2 C (fun x y => g x x y) := comp3 hC hg pa pa pb
      exact hmin (min_of (t := fun x y z => g x x (g y y z)) hC
        (comp2 hC b (p0 hC 0) (comp2 hC b (p0 hC 1) (p0 hC 2))) (by simp [h, g6, g0, g7]))
    -- `g x x y = x ∧ ¬y`; replace `z` by `z ∧ ¬(x ∧ y)`
    have b : In2 C (fun x y => g x x y) := comp3 hC hg pa pa pb
    have z' := comp2 hC b (p0 hC (2 : Fin 3)) (comp2 hC ha (p0 hC 0) (p0 hC 1))
    exact hmaj (maj_of (t := fun x y z => g x y (g z z (x * y))) hC
      (comp3 hC hg (p0 hC 0) (p0 hC 1) z') (by simp [g0, g3, g5, g6, g7, q1, q2, q4]))
  · -- `g 000 = 0`, `g 111 = 1`: `g = maj`, or `∨` is a minor
    exfalso
    have q1 : g 1 0 0 = 0 := by
      by_contra h; have h := ne0 h
      refine hor (in2_congr (b := fun x y => g x y y) ?_ (comp3 hC hg pa pb pb))
      intro a c
      rcases z01 a with rfl | rfl <;> rcases z01 c with rfl | rfl <;> simp [OR, g0, g7, h, g3, oneone]
    have q2 : g 0 1 0 = 0 := by
      by_contra h; have h := ne0 h
      refine hor (in2_congr (b := fun x y => g x y x) ?_ (comp3 hC hg pa pb pa))
      intro a c
      rcases z01 a with rfl | rfl <;> rcases z01 c with rfl | rfl <;> simp [OR, g0, g7, h, g5, oneone]
    have q4 : g 0 0 1 = 0 := by
      by_contra h; have h := ne0 h
      refine hor (in2_congr (b := fun x y => g x x y) ?_ (comp3 hC hg pa pa pb))
      intro a c
      rcases z01 a with rfl | rfl <;> rcases z01 c with rfl | rfl <;> simp [OR, g0, g7, h, g6, oneone]
    exact hmaj (maj_of hC hg ⟨g0, g7, g3, g5, g6, q1, q2, q4⟩)
  · -- `¬ ∈ C`
    exfalso
    refine hmaj (maj_and_not hC ha ?_)
    convert comp3 hC hg (p0 hC (0 : Fin 1)) (p0 hC 0) (p0 hC 0) using 1
    funext x
    rcases z01 (x 0) with h | h <;> simp [h, g0, g7, oneone]
  · -- the constant one is in `C`
    refine in_E hC ha ?_ hmaj hmin
    convert comp3 hC hg (p0 hC (0 : Fin 1)) (p0 hC 0) (p0 hC 0) using 1
    funext x
    rcases z01 (x 0) with h | h <;> simp [h, g0, g7]

end FiniteMath.Verification.CubeSectionCoclones.Post
