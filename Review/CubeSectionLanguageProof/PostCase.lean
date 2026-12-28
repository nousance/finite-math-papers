module

public import Review.CubeSectionLanguageProof.PostConjunction

@[expose] public section

/-! # Post's classification, in the form of `PostCase`

A clone on `{0,1}` that contains neither `maj` nor `x + y + z` lies in one of the five clones `S₀³`,
`S₁³`, `E`, `V` and `N`. If it contains `∧`, this is `with_and`, and if it contains `∨`, its dual. If it
contains neither, every binary operation depends on at most one argument. Then an operation `f` with
`f 0 = 0` and `f 1 = 1` is additive on disjoint sets of arguments, so it is a projection. The proof does
not use the list of all clones. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones.Post

open Finset
open scoped Classical

variable {C : ∀ m, Set (Operation m)}

/-! ### Duality -/

/-- The dual operation: negate all arguments and the value. -/
def dual {m : ℕ} (f : Operation m) : Operation m := fun x => 1 + f fun i => 1 + x i

theorem two_add (a : ZMod 2) : 1 + (1 + a) = a := by revert a; decide

theorem dual_dual {m : ℕ} (f : Operation m) : dual (dual f) = f := by
  funext x; simp only [dual, two_add]

/-- The operations whose duals lie in `C`. -/
def dualClone (C : ∀ m, Set (Operation m)) : ∀ m, Set (Operation m) := fun _ => {f | dual f ∈ C _}

theorem dualClone_isClone (hC : IsClone C) : IsClone (dualClone C) := by
  refine ⟨fun m i => ?_, ?_⟩
  · show dual _ ∈ C m
    have : dual (fun x : Fin m → ZMod 2 => x i) = fun x => x i := by funext x; simp only [dual, two_add]
    rw [this]; exact hC.proj m i
  · intro n m f g hf hg
    show dual _ ∈ C m
    have := hC.comp (dual f) (fun i => dual (g i)) hf hg
    convert this using 1
    funext x; simp only [dual, two_add]

theorem dual_maj : dual maj = maj := by
  funext x; simp only [dual, maj]
  rcases z01 (x 0) with a | a <;> rcases z01 (x 1) with b | b <;> rcases z01 (x 2) with c | c <;>
    simp [a, b, c, oneone]

theorem dual_min : dual minority = minority := by
  funext x; simp only [dual, minority]
  rcases z01 (x 0) with a | a <;> rcases z01 (x 1) with b | b <;> rcases z01 (x 2) with c | c <;>
    simp [a, b, c, oneone]

/-- With `∨`, but without `maj` and `x + y + z`, `C` lies in `S₀³` or in `V`. -/
theorem with_or (hC : IsClone C) (ho : In2 C OR) (hmaj : maj ∉ C 3) (hmin : minority ∉ C 3) :
    (∀ m, 1 ≤ m → C m ⊆ S03 m) ∨ (∀ m, 1 ≤ m → C m ⊆ cloneV m) := by
  have ha : In2 (dualClone C) AND := by
    show dual _ ∈ C 2
    exact ho
  rcases with_and (dualClone_isClone hC) ha (by show dual maj ∉ C 3; rwa [dual_maj])
    (by show dual minority ∉ C 3; rwa [dual_min]) with h | h
  · left
    intro m hm f hf t ht
    have hd : Preserves (dual f) nand3 := h m hm (show dual (dual f) ∈ C m by rwa [dual_dual])
    let u : Fin m → Fin 3 → ZMod 2 := t
    have key : ∀ a : ZMod 2, a = 1 → 1 + a = 0 := by rintro a rfl; exact oneone
    have key' : ∀ a : ZMod 2, 1 + a = 0 → a = 1 := by decide
    have := hd (fun i j => 1 + u i j) (fun i => by
      rcases ht i with h | h | h
      · exact Or.inl (key _ h)
      · exact Or.inr (Or.inl (key _ h))
      · exact Or.inr (Or.inr (key _ h)))
    have this : dual f (fun i => 1 + u i 0) = 0 ∨ dual f (fun i => 1 + u i 1) = 0 ∨
        dual f (fun i => 1 + u i 2) = 0 := this
    simp only [dual, two_add] at this
    rcases this with h | h | h
    · exact Or.inl (key' _ h)
    · exact Or.inr (Or.inl (key' _ h))
    · exact Or.inr (Or.inr (key' _ h))
  · right
    intro m hm f hf
    have hd : dual f ∈ cloneE m := h m hm (show dual (dual f) ∈ C m by rwa [dual_dual])
    have e : ∀ x, f x = 1 + dual f fun i => 1 + x i := fun x => (congrFun (dual_dual f) x).symm
    rcases hd with ⟨c, hc⟩ | ⟨S, hS, hf'⟩
    · exact Or.inl ⟨1 + c, fun x => by rw [e, hc]⟩
    · exact Or.inr ⟨S, hS, fun x => by rw [e, hf']⟩

/-! ### Neither `∧` nor `∨` -/

/-- Without `∧`, `∨`, `maj` and `x + y + z`, `C` lies in `N`. -/
theorem with_neither (hC : IsClone C) (ha : ¬ In2 C AND) (ho : ¬ In2 C OR) (hmaj : maj ∉ C 3)
    (hmin : minority ∉ C 3) (m : ℕ) : C m ⊆ cloneN m := by
  have pa := p0 hC (0 : Fin 2)
  have pb := p0 hC (1 : Fin 2)
  -- every binary operation of `C` depends on at most one argument
  have bin : ∀ b, In2 C b → (b 0 0 = b 1 1 → b 1 0 = b 0 0) ∧ (b 0 0 ≠ b 1 1 → b 0 1 ≠ b 1 0) := by
    intro b hb
    have hb' : In2 C (fun x y => b y x) := comp2 hC hb pb pa
    have c1 : In2 C (fun x y => b x (b x y)) := comp2 hC hb pa hb
    have c2 : In2 C (fun x y => b (b x y) y) := comp2 hC hb hb pb
    have c1' : In2 C (fun x y => b (b y x) x) := comp2 hC hb hb' pa
    have c2' : In2 C (fun x y => b y (b y x)) := comp2 hC hb pb hb'
    have c3 : In2 C (fun x y => b (b x y) (b x y)) := comp2 hC hb hb hb
    have c4 : In3 C (fun x y z => b x (b y z)) := comp2 hC hb (p0 hC 0) (comp2 hC hb (p0 hC 1) (p0 hC 2))
    have two : ∀ {b₁ b₂ : ZMod 2 → ZMod 2 → ZMod 2}, In2 C b₁ → (b₁ 0 0 = b₂ 0 0 ∧ b₁ 0 1 = b₂ 0 1 ∧
        b₁ 1 0 = b₂ 1 0 ∧ b₁ 1 1 = b₂ 1 1) → In2 C b₂ := by
      intro b₁ b₂ h ⟨h1, h2, h3, h4⟩
      refine in2_congr ?_ h
      intro a c
      rcases z01 a with rfl | rfl <;> rcases z01 c with rfl | rfl <;> assumption
    rcases z01 (b 0 0) with h0 | h0 <;> rcases z01 (b 0 1) with h1 | h1 <;>
      rcases z01 (b 1 0) with h2 | h2 <;> rcases z01 (b 1 1) with h3 | h3 <;>
      first
      | (constructor <;> simp [h0, h1, h2, h3]; done)
      | (refine absurd (two hb ?_) ha; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two hb ?_) ho; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two c1 ?_) ha; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two c2 ?_) ho; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two c1' ?_) ho; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two c2' ?_) ha; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two c3 ?_) ha; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (two c3 ?_) ho; simp [AND, OR, h0, h1, h2, h3, oneone]; done)
      | (refine absurd (min_of hC c4 ?_) hmin; simp [h0, h1, h2, h3]; done)
  -- the case of an operation with `f 0 = 0` and `f 1 = 1`: it is a projection
  have proj : ∀ f ∈ C m, f (fun _ => 0) = 0 → f (fun _ => 1) = 1 → ∃ i, ∀ x, f x = x i := by
    intro f hf f0 f1
    let F : Finset (Fin m) → ZMod 2 := fun P => f fun i => if i ∈ P then 1 else 0
    -- on three blocks exactly one value is one
    have three : ∀ P Q : Finset (Fin m), Disjoint P Q → F (P ∪ Q) = F P + F Q ∧ F P * F Q = 0 := by
      intro P Q hPQ
      let t : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 := fun a b c =>
        f fun i => if i ∈ P then a else if i ∈ Q then b else c
      have ht : In3 C t := hC.comp f (fun i x => if i ∈ P then x (0 : Fin 3) else if i ∈ Q then x 1 else x 2) hf
        (fun i => by
          by_cases h : i ∈ P
          · simpa [h] using p0 hC (0 : Fin 3)
          · by_cases h' : i ∈ Q
            · simpa [h, h'] using p0 hC (1 : Fin 3)
            · simpa [h, h'] using p0 hC (2 : Fin 3))
      have t0 : t 0 0 0 = 0 := (congrArg f (funext fun i => by simp)).trans f0
      have t7 : t 1 1 1 = 1 := (congrArg f (funext fun i => by simp)).trans f1
      have s1 := (bin (fun x y => t x y y) (comp3 hC ht pa pb pb)).2 (by simp [t0, t7])
      have s2 := (bin (fun x y => t x y x) (comp3 hC ht pa pb pa)).2 (by simp [t0, t7])
      have s3 := (bin (fun x y => t x x y) (comp3 hC ht pa pa pb)).2 (by simp [t0, t7])
      have eP : F P = t 1 0 0 := by show f _ = f _; congr 1; funext i; by_cases h : i ∈ P <;> simp [h]
      have eQ : F Q = t 0 1 0 := by
        show f _ = f _; congr 1; funext i
        by_cases h : i ∈ P
        · simp [h, Finset.disjoint_left.mp hPQ h]
        · by_cases h' : i ∈ Q <;> simp [h, h']
      have eU : F (P ∪ Q) = t 1 1 0 := by
        show f _ = f _; congr 1; funext i
        by_cases h : i ∈ P <;> by_cases h' : i ∈ Q <;> simp [h, h']
      rw [eP, eQ, eU]
      have w1 : In3 C (fun x y z => t x y (t x y z)) := comp3 hC ht (p0 hC 0) (p0 hC 1) ht
      have w2 : In3 C (fun x y z => t x (t x y z) z) := comp3 hC ht (p0 hC 0) ht (p0 hC 2)
      have w3 : In3 C (fun x y z => t (t x y z) y z) := comp3 hC ht ht (p0 hC 1) (p0 hC 2)
      rcases z01 (t 1 0 0) with h1 | h1 <;> rcases z01 (t 0 1 0) with h2 | h2 <;>
        rcases z01 (t 0 0 1) with h4 | h4 <;> rcases z01 (t 0 1 1) with h3 | h3 <;>
        rcases z01 (t 1 0 1) with h5 | h5 <;> rcases z01 (t 1 1 0) with h6 | h6 <;>
        first
        | (exfalso; simp [h1, h2, h3, h4, h5, h6] at s1 s2 s3; done)
        | (simp [h1, h2, h3, h4, h5, h6]; done)
        | (refine absurd (maj_of hC ht ?_) hmaj; simp [h1, h2, h3, h4, h5, h6, t0, t7]; done)
        | (refine absurd (min_of hC ht ?_) hmin; simp [h1, h2, h3, h4, h5, h6, t0, t7]; done)
        | (refine absurd (maj_of hC w1 ?_) hmaj; simp [h1, h2, h3, h4, h5, h6, t0, t7]; done)
        | (refine absurd (maj_of hC w2 ?_) hmaj; simp [h1, h2, h3, h4, h5, h6, t0, t7]; done)
        | (refine absurd (maj_of hC w3 ?_) hmaj; simp [h1, h2, h3, h4, h5, h6, t0, t7]; done)
    have F1 : F univ = 1 := (congrArg f (funext fun i => by simp)).trans f1
    have F0 : F ∅ = 0 := (congrArg f (funext fun i => by simp)).trans f0
    have ex : ∃ i, F {i} = 1 := by
      by_contra hno
      push Not at hno
      have : ∀ P : Finset (Fin m), F P = 0 := by
        intro P
        induction P using Finset.induction_on with
        | empty => exact F0
        | insert a s has ih =>
          rw [insert_eq, (three {a} s (disjoint_singleton_left.mpr has)).1, ih, ne1 (hno a), add_zero]
      rw [this] at F1
      exact zero_ne_one F1
    obtain ⟨i, hi⟩ := ex
    refine ⟨i, fun x => ?_⟩
    have ex : f x = F (univ.filter fun l => x l = 1) := by
      show f _ = f _; congr 1; funext l
      rcases z01 (x l) with h | h <;> simp [h]
    rw [ex]
    rcases z01 (x i) with h | h
    · have hd : Disjoint {i} (univ.filter fun l => x l = 1) := by
        rw [disjoint_singleton_left]; simp [h]
      have := (three _ _ hd).2
      rw [hi, one_mul] at this
      rw [this, h]
    · have hs : univ.filter (fun l => x l = 1) = {i} ∪ (univ.filter fun l => x l = 1).erase i := by
        rw [← insert_eq, insert_erase]; simp [h]
      have h3 := three {i} ((univ.filter fun l => x l = 1).erase i) (by simp)
      rw [hi, one_mul] at h3
      rw [hs, h3.1, h3.2, h, add_zero]
  intro f hf
  by_cases h01 : f (fun _ => 0) = f (fun _ => 1)
  · -- constant
    refine Or.inl ⟨f (fun _ => 0), fun x => ?_⟩
    have hb : In2 C (fun s t => f fun i => if x i = 1 then s else t) :=
      hC.comp f (fun i y => if x i = 1 then y (0 : Fin 2) else y 1) hf (fun i => by
        by_cases h : x i = 1
        · simpa [h] using pa
        · simpa [h] using pb)
    have := (bin _ hb).1 (by simpa using h01)
    simp only [ite_self] at this
    rw [← this]; congr 1; funext i
    rcases z01 (x i) with h | h <;> simp [h]
  · right
    rcases z01 (f fun _ => 0) with h0 | h0
    · have h1 : f (fun _ => 1) = 1 := ne0 fun h => h01 (h0.trans h.symm)
      obtain ⟨i, hi⟩ := proj f hf h0 h1
      exact ⟨i, Or.inl hi⟩
    · have h1 : f (fun _ => 1) = 0 := ne1 fun h => h01 (h0.trans h.symm)
      have hn : (fun x : Fin 1 → ZMod 2 => 1 + x 0) ∈ C 1 := by
        convert hC.comp f (fun _ x => x (0 : Fin 1)) hf (fun _ => p0 hC 0) using 1
        funext x
        rcases z01 (x 0) with h | h <;> simp [h, h0, h1, oneone]
      obtain ⟨i, hi⟩ := proj (fun x => 1 + f x) (hC.comp _ ![f] hn (by intro i; fin_cases i; exact hf))
        (by show 1 + _ = _; rw [h0]; exact oneone) (by show 1 + _ = _; rw [h1]; rfl)
      refine ⟨i, Or.inr fun x => ?_⟩
      have := hi x
      rw [← this, add_comm, two_add]

/-- Post's classification, in the form of `PostCase`. -/
theorem postCase : PostCase := by
  intro C hC hmaj hmin
  by_cases ha : In2 C AND
  · rcases with_and hC ha hmaj hmin with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases ho : In2 C OR
  · rcases with_or hC ho hmaj hmin with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr fun m _ => with_neither hC ha ho hmaj hmin m)))

end FiniteMath.Verification.CubeSectionCoclones.Post
