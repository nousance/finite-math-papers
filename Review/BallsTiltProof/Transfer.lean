module

public import Review.BallsTiltProof.Table

@[expose] public section

/-! From independent draws to the fillings of the groups. -/

noncomputable section
namespace BallsTilt
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {n : ℕ} {k : G → ℕ} {T : G → Fin n → ℕ} {d : ℕ}

/-- The number of choices of the draws of the groups F with the given totals. -/
def ways (k : G → ℕ) (T : G → Fin n → ℕ) (F : Finset G) : ℝ := ∏ g : F, ∏ j, ((k g).choose (T g j) : ℝ)

lemma ways_pos (hT : ∀ g j, T g j ≤ k g) (F : Finset G) : 0 < ways k T F :=
  prod_pos fun g _ => prod_pos fun j _ => by exact_mod_cast Nat.choose_pos (hT g j)

lemma draw_prod (F : Finset G) (ω : Fin n → ∀ g : F, Fin (k g) → Bool) :
    ∏ j, draw (Γ := F) (k := fun g => k g) (fun g => T g) j (ω j) = if ∀ (g : F) j, #{i | ω j g i = true} = T g j then (ways k T F)⁻¹ else 0 := by
  unfold draw ways
  simp only [BallsFill.mem_words]
  by_cases h : ∀ (g : F) j, #{i | ω j g i = true} = T g j
  · rw [ite_eq_left h, prod_comm, ← prod_inv_distrib]
    refine prod_congr rfl fun g _ => ?_
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun j _ => ite_eq_left (h g j)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨g, j, h⟩ := h
    exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ g) (ite_eq_right h))

lemma sum_val (z : Fin n → Bool) : ∑ j, BallsFill.val (z j) = (#{j | z j = true} : ℤ) := by
  rw [card_filter]; push_cast
  exact sum_congr rfl fun j _ => by unfold BallsFill.val; rfl

/-- The table of the fillings. -/
def tab (x : ∀ g, Filling k T d g) : Tab k n := fun g => (x g).1

lemma tab_inj {x y : ∀ g, Filling k T d g} (h : tab x = tab y) : x = y := funext fun g => Subtype.ext (congrFun h g)

lemma transfer (hT : ∀ g j, T g j ≤ k g) (F : Finset G) (x₀ : ∀ g, Filling k T d g) (H : Tab k n → ℝ) :
    ∑ x with (∀ g, g ∉ F → x g = x₀ g), H (tab x) = ways k T F *
      ex (draw (Γ := F) (k := fun g => k g) (fun g => T g)) (fun ω => if RowSums d ω then H (join F (tab x₀) ω) else 0) := by
  have w := (ways_pos hT F).ne'
  have e : ∀ ω : Fin n → ∀ g : F, Fin (k g) → Bool, ways k T F * ((∏ j, draw (Γ := F) (k := fun g => k g) (fun g => T g) j (ω j)) *
      (if RowSums d ω then H (join F (tab x₀) ω) else 0)) =
        if (∀ (g : F) j, #{i | ω j g i = true} = T g j) ∧ RowSums d ω then H (join F (tab x₀) ω) else 0 := by
    intro ω
    rw [draw_prod]
    by_cases a : ∀ (g : F) j, #{i | ω j g i = true} = T g j
    · by_cases b : RowSums d ω
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_left ⟨a, b⟩, mul_inv_cancel_left₀ w]
      · simp only [b, and_false, ite_false, mul_zero]
    · simp only [a, false_and, ite_false, zero_mul, mul_zero]
  have back : ∀ x : ∀ g, Filling k T d g, (∀ g, g ∉ F → x g = x₀ g) → join F (tab x₀) (fun j g i => (x g).1 i j) = tab x := by
    intro x hx
    funext g i j
    unfold join
    by_cases hg : g ∈ F
    · simp [hg, tab]
    · simp only [hg, dite_false]; unfold tab; rw [hx g hg]
  unfold ex
  rw [mul_sum, sum_congr rfl fun ω _ => e ω, ← sum_filter]
  refine sum_nbij (fun x j g i => (x g).1 i j) ?_ ?_ ?_ ?_
  · intro x _
    refine mem_filter.2 ⟨mem_univ _, fun g j => (x g).2.1 j, fun g i => ?_⟩
    have := (x g).2.2 i
    rw [sum_val (fun j => (x g).1 i j)]; exact_mod_cast this
  · intro x hx y hy hxy
    refine tab_inj ?_
    rw [← back x (mem_filter.1 hx).2, ← back y (mem_filter.1 hy).2]
    exact congrArg _ hxy
  · intro ω hω
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hω
    have h3 : ∀ g, (∀ j, #{i | join F (tab x₀) ω g i j = true} = T g j) ∧ ∀ i, #{j | join F (tab x₀) ω g i j = true} = d := by
      intro g
      unfold join
      by_cases hg : g ∈ F
      · simp only [hg, dite_true]
        refine ⟨fun j => h1 ⟨g, hg⟩ j, fun i => ?_⟩
        have := h2 ⟨g, hg⟩ i
        rw [sum_val (fun j => ω j ⟨g, hg⟩ i)] at this; exact_mod_cast this
      · simp only [hg, dite_false]; exact (x₀ g).2
    refine ⟨fun g => ⟨join F (tab x₀) ω g, h3 g⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun g hg => Subtype.ext ?_⟩), ?_⟩
    · funext i j; simp [join, hg, tab]
    · funext j g i
      show join F (tab x₀) ω g i j = _
      unfold join; simp
  · intro x hx
    rw [back x (mem_filter.1 hx).2]

/-- An event on the groups F has the same share of the outcomes whatever the other groups are. -/
lemma share {X : G → Type} [∀ g, Fintype (X g)] {F : Finset G} {E : (∀ g, X g) → Prop} (hE : BallsAbs.Only F E) (x₀ : ∀ g, X g) :
    (#{x : ∀ g, X g | E x} : ℝ) = #{x : ∀ g, X g | (∀ g, g ∉ F → x g = x₀ g) ∧ E x} * ∏ g, (if g ∈ F then 1 else Fintype.card (X g) : ℕ) := by
  let glue : (∀ g, X g) → ∀ g, X g := fun x g => if g ∈ F then x g else x₀ g
  have h1 := card_eq_sum_card_fiberwise (f := glue) (s := univ.filter E) (t := univ.filter fun x : ∀ g, X g => (∀ g, g ∉ F → x g = x₀ g) ∧ E x) (by
    intro x hx
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun g hg => by simp [glue, hg], ?_⟩)
    exact (hE x _ fun g hg => by simp [glue, hg]).1 (mem_filter.1 hx).2)
  have h2 : ∀ y ∈ univ.filter (fun x : ∀ g, X g => (∀ g, g ∉ F → x g = x₀ g) ∧ E x), #{x ∈ univ.filter E | glue x = y} = ∏ g, (if g ∈ F then 1 else Fintype.card (X g)) := by
    intro y hy
    obtain ⟨-, hy1, hy2⟩ := mem_filter.1 hy
    have : (univ.filter E).filter (fun x => glue x = y) = Fintype.piFinset fun g => if g ∈ F then {y g} else univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ g
        by_cases hg : g ∈ F
        · have := congrFun h g
          simp only [glue, hg, ite_true] at this
          simp [hg, this]
        · simp [hg]
      · intro h
        have h3 : ∀ g ∈ F, x g = y g := fun g hg => by have := h g; simpa [hg] using this
        refine ⟨(hE x y h3).2 hy2, funext fun g => ?_⟩
        by_cases hg : g ∈ F
        · simp only [glue, hg, ite_true]; exact h3 g hg
        · simp only [glue, hg, ite_false]; exact (hy1 g hg).symm
    rw [this, Fintype.card_piFinset]
    exact prod_congr rfl fun g _ => by split_ifs <;> simp
  rw [h1, sum_congr rfl h2, sum_const, smul_eq_mul]
  push_cast; rfl

/-- The uniform law of the fillings. -/
def unif (k : G → ℕ) (T : G → Fin n → ℕ) (d : ℕ) (g : G) (_ : Filling k T d g) : ℝ := 1 / Fintype.card (Filling k T d g)

lemma pr_unif {F : Finset G} {E : (∀ g, Filling k T d g) → Prop} (hE : BallsAbs.Only F E) (x₀ : ∀ g, Filling k T d g) :
    BallsAbs.pr (BallsAbs.prod (unif k T d)) E = (#{x : ∀ g, Filling k T d g | (∀ g, g ∉ F → x g = x₀ g) ∧ E x} : ℝ) / #{x : ∀ g, Filling k T d g | ∀ g, g ∉ F → x g = x₀ g} := by
  have h1 := share hE x₀
  have h2 := share (F := F) (E := fun _ : ∀ g, Filling k T d g => True) (fun _ _ _ => Iff.rfl) x₀
  simp only [and_true, filter_true] at h2
  have c : (#(univ : Finset (∀ g, Filling k T d g)) : ℝ) = ∏ g, (Fintype.card (Filling k T d g) : ℝ) := by
    rw [card_univ, Fintype.card_pi]; push_cast; rfl
  have m : (0 : ℝ) < ((∏ g, (if g ∈ F then 1 else Fintype.card (Filling k T d g)) : ℕ) : ℝ) := by
    norm_cast
    refine prod_pos fun g _ => ?_
    split_ifs
    · exact one_pos
    · exact Fintype.card_pos_iff.2 ⟨x₀ g⟩
  have p0 : (0 : ℝ) < #{x : ∀ g, Filling k T d g | ∀ g, g ∉ F → x g = x₀ g} := by
    exact_mod_cast card_pos.2 ⟨x₀, mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩⟩
  have e : BallsAbs.pr (BallsAbs.prod (unif k T d)) E = (#{x : ∀ g, Filling k T d g | E x} : ℝ) / #(univ : Finset (∀ g, Filling k T d g)) := by
    unfold BallsAbs.pr BallsAbs.prod unif
    rw [sum_const, nsmul_eq_mul, prod_div_distrib, prod_const_one, ← c, mul_one_div]
  rw [e, h1, h2, mul_div_mul_right _ _ m.ne']
  congr!

end BallsTilt
