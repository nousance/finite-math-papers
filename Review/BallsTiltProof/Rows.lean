module

public import Review.BallsTiltProof.Numbers

@[expose] public section

/-! Groups of rows of a table with n rows and n columns. -/

noncomputable section
namespace BallsRows
open Finset BallsTilt
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d
def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

variable {n : ℕ} {G : Type} [Fintype G]

/-- ρ i is the group of the row i, and none for a row that is set aside. -/
def total (ρ : Fin n → Option G) (X : Table n) (g : G) (j : Fin n) : ℕ := #{i | ρ i = some g ∧ X i j = true}
def size (ρ : Fin n → Option G) (g : G) : ℕ := #{i | ρ i = some g}
def Same (ρ : Fin n → Option G) (X Y : Table n) : Prop :=
  (∀ i, ρ i = none → X i = Y i) ∧ ∀ g j, total ρ X g j = total ρ Y g j
def env (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) : Finset (Table n) := {X ∈ tables n d | Same ρ X₀ X}
/-- X and Y agree on the rows outside the groups F. -/
def Off (ρ : Fin n → Option G) (F : Finset G) (X Y : Table n) : Prop := ∀ i, (∀ g ∈ F, ρ i ≠ some g) → X i = Y i
/-- E depends only on the rows of the groups F. -/
def Only (ρ : Fin n → Option G) (F : Finset G) (E : Table n → Prop) : Prop :=
  ∀ X Y : Table n, (∀ i, ∀ g ∈ F, ρ i = some g → X i = Y i) → (E X ↔ E Y)

structure Admissible (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (W : Table n → ℝ) (k : ℕ) (α β : ℝ) : Prop where
  full : ∀ X ∈ env ρ d X₀, 0 < W X
  one : ∑ X ∈ env ρ d X₀, W X = 1
  close : ∀ F : Finset G, #F ≤ k → ∀ X₁ ∈ env ρ d X₀, ∀ E, Only ρ F E →
    |(∑ X ∈ env ρ d X₀ with Off ρ F X₁ X ∧ E X, W X) / (∑ X ∈ env ρ d X₀ with Off ρ F X₁ X, W X) - (#{X ∈ env ρ d X₀ | E X} : ℝ) / #(env ρ d X₀)| ≤
      α * ((#{X ∈ env ρ d X₀ | E X} : ℝ) / #(env ρ d X₀)) + β

/-- The rows of a group, numbered. -/
def num (ρ : Fin n → Option G) (g : G) : {i // ρ i = some g} ≃ Fin (size ρ g) := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; rfl)

def toTab (ρ : Fin n → Option G) (X : Table n) : Tab (size ρ) n := fun g a j => X ((num ρ g).symm a) j
def ofTab (ρ : Fin n → Option G) (X₀ : Table n) (y : Tab (size ρ) n) : Table n := fun i j =>
  if h : ∃ g, ρ i = some g then y h.choose (num ρ h.choose ⟨i, h.choose_spec⟩) j else X₀ i j

variable {ρ : Fin n → Option G} {X₀ : Table n} {d : ℕ}

lemma ofTab_some (y : Tab (size ρ) n) {i : Fin n} {g : G} (h : ρ i = some g) (j : Fin n) : ofTab ρ X₀ y i j = y g (num ρ g ⟨i, h⟩) j := by
  have h' : ∃ g, ρ i = some g := ⟨g, h⟩
  have e : h'.choose = g := Option.some_injective _ (h'.choose_spec.symm.trans h)
  unfold ofTab
  rw [dif_pos h']
  have : ∀ g' (e : g' = g) (q : ρ i = some g'), y g' (num ρ g' ⟨i, q⟩) j = y g (num ρ g ⟨i, h⟩) j := by
    rintro g' rfl q; rfl
  exact this _ e _

lemma ofTab_none (y : Tab (size ρ) n) {i : Fin n} (h : ρ i = none) (j : Fin n) : ofTab ρ X₀ y i j = X₀ i j := by
  unfold ofTab
  rw [dif_neg]; rintro ⟨g, hg⟩; rw [h] at hg; cases hg

lemma to_of (y : Tab (size ρ) n) : toTab ρ (ofTab ρ X₀ y) = y := by
  funext g a j
  unfold toTab
  rw [ofTab_some y ((num ρ g).symm a).2 j]; simp

lemma of_to {X : Table n} (h : ∀ i, ρ i = none → X₀ i = X i) : ofTab ρ X₀ (toTab ρ X) = X := by
  funext i j
  rcases hi : ρ i with _ | g
  · rw [ofTab_none _ hi, h i hi]
  · rw [ofTab_some _ hi]; unfold toTab; simp

lemma total_eq (X : Table n) (g : G) (j : Fin n) : total ρ X g j = #{a | toTab ρ X g a j = true} := by
  unfold total toTab
  have h1 : #{i : {i // ρ i = some g} | X i j = true} = #{i | ρ i = some g ∧ X i j = true} := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext i; simp [and_comm]
  rw [← h1]
  exact card_equiv (num ρ g) (by simp)

lemma col_sum (X : Table n) (j : Fin n) : #{i | X i j = true} = #{i | ρ i = none ∧ X i j = true} + ∑ g, total ρ X g j := by
  rw [card_eq_sum_card_fiberwise (f := ρ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _)), Fintype.sum_option]
  unfold total
  simp only [filter_filter]
  congr 1
  · congr 1; ext i; simp [and_comm]
  · refine sum_congr rfl fun g _ => ?_
    congr 1; ext i; simp [and_comm]

/-- The fillings of the groups given by a table of the environment. -/
def split (X : Table n) (h : X ∈ env ρ d X₀) (g : G) : Filling (size ρ) (total ρ X₀) d g :=
  ⟨toTab ρ X g, fun j => by rw [← total_eq, (mem_filter.1 h).2.2 g j], fun i => (mem_filter.1 (mem_filter.1 h).1).2.1 _⟩

lemma of_mem (h₀ : X₀ ∈ tables n d) (x : ∀ g, Filling (size ρ) (total ρ X₀) d g) : ofTab ρ X₀ (tab x) ∈ env ρ d X₀ := by
  have r := (mem_filter.1 h₀).2
  have t : ∀ g j, total ρ (ofTab ρ X₀ (tab x)) g j = total ρ X₀ g j := fun g j => by
    rw [total_eq, to_of]; exact (x g).2.1 j
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_, fun j => ?_⟩, fun i hi => ?_, fun g j => (t g j).symm⟩
  · rcases hi : ρ i with _ | g
    · simp only [ofTab_none _ hi]; exact r.1 i
    · simp only [ofTab_some _ hi]; exact (x g).2.2 _
  · have e := r.2 j
    rw [col_sum (ρ := ρ) X₀] at e
    rw [col_sum (ρ := ρ), sum_congr rfl fun g _ => t g j]
    refine Eq.trans ?_ e
    congr 2; ext i; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hi => by rw [ofTab_none _ hi]
  · funext j; rw [ofTab_none _ hi]

lemma tab_split (X : Table n) (h : X ∈ env ρ d X₀) : tab (split X h) = toTab ρ X := rfl

/-- Sums over the environment are sums over the fillings. -/
lemma sum_env (h₀ : X₀ ∈ tables n d) (P : Table n → Prop) (F : Table n → ℝ) :
    ∑ X ∈ env ρ d X₀ with P X, F X = ∑ x : (∀ g, Filling (size ρ) (total ρ X₀) d g) with P (ofTab ρ X₀ (tab x)), F (ofTab ρ X₀ (tab x)) := by
  symm
  refine sum_nbij (fun x => ofTab ρ X₀ (tab x)) ?_ ?_ ?_ fun _ _ => rfl
  · intro x hx; exact mem_filter.2 ⟨of_mem h₀ x, (mem_filter.1 hx).2⟩
  · intro x _ y _ hxy
    have := congrArg (toTab ρ) hxy
    simp only [to_of] at this
    exact tab_inj this
  · intro X hX
    obtain ⟨h1, h2⟩ := mem_filter.1 hX
    have e : ofTab ρ X₀ (tab (split X h1)) = X := of_to (mem_filter.1 h1).2.1
    exact ⟨split X h1, mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [e]; exact h2⟩), e⟩

lemma card_env (h₀ : X₀ ∈ tables n d) (P : Table n → Prop) :
    (#{X ∈ env ρ d X₀ | P X} : ℝ) = #{x : (∀ g, Filling (size ρ) (total ρ X₀) d g) | P (ofTab ρ X₀ (tab x))} := by
  have := sum_env (ρ := ρ) h₀ P fun _ => 1
  simpa only [sum_const, nsmul_eq_mul, mul_one] using this

lemma off_iff (F : Finset G) (x y : ∀ g, Filling (size ρ) (total ρ X₀) d g) :
    Off ρ F (ofTab ρ X₀ (tab x)) (ofTab ρ X₀ (tab y)) ↔ ∀ g, g ∉ F → y g = x g := by
  constructor
  · intro h g hg
    refine Subtype.ext (funext fun a => funext fun j => ?_)
    have := congrFun (h ((num ρ g).symm a) fun g' hg' e => hg (by
      rw [((num ρ g).symm a).2] at e; rw [Option.some_injective _ e]; exact hg')) j
    rw [ofTab_some _ ((num ρ g).symm a).2, ofTab_some _ ((num ρ g).symm a).2] at this
    simpa [tab] using this.symm
  · intro h i hi
    funext j
    rcases e : ρ i with _ | g
    · rw [ofTab_none _ e, ofTab_none _ e]
    · rw [ofTab_some _ e, ofTab_some _ e]; unfold tab
      rw [h g fun hg => hi g hg e]

/-- Admissible laws on the fillings give admissible laws on the tables of the environment. -/
theorem admissible_of (h₀ : X₀ ∈ tables n d) {W : Table n → ℝ} {l : ℕ} {α β : ℝ}
    (h : BallsAbs.Admissible (unif (size ρ) (total ρ X₀) d) (fun x => W (ofTab ρ X₀ (tab x))) l α β) : Admissible ρ d X₀ W l α β := by
  have back : ∀ X, (hX : X ∈ env ρ d X₀) → ofTab ρ X₀ (tab (split X hX)) = X := fun X hX => of_to (mem_filter.1 hX).2.1
  refine ⟨fun X hX => ?_, ?_, fun F hF X₁ hX₁ E hE => ?_⟩
  · have := h.full (split X hX); simp only [back] at this; exact this
  · have := sum_env (ρ := ρ) h₀ (fun _ => True) W
    simp only [filter_true] at this
    rw [this]; exact h.one
  · have hE' : BallsAbs.Only F fun x : (∀ g, Filling (size ρ) (total ρ X₀) d g) => E (ofTab ρ X₀ (tab x)) := by
      intro x y hxy
      refine hE _ _ fun i g hg hi => funext fun j => ?_
      rw [ofTab_some _ hi, ofTab_some _ hi]; unfold tab; rw [hxy g hg]
    have c := h.close F hF (split X₁ hX₁) _ hE'
    have e1 : BallsAbs.pr (BallsAbs.prod (unif (size ρ) (total ρ X₀) d)) (fun x => E (ofTab ρ X₀ (tab x))) = (#{X ∈ env ρ d X₀ | E X} : ℝ) / #(env ρ d X₀) := by
      have a1 := card_env (ρ := ρ) h₀ E
      have a2 := card_env (ρ := ρ) h₀ fun _ => True
      simp only [filter_true] at a2
      rw [a1, a2, card_univ, Fintype.card_pi]
      unfold BallsAbs.pr BallsAbs.prod unif
      rw [sum_const, nsmul_eq_mul, prod_div_distrib, prod_const_one, mul_one_div]
      push_cast; congr!
    rw [e1] at c
    unfold BallsAbs.cprob BallsAbs.pr at c
    have s1 := sum_env (ρ := ρ) h₀ (fun X => Off ρ F X₁ X ∧ E X) W
    have s2 := sum_env (ρ := ρ) h₀ (fun X => Off ρ F X₁ X) W
    have o : ∀ x, Off ρ F X₁ (ofTab ρ X₀ (tab x)) ↔ ∀ g, g ∉ F → x g = split X₁ hX₁ g := fun x => by
      rw [← off_iff, back]
    simp only [o] at s1 s2
    beta_reduce at c
    convert c using 4
    · convert s1
    · convert s2

/-- Tilting the law of the rows by exp(-D) f. The columns are replaced one at a time in the free groups. -/
theorem rows_tilt (l A : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G) (d : ℕ), (∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1) → ∀ X₀ ∈ tables n d,
    ∀ D f : Table n → ℝ,
    (∀ F : Finset G, #F ≤ l → ∀ Y : Table n, Same ρ X₀ Y →
      ∀ Y' : Fin n → Table n, (∀ j, Same ρ X₀ (Y' j) ∧ Off ρ F Y (Y' j) ∧ (∀ i j', j' ≠ j → Y' j i j' = Y i j') ∧ D (Y' j) ≤ D Y) →
        ∑ j, (D Y - D (Y' j)) ^ 2 ≤ (n : ℝ) ^ (-(1 / 4) + δ : ℝ)) →
    (∀ X ∈ env ρ d X₀, 0 < f X) → (∀ F : Finset G, #F ≤ l → ∀ X ∈ env ρ d X₀, ∀ Y ∈ env ρ d X₀, Off ρ F Y X → f X ≤ (1 + δ) * f Y) →
      Admissible ρ d X₀ (fun X => Real.exp (-D X) * f X / ∑ Y ∈ env ρ d X₀, Real.exp (-D Y) * f Y) l ε (1 / (n : ℝ) ^ A) := by
  obtain ⟨δ, d0, H⟩ := BallsTilt.tilt l A hε
  refine ⟨δ, d0, ?_⟩
  filter_upwards [H] with n H G _ ρ d hρ X₀ h₀ D f hV f0 hf
  have ne : X₀ ∈ env ρ d X₀ := mem_filter.2 ⟨h₀, fun _ _ => rfl, fun _ _ => rfl⟩
  have H := H G (size ρ) (total ρ X₀) d hρ ⟨split X₀ ne⟩ (fun y => D (ofTab ρ X₀ y)) (fun x => f (ofTab ρ X₀ (tab x))) ?_ (fun x => f0 _ (of_mem h₀ x))
    (fun F hF x y hxy => hf F hF _ (of_mem h₀ x) _ (of_mem h₀ y) ((off_iff F y x).2 hxy))
  · refine admissible_of h₀ ?_
    have := sum_env (ρ := ρ) h₀ (fun _ => True) (fun Y => Real.exp (-D Y) * f Y)
    simp only [filter_true] at this
    simp only [this]
    exact H
  · intro F hF y hy _
    -- the minimizers
    have ex : ∀ j, ∃ y', Redraw (total ρ X₀) F j y y' ∧ D (ofTab ρ X₀ y') = lowest (total ρ X₀) (fun y => D (ofTab ρ X₀ y)) F j y := by
      intro j
      have := (((Set.toFinite {y' | Redraw (total ρ X₀) F j y y'}).image fun y => D (ofTab ρ X₀ y))).isCompact.sInf_mem ⟨_, ⟨y, ⟨hy, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl⟩⟩
      obtain ⟨y', h1, h2⟩ := this
      exact ⟨y', h1, h2⟩
    choose y' h1 h2 using ex
    have s : ∀ z : Tab (size ρ) n, (∀ g j, #{i | z g i j = true} = total ρ X₀ g j) → Same ρ X₀ (ofTab ρ X₀ z) := fun z hz =>
      ⟨fun i hi => funext fun j => (ofTab_none z hi j).symm, fun g j => by rw [total_eq (ofTab ρ X₀ z), to_of, hz]⟩
    have := hV F hF (ofTab ρ X₀ y) (s y hy) (fun j => ofTab ρ X₀ (y' j)) fun j => ⟨s _ (h1 j).1, fun i hi => funext fun j' => ?_, fun i j' hj' => ?_, ?_⟩
    · simp only [h2] at this; exact this
    · rcases e : ρ i with _ | g
      · rw [ofTab_none _ e, ofTab_none _ e]
      · rw [ofTab_some _ e, ofTab_some _ e, (h1 j).2.1 g fun hg => hi g hg e]
    · rcases e : ρ i with _ | g
      · rw [ofTab_none _ e, ofTab_none _ e]
      · rw [ofTab_some _ e, ofTab_some _ e, (h1 j).2.2 _ _ _ hj']
    · rw [h2]
      exact csInf_le (Set.toFinite _ |>.image _).bddBelow ⟨y, ⟨hy, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl⟩

end BallsRows
