module

public import Review.CliqueCountProof.CliqueProfiles

@[expose] public section
/-!
# Finite description bound for a long prefix

We can afford the original labels on the small exterior. Inside the
clique we keep no labels at all. The output of the decoder also uses
one carry and an unrestricted suffix.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*}

def shortSets (s : Finset V) (w : ℕ) := s.powerset.filter fun X => #X ≤ w

@[simp] theorem mem_shortSets {s X : Finset V} {w : ℕ} :
    X ∈ shortSets s w ↔ X ⊆ s ∧ #X ≤ w := by simp [shortSets]

theorem card_shortSets (s : Finset V) (w : ℕ) : #(shortSets s w) ≤ (#s+1)^w := by
  induction w with
  | zero =>
    have h : shortSets s 0 ⊆ {∅} := by intro X hx; simpa using (mem_shortSets.mp hx).2
    simpa using card_le_card h
  | succ w ih =>
    let next := fun X : Finset V => insert X (s.image fun v => insert v X)
    have hc (X : Finset V) : #(next X) ≤ #s+1 := by
      exact (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
    have sub : shortSets s (w+1) ⊆ (shortSets s w).biUnion next := by
      intro X hx
      obtain ⟨hs,hl⟩ := mem_shortSets.mp hx
      obtain h|⟨v,hv⟩ := eq_empty_or_nonempty X
      · exact mem_biUnion.mpr ⟨X,mem_shortSets.mpr ⟨hs,by simp [h]⟩,mem_insert_self ..⟩
      refine mem_biUnion.mpr ⟨X.erase v,mem_shortSets.mpr
        ⟨(erase_subset v X).trans hs,by rw [card_erase_of_mem hv]; omega⟩,?_⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨v,hs hv,insert_erase hv⟩)
    rw [pow_succ]
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ next _ (fun X _ => hc X)).trans
      (Nat.mul_le_mul_right _ ih))

def choices (X : Finset V) (E : Finset (V × V)) :=
  X.powerset.filter fun S : Finset V => (S : Set V).Pairwise fun x y => (x,y) ∈ E

def readSum (X : Finset V) (p : Finset (V × V) × (Finset V → ℕ)) : ℕ :=
  ∑ S ∈ choices X p.1, 2 ^ (p.2 S)

variable [Fintype V]

/-- The surviving exterior vertices. -/
def active (G : SimpleGraph V) (C : Finset V) (q : ℕ) := Cᶜ \ expensive G C q

@[simp] lemma mem_active {G : SimpleGraph V} {C : Finset V} {q : ℕ} {v : V} :
    v ∈ active G C q ↔ v ∈ Cᶜ ∧ #(missed G C v) ≤ q := by
  by_cases h : v ∈ Cᶜ <;> simp [active,expensive,h]

lemma encode_choices (G : SimpleGraph V) (C : Finset V) (q : ℕ) :
    let X := active G C q
    ∃ E ∈ (X ×ˢ X).powerset, choices X E = (outside G C).filter (avoids (expensive G C q)) := by
  intro X
  let E := (X ×ˢ X).filter fun p => G.Adj p.1 p.2
  refine ⟨E,mem_powerset.mpr (filter_subset _ _),?_⟩
  ext S
  rw [choices,mem_filter,mem_powerset,mem_filter,mem_outside]
  constructor
  · rintro ⟨hs,hp⟩
    refine ⟨⟨?_,disjoint_left.mpr fun _ hi => (mem_active.mp (hs hi)).1 |> mem_compl.mp⟩,
      disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2⟩
    intro x hx y hy hne
    exact (mem_filter.mp (hp hx hy hne)).2
  · rintro ⟨⟨hs,hd⟩,he⟩
    have sub : S ⊆ X := fun _ hi =>
      mem_sdiff.mpr ⟨mem_compl.mpr (disjoint_left.mp hd hi),disjoint_left.mp he hi⟩
    exact ⟨sub,fun _ hx _ hy hne => mem_filter.mpr
      ⟨mem_product.mpr ⟨sub hx,sub hy⟩, hs hx hy hne⟩⟩

def sumsFor (X M : Finset V) (F : ℕ) : Finset ℕ :=
  ((X ×ˢ X).powerset ×ˢ profiles X M F).image (readSum X)

def possibleSums (V : Type*) [Fintype V] (w m F : ℕ) :=
  (shortSets (univ : Finset V) w).biUnion fun X =>
    (shortSets X m).biUnion fun M => sumsFor X M F

/-- Cost in numbers of possible descriptions before the carry and suffix. -/
def price (n w m F : ℕ) : ℕ :=
  (n+1)^w * (2^w * (2^(w*w) * (((F+1)*(n+1))^(2^m) * (w*2+1)^F)))

private theorem count_sums (V : Type*) [Fintype V] (w m F : ℕ) :
    #(possibleSums V w m F) ≤ price (Fintype.card V) w m F := by
  have lab := card_shortSets (univ : Finset V) w
  rw [card_univ] at lab
  apply le_trans _ (Nat.mul_le_mul_right _ lab)
  apply card_biUnion_le_card_mul
  intro X hx
  have hw := (mem_shortSets.mp hx).2
  have hm : #(shortSets X m) ≤ 2^w :=
    (card_le_card (filter_subset _ _)).trans
      ((card_powerset X).le.trans (Nat.pow_le_pow_right (by decide) hw))
  apply le_trans _ (Nat.mul_le_mul_right _ hm)
  apply card_biUnion_le_card_mul
  intro M hM
  apply card_image_le.trans
  rw [card_product,card_powerset,card_product]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hw hw)) ?_
  apply (card_profiles X M F).trans
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (Nat.pow_le_pow_right (by decide) (mem_shortSets.mp hM).2))
    (Nat.pow_le_pow_left (by omega) _)

def finish (d : ℕ) (p : ℕ × ℕ × ℕ) := (p.1 / d + p.2.1) * d + p.2.2

def prefixValues (V : Type*) [Fintype V] (w m F q : ℕ) : Finset ℕ :=
  let d := 2^(Fintype.card V-q)
  (possibleSums V w m F ×ˢ range 2 ×ˢ range d).image (finish d)

theorem card_prefixValues (V : Type*) [Fintype V] (w m F q : ℕ) :
    #(prefixValues V w m F q) ≤ price (Fintype.card V) w m F * (2 * 2^(Fintype.card V-q)) := by
  apply card_image_le.trans
  rw [card_product,card_product,card_range,card_range]
  exact Nat.mul_le_mul_right _ (count_sums V w m F)

theorem encode_prefix {G : SimpleGraph V} {C : Finset V} (hc : G.IsClique (C : Set V))
    {w m F q : ℕ} (hq : q ≤ Fintype.card V)
    (hw : #(Cᶜ) ≤ w) (M : Finset V) (sub : M ⊆ active G C q)
    (hm : #M ≤ m)
    (cost : ∑ v ∈ active G C q \ M, #(missed G C v) ≤ F) :
    #(cliques G) ∈ prefixValues V w m F q := by
  let X := active G C q
  let A := (outside G C).filter (avoids (expensive G C q))
  let d := 2^(Fintype.card V-q)
  let a := ∑ S ∈ A, 2 ^ #(common G C S)
  have enc : a ∈ possibleSums V w m F := by
    obtain ⟨E,hE,eq⟩ := encode_choices G C q
    obtain ⟨f,hf,h⟩ := realize_profile G C X M (X \ M) F sdiff_subset cost
    have hx : X ∈ shortSets univ w :=
      mem_shortSets.mpr ⟨subset_univ _,(card_le_card sdiff_subset).trans hw⟩
    refine mem_biUnion.mpr ⟨X,hx,mem_biUnion.mpr ⟨M,mem_shortSets.mpr ⟨sub,hm⟩,
      mem_image.mpr ⟨(E,f),mem_product.mpr ⟨hE,hf⟩,?_⟩⟩⟩
    apply sum_congr eq
    intro S hs
    rw [← eq] at hs
    have hs' := (mem_powerset.mp (mem_filter.mp hs).1)
    have he : S ⊆ M ∪ (X \ M) := by
      intro v hv
      by_cases hvm : v ∈ M
      · exact mem_union_left _ hvm
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hs' hv,hvm⟩)
    exact congrArg (fun b => (2:ℕ)^b) (h S he)
  obtain ⟨c, hc', he⟩ := (expensive_preserves hc q hq).2
  change #(cliques G) / d = a / d + c at he
  refine mem_image.mpr ⟨(a,c,#(cliques G) % d),mem_product.mpr ⟨enc,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hc'),mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩⟩,?_⟩
  dsimp only [finish]
  rw [← he,mul_comm,Nat.div_add_mod]

end CliqueCounts
