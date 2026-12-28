module

public import Review.MarginTailProof.Depend

@[expose] public section

/-! # Shrinking the set of observed columns

At each step keep an independent family. A short dependence among distinct
directions modulo its span gives an affine rule with two new nonzero inputs.
The probability of the observed patterns drops by a factor at most 1−η².
Once this stops, color each direction injectively, reusing colors across
directions and reserving a separate palette for words already in the span. -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {I B : Type} [Fintype I] [Fintype B]

def patterns (X : I → Word n) : Finset (I → Bool) := univ.image (col X)

def prob (p : ℝ) (S : Finset (I → Bool)) := ∑ y ∈ S, bt p y

lemma nonneg_bt (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (x : I → Bool) :
    0 ≤ bt p x := bt_nonneg (by linarith) (by linarith) x

lemma prob_le_one (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (S : Finset (I → Bool)) : prob p S ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun x _ _ => nonneg_bt hη p1 p2 x).trans_eq (bt_sum p)

lemma pattern_equiv (p : ℝ) (X : I → Word n) (e : B ≃ I) :
    prob p (patterns (X ∘ e)) = prob p (patterns X) := by
  let E := e.arrowCongr (Equiv.refl Bool)
  have ee (j) : E (col (X ∘ e) j) = col X j := by funext i; simp [E, col]
  have eq : (patterns (X ∘ e)).image E = patterns X := by
    rw [patterns, image_image, patterns, show E ∘ col (X ∘ e) = col X from funext ee]
  unfold prob
  rw [← eq, sum_image E.injective.injOn]
  apply sum_congr rfl
  intro y _
  exact Fintype.prod_equiv e _ _ (fun i => by simp [E])

lemma sum_bt_sum (p : ℝ) (f : (I ⊕ B → Bool) → ℝ) :
    ∑ z, bt p z * f z = ∑ x, bt p x * ∑ y, bt p y * f (Sum.elim x y) := by
  let e := Equiv.sumArrowEquivProdArrow I B Bool
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change bt p (Sum.elim x y) * f (Sum.elim x y) = _
  rw [← mul_assoc]
  unfold bt
  rw [Fintype.prod_sum_type]
  rfl

lemma prob_all [DecidableEq I] (p : ℝ) (S : Finset (I → Bool)) :
    prob p S = ∑ x, bt p x * (if x ∈ S then 1 else 0) := by
  simp [prob, mul_ite]

lemma pattern_drop (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (X : I → Word n)
    (Y : B → Word n) (y : Word n) (μ : I ⊕ B → ℚ) (q : ℚ)
    (fits : Fits (Sum.elim X Y) y μ q) (nz : ∀ i : B, μ (.inr i) ≠ 0)
    (two : ∃ i j : B, i ≠ j) :
    prob p (patterns (Sum.elim X Y)) ≤ prob p (patterns X) * (1 - η ^ 2) := by
  obtain ⟨i,j,ne⟩ := two
  rw [prob_all, sum_bt_sum p (fun z => if z ∈ patterns (Sum.elim X Y) then 1 else 0), prob_all, sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (nonneg_bt hη p1 p2 x)
  by_cases h : x ∈ patterns X
  · rw [ite_eq_left h, one_mul]
    refine le_trans ?_ (two_inputs hη p1 p2 (μ ∘ Sum.inr) (val (μ ∘ Sum.inl) q x)
      ne (nz i) (nz j))
    apply sum_le_sum
    intro z _
    split_ifs with e b
    · rw [mul_one]
    · obtain ⟨j, -, r⟩ := mem_image.1 e
      have u := fits j
      rw [r, val_sum] at u
      exact (b (by rw [u, bit]; split_ifs <;> simp [Binary])).elim
    · rw [mul_zero]; exact nonneg_bt hη p1 p2 z
    · rw [mul_zero]
  · rw [ite_eq_right h, zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro z _
    rw [ite_eq_right, mul_zero]
    intro e
    obtain ⟨j, -, r⟩ := mem_image.1 e
    exact h (mem_image.2 ⟨j, mem_univ _, funext fun i => congrFun r (.inl i)⟩)

/-- A witness of r short dependence steps. -/
def AtStep (η p : ℝ) (S r : ℕ) (W : Finset (Word n)) : Prop :=
  ∃ (l : ℕ) (X : Fin l → Word n), l ≤ r*S ∧ (∀ i, X i ∈ W) ∧ Free X ∧
    prob p (patterns X) ≤ (1 - η^2)^r

lemma step_zero (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (S : ℕ) (W : Finset (Word n)) : AtStep η p S 0 W :=
  ⟨0, Fin.elim0, Nat.zero_le _, fun i => Fin.elim0 i, free_empty hn _,
    by rw [pow_zero]; exact prob_le_one hη p1 p2 _⟩


variable {r S T : ℕ} {W : Finset (Word n)}

lemma next_step (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (X : Fin l → Word n) (size : l ≤ r*S) (inW : ∀ i, X i ∈ W) (hX : Free X)
    (small : prob p (patterns X) ≤ (1 - η^2)^r)
    (D : Finset (Word n)) (sub : D ⊆ W) (short : #D ≤ S) (dep : Fault X D)
    (out : ∀ y ∈ D, ¬ InSpace X y)
    (sep : ∀ y ∈ D, ∀ z ∈ D, y ≠ z → y ∉ line X z) :
    AtStep η p S (r+1) W := by
  obtain ⟨A,y,μ,q,a,hy,ne,f,H,nz,-⟩ := extend_dep hX dep
  have two := outside_two (out y hy) (fun z hz => sep y hy z (a hz) (by rintro rfl; contradiction)) μ q H
  let e := (Fintype.equivFin (Fin l ⊕ A)).symm
  refine ⟨_, (Sum.elim X (enum A)) ∘ e, ?_, ?_, free_equiv f e, ?_⟩
  · have := (card_le_card a).trans short
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Nat.add_mul, one_mul]; omega
  · intro i
    exact Sum.rec (motive := fun z => Sum.elim X (enum A) z ∈ W) inW
      (fun z => sub (a z.2)) (e i)
  · rw [pattern_equiv, pow_succ]
    exact (pattern_drop hη p1 p2 X (enum A) y μ q H nz two).trans
      (mul_le_mul_of_nonneg_right small (by nlinarith))

def palette (S T : ℕ) := 2 * 2 ^ (T*S + 2)

lemma coloring (hn : 0 < n) (X : Fin l → Word n) (size : l ≤ T*S) :
    ∃ f : Word n → Fin (palette S T), ∀ y z, f y = f z → y ≠ z →
      ¬InSpace X y ∧ y ∉ line X z := by
  let a := 2 ^ (T*S + 2)
  have index (D : Finset (Word n)) : ∃ g : Word n → Fin a,
      #D ≤ a → Set.InjOn g (↑D : Set (Word n)) := by
    have a0 : 0 < a := by unfold a; positivity
    let e := D.equivFin
    refine ⟨fun x => if h : x ∈ D ∧ #D ≤ a then Fin.castLE h.2 (e ⟨x, h.1⟩) else ⟨0,a0⟩, ?_⟩
    intro ha x hx y hy eq
    simp only [dite_eq_left (And.intro (show x ∈ D from hx) ha),
      dite_eq_left (And.intro (show y ∈ D from hy) ha)] at eq
    have h : e ⟨x,hx⟩ = e ⟨y,hy⟩ := Fin.ext (congrArg (@Fin.val a) eq)
    exact congrArg Subtype.val (e.injective h)
  choose g hg using index
  let b : Word n → Bool := fun y => decide (InSpace X y)
  let E := Fintype.equivFinOfCardEq (show Fintype.card (Bool × Fin a) = palette S T by
    simp [a,palette])
  refine ⟨fun y => E (b y, g (line X y) y), fun y z eq ne => ?_⟩
  obtain ⟨e, u⟩ := Prod.mk.inj (E.injective eq)
  have same : InSpace X y ↔ InSpace X z := by simpa [b] using e
  have diff (hy : y ∈ line X z) (hz : z ∈ line X y) : False := by
    have q := Subset.antisymm (line_le hy) (line_le hz)
    rw [q] at u
    have sz : #(line X z) ≤ a := (card_line hn X z).trans (by
      rw [Fintype.card_fin]; unfold a; gcongr)
    exact ne (hg (line X z) sz hy (line_self X z) u)
  have mem (w t) (h : InSpace X w) : w ∈ line X t := by
    obtain ⟨μ,q,f⟩ := h
    exact mem_filter.2 ⟨mem_univ _,0,μ,q,fun j => by rw [f j, zero_mul, zero_add]⟩
  have no : ¬InSpace X y := fun h => diff (mem y z h) (mem z y (same.1 h))
  exact ⟨no, fun h => diff h (by rw [line_eq h no]; exact line_self X z)⟩

/-- Unless T extensions occurred, each nonsingleton color is rationally independent
on any set of at most S words. -/
lemma short_colors (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (stop : ¬AtStep η p S T W) :
    ∃ f : Word n → Fin (palette S T), ∀ D ⊆ W, 2 ≤ #D →
      (∀ y ∈ D, ∀ z ∈ D, f y = f z) → ∀ E ⊆ D, #E ≤ S →
      ¬ Fault (Fin.elim0 : Fin 0 → Word n) E := by
  let U := (range (T+1)).filter fun r => AtStep η p S r W
  obtain ⟨r,hr,mx⟩ := exists_max_image U id
    ⟨0, mem_filter.2 ⟨mem_range.2 (by omega),step_zero hn hη p1 p2 S W⟩⟩
  obtain ⟨lt,H⟩ := mem_filter.1 hr
  have more : r < T := by
    have := mem_range.1 lt
    have : r ≠ T := by rintro rfl; contradiction
    omega
  obtain ⟨l,X,size,inW,hX,small⟩ := H
  obtain ⟨f,hf⟩ := coloring hn X (size.trans (Nat.mul_le_mul_right _ more.le))
  refine ⟨f, fun D sub big mono E inc short dep => ?_⟩
  obtain ⟨α,q,ν,u,e⟩ := dep
  have dep : Fault X E := ⟨0,q,ν,u, fun j => by rw [val_nil, ← e]; simp [MarginGain.val]⟩
  have u : AtStep η p S (r+1) W := by
    apply next_step hη p1 p2 X size inW hX small E (inc.trans sub) short dep
    · intro y hy
      obtain ⟨z,hz,ne⟩ := exists_mem_ne (show 1 < #D by omega) y
      exact (hf y z (mono _ (inc hy) _ hz) ne.symm).1
    · exact fun y hy z hz ne => (hf y z (mono _ (inc hy) _ (inc hz)) ne).2
  exact (Nat.not_succ_le_self r) (mx (r+1) (mem_filter.2 ⟨mem_range.2 (by omega),u⟩))

end MarginPoly.Tail
