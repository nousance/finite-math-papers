module

public import Review.ExpansionPivot.Solution
public import Review.ExpansionDivisors.Solution
public import Review.ExpansionSplits.Solution

@[expose] public section

/-!
# Counting all represented normal vectors at a fixed level

A successful witness may choose the prime and the minimizing minor using
the full sample. The event used in the reverse count uses a fixed column
set. Its admissible extensions and the list of prime powers are determined
by those columns alone. The proof charges one lift per trial.
-/

namespace FiniteMath.Review.ExpansionIndex.Sieve

-- public declarations
open scoped Classical
open Matrix Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y Z W : Type*} [Fintype Y]

/-- Zero test on one integer column. -/
def zeroTest {q : ℕ} (g : ι → ZMod q) (y : ι → ℤ) : Prop :=
  g ⬝ᵥ (fun i => (y i : ZMod q)) = 0

/-- Mass of a projected zero test under the original column law. -/
def cost {q : ℕ} (p : Y → ℝ) (u : Y → ι → ℤ) (g : ι → ZMod q) : ℝ :=
  ∑ y, if zeroTest g (u y) then p y else 0

/-- The array of projected columns. -/
def projected {J : Type*} (u : Y → ι → ℤ) (x : J → Y) : Matrix ι J ℤ :=
  Matrix.of fun i j => u (x j) i

-- private helpers
private def cheap {d : ℕ} (p : Y → ℝ) (u : Y → ι → ℤ) (g : ι → ZMod d) (y : Y) : Prop :=
  cost p u g ≤ 16 / (d : ℝ) ∧ zeroTest g (u y)

omit [DecidableEq ι] in
private lemma cheap_le {d : ℕ} (p : Y → ℝ) (u : Y → ι → ℤ) (g : ι → ZMod d) :
    (∑ y, if cheap p u g y then p y else 0) ≤ 16 / (d : ℝ) := by
  by_cases h : cost p u g ≤ 16 / (d : ℝ)
  · simp only [cheap, h, true_and]
    exact h
  · simp only [cheap, h, false_and, ↓reduceIte, sum_const_zero]
    positivity

private def candidate {d : ℕ} (p : Y → ℝ) (u : Y → ι → ℤ) (b : ℝ)
    (g₀ : ι → ZMod d) (x : ι → Y) (t : ℕ) (g : ι → ZMod (d*t)) : Prop :=
  cost p u g ≤ b ∧
  (∃ h : d.Coprime t, ∀ i, (ZMod.chineseRemainder h (g i)).1 = g₀ i) ∧
    g ᵥ* (projected u x).map (Int.castRingHom (ZMod (d*t))) = 0

private def test {d : ℕ} (p : Y → ℝ) (u : Y → ι → ℤ) (b : ℝ)
    (g₀ : ι → ZMod d) (x : ι → Y) (t : ℕ) (y : Y) : Prop :=
  (∃ g, candidate p u b g₀ x t g) ∧
  ∀ g, candidate p u b g₀ x t g → zeroTest g (u y)

omit [DecidableEq ι] in
private lemma test_le {d : ℕ} (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (u : Y → ι → ℤ) (b : ℝ) (hb : 0 ≤ b) (g₀ : ι → ZMod d) (x : ι → Y) (t : ℕ) :
    (∑ y, if test p u b g₀ x t y then p y else 0) ≤ b := by
  by_cases h : ∃ g, candidate p u b g₀ x t g
  · obtain ⟨g,hg⟩ := h
    refine le_trans ?_ hg.1
    unfold cost
    refine sum_le_sum fun y _ => ?_
    split
    · rename_i hy
      rw [ite_eq_left (hy.2 g hg)]
    · split <;> simp [hp]
  · simp only [test, h, false_and, ↓reduceIte, sum_const_zero]
    exact hb

omit [DecidableEq ι] [Fintype Y] in
private lemma col_zero {d : ℕ} {J : Type*} (u : Y → ι → ℤ) (x : J → Y)
    (g : ι → ZMod d) (h : g ᵥ* (projected u x).map (Int.castRingHom (ZMod d)) = 0) (i : J) :
    zeroTest g (u (x i)) := by
  exact congrFun h i

private lemma good_columns {l d t : ℕ} (p : Y → ℝ) (u : Y → ι → ℤ) (x : Fin l → Y)
    (e : ∀ s : Splits.ColumnSet ι l, ι ⊕ ↥(s.valᶜ) ≃ Fin l)
    (he : ∀ s, Set.range (fun j => e s (.inl j)) = ↑s.val ∧ ∀ k, e s (.inr k) = k.val)
    (b : ℝ) (hcop : d.Coprime t) (ht : IsPrimePow t)
    (g : ι → ZMod (d*t)) (hprim : ∃ z, g ⬝ᵥ z = 1)
    (h0 : cost p u (fun i => (ZMod.chineseRemainder hcop (g i)).1) ≤ 16 / (d : ℝ))
    (h1 : cost p u g ≤ b)
    (hex : ∃ I : ι → Fin l, ((projected u x).submatrix id I).det ≠ 0)
    (hg : g ᵥ* (projected u x).map (Int.castRingHom (ZMod (d * t))) = 0) :
    ∃ s : Splits.ColumnSet ι l, ∃ w : ι → ZMod d,
      let y := fun j => x (e s (.inl j))
      (∀ j, cheap p u w (y j)) ∧
      ∃ t' ∈ Divisors.primePowers (projected u y),
        ∀ j : ↥(s.valᶜ), test p u b w y t' (x j.val) := by
  let w : ι → ZMod d := fun i => (ZMod.chineseRemainder hcop (g i)).1
  obtain ⟨I,hI⟩ := Pivot.exists_trial_cover (projected u x) hex hcop ht g hprim hg
  let s : Splits.ColumnSet ι l := ⟨univ.map I, by simp⟩
  have hset : (↑s.val : Set (Fin l)) = Set.range I := by
    ext i
    simp [s, Set.mem_range]
  let J : ι → Fin l := fun i => e s (.inl i)
  have hj : Function.Injective J := fun _ _ h => Sum.inl.inj ((e s).injective h)
  obtain ⟨hdet,htd,hw,hkill,hall⟩ := hI J hj ((he s).1.trans hset)
  let y := fun j => x (J j)
  have hsub : projected u y = (projected u x).submatrix id J := rfl
  refine ⟨s,w,fun j => ⟨h0,col_zero u x w hw _⟩,t,?_,?_⟩
  · rw [Divisors.mem_primePowers]
    exact ⟨ht,htd,hdet⟩
  · intro j
    refine ⟨⟨g,h1,⟨hcop, fun _ => rfl⟩,hkill⟩,?_⟩
    rintro g' ⟨_,⟨_,hext⟩,hk⟩
    exact col_zero u x g' (hall g' hext hk) _

/-- One level of the reverse count for a fixed choice of free positions
and complementary modulus. Each auxiliary outcome z determines an integer
map u z on columns. An entire sample may be used to choose the represented
witness, but no unobserved column is used to select its replacement lift. -/
theorem trial_bound [Fintype Z] {m l : ℕ} (d : ℕ) [NeZero d] (hι : Fintype.card ι ≤ m)
    (p : Y → ℝ) (ν : Z → ℝ) (u : Z → Y → ι → ℤ)
    (witness : (Fin l → Y) → W → Prop) (hit : W → Z → Prop)
    (L b : ℝ) (hb : 0 ≤ b)
    (hp : (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1)
    (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1)
    (hu : ∀ z y i, |u z y i| ≤ (2 : ℤ) ^ m)
    (hchoose : ∀ x, (∃ w, witness x w) →
      ∃ w, witness x w ∧ L ≤ ∑ z, if hit w z then ν z else 0)
    (hrep : ∀ x z w, witness x w → hit w z →
      (∃ I : ι → Fin l, ((projected (u z) x).submatrix id I).det ≠ 0) ∧
      ∃ t : ℕ, ∃ h : d.Coprime t, IsPrimePow t ∧ ∃ g : ι → ZMod (d*t),
        (∃ y, g ⬝ᵥ y = 1) ∧
        cost p (u z) (fun i => (ZMod.chineseRemainder h (g i)).1) ≤ 16 / (d : ℝ) ∧
        cost p (u z) g ≤ b ∧
        g ᵥ* (projected (u z) x).map (Int.castRingHom (ZMod (d * t))) = 0) :
    (∑ x : Fin l → Y, if ∃ w, witness x w then ∏ j, p (x j) else 0) * L ≤
      (l.choose (Fintype.card ι) : ℝ) * 16 ^ Fintype.card ι * (2 * m^2 : ℕ) *
        b ^ (l - Fintype.card ι) := by
  obtain ⟨e,he⟩ := Splits.exists_splits ι l
  refine Splits.fixed_size_bound d p ν witness hit e he
    (fun z _ w _ y => cheap p (u z) w y)
    (fun z _ _ y => Divisors.primePowers (projected (u z) y))
    (fun z s w y t v => ∀ j : ↥(s.valᶜ), test p (u z) b w y t (v j))
    L b (2*m^2) hp hν hchoose ?_ ?_ ?_ hb ?_
  · rintro x z ⟨w,hw,hz⟩
    obtain ⟨hex,t,hcop,ht,g,hprim,h0,h1,hg⟩ := hrep x z w hw hz
    exact good_columns p (u z) x e he b hcop ht g hprim h0 h1 hex hg
  · exact fun z _ w _ => cheap_le p (u z) w
  · intro z s g y _
    exact Divisors.card_primePowers_le _ hι (fun i j => hu z (y j) i)
  · intro z s g y _ t _
    exact ⟨fun _ => test p (u z) b g y t, fun _ => test_le p hp.1 _ _ hb _ _ _, fun _ h => h⟩

end

#print axioms trial_bound

end FiniteMath.Review.ExpansionIndex.Sieve
