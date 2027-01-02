module

public import Review.DiagonalLogProof.Deficiency
public import Review.MarginMatchProof.Moment

@[expose] public section

/-! # Squares whose first rows are equal or complementary -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRepeated
open Finset
open FiniteMath.Verification.DiagonalIdentities
open DiagonalLog (fam mem_fam pr_eq)
open MarginMatch (words card_words)
open scoped Classical

/-- The first t/2 rows are equal and the next t/2 rows are their complement. -/
def Repeated {n : ℕ} (t : ℕ) (H : Fin n → Fin n → Bool) : Prop :=
  (∀ i i' : Fin n, (i : ℕ) < t / 2 → (i' : ℕ) < t / 2 → H i = H i') ∧
    ∀ i i' : Fin n, (i : ℕ) < t / 2 → t / 2 ≤ (i' : ℕ) → (i' : ℕ) < t → ∀ j, H i' j = !H i j

variable {s N q : ℕ}

/-- The square with the row u, repeated and complemented s times, on top of G. -/
def build {n : ℕ} (u : Fin n → Bool) (G : Fin N → Fin n → Bool) : Fin (s + s + N) → Fin n → Bool :=
  Fin.addCases (fun i => Fin.addCases (fun _ : Fin s => u) (fun _ : Fin s => fun j => !u j) i) G

variable {n : ℕ}

theorem b1 (u : Fin n → Bool) (G : Fin N → Fin n → Bool) (i : Fin s) : build u G (Fin.castAdd N (Fin.castAdd s i)) = u := by
  unfold build; rw [Fin.addCases_left, Fin.addCases_left]

theorem b2 (u : Fin n → Bool) (G : Fin N → Fin n → Bool) (i : Fin s) : build u G (Fin.castAdd N (Fin.natAdd s i)) = fun j => !u j := by
  unfold build; rw [Fin.addCases_left, Fin.addCases_right]

theorem b3 (u : Fin n → Bool) (G : Fin N → Fin n → Bool) (i : Fin N) : build (s := s) u G (Fin.natAdd (s + s) i) = G i := by
  unfold build; rw [Fin.addCases_right]

theorem split3 {P : Fin (s + s + N) → Prop} : (∀ i, P i) ↔ (∀ i : Fin s, P (Fin.castAdd N (Fin.castAdd s i))) ∧
    (∀ i : Fin s, P (Fin.castAdd N (Fin.natAdd s i))) ∧ ∀ i : Fin N, P (Fin.natAdd (s + s) i) := by
  constructor
  · exact fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _⟩
  · rintro ⟨h1, h2, h3⟩ i
    exact Fin.addCases (fun i => Fin.addCases h1 h2 i) h3 i

theorem card3 (P : Fin (s + s + N) → Prop) [DecidablePred P] : #{i | P i} = #{i : Fin s | P (Fin.castAdd N (Fin.castAdd s i))} +
    #{i : Fin s | P (Fin.castAdd N (Fin.natAdd s i))} + #{i : Fin N | P (Fin.natAdd (s + s) i)} := by
  simp only [card_filter]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]

theorem col_build (u : Fin n → Bool) (G : Fin N → Fin n → Bool) (j : Fin n) :
    #{i | build (s := s) u G i j = true} = s + #{i | G i j = true} := by
  rw [card3 fun i => build (s := s) u G i j = true]
  simp only [b1, b2, b3]
  cases h : u j <;> simp

theorem filter_congr' (u : Fin n → Bool) : #{j | (!u j) = true} = #{j | ¬ u j = true} :=
  congrArg card (filter_congr fun j _ => by cases u j <;> simp)

theorem card_not {u : Fin n → Bool} {r : ℕ} (h : #{j | u j = true} = r) (hr : n = r + r) : #{j | (!u j) = true} = r := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => u j = true)
  rw [h, card_univ, Fintype.card_fin] at this
  have e : #{j | (!u j) = true} = #{j | ¬ u j = true} := filter_congr' u
  rw [e]; omega

/-- Such squares are pairs of a row and a smaller regular table. -/
theorem count_build (hs : 1 ≤ s) (P : (Fin (s + s + (q + q)) → Fin (s + s + (q + q)) → Bool) → Prop) :
    #{H : Fin (s + s + (q + q)) → Fin (s + s + (q + q)) → Bool | Regular (s + q) (s + q) H ∧ Repeated (s + s) H ∧ P H} =
      #{w : (Fin (s + s + (q + q)) → Bool) × (Fin (q + q) → Fin (s + s + (q + q)) → Bool) |
        (w.1 ∈ words (s + s + (q + q)) (s + q) ∧ Regular (s + q) q w.2) ∧ P (build w.1 w.2)} := by
  have h2 : (s + s) / 2 = s := by omega
  let z : Fin s := ⟨0, hs⟩
  have bk : ∀ H : Fin (s + s + (q + q)) → Fin (s + s + (q + q)) → Bool, Repeated (s + s) H →
      build (s := s) (H (Fin.castAdd _ (Fin.castAdd s z))) (fun i => H (Fin.natAdd (s + s) i)) = H := by
    intro H hH
    funext i
    revert i
    rw [split3]
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [b1]; exact hH.1 _ _ (by simp [h2, z]; try omega) (by simp [h2])
    · rw [b2]; funext j; exact (hH.2 _ _ (by simp [h2, z]; try omega) (by simp [h2]) (by simp) j).symm
    · rw [b3]
  refine card_nbij' (fun H => (H (Fin.castAdd _ (Fin.castAdd s z)), fun i => H (Fin.natAdd (s + s) i))) (fun w => build w.1 w.2) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨h, hR, hP⟩ := (mem_filter.1 hH).2
    refine mem_filter.2 ⟨mem_univ _, ⟨mem_filter.2 ⟨mem_univ _, h.1 _⟩, fun i => h.1 _, fun j => ?_⟩, ?_⟩
    · have h5 := col_build (s := s) (H (Fin.castAdd _ (Fin.castAdd s z))) (fun i => H (Fin.natAdd (s + s) i)) j
      rw [bk H hR, h.2 j] at h5
      exact (Nat.add_left_cancel h5).symm
    · show P (build _ _); rw [bk H hR]; exact hP
  · rintro ⟨u, G⟩ hw
    obtain ⟨⟨hu, hG⟩, hP⟩ := (mem_filter.1 hw).2
    have hu := (mem_filter.1 hu).2
    refine mem_filter.2 ⟨mem_univ _, ⟨?_, fun j => by rw [col_build, hG.2 j]⟩, ⟨?_, ?_⟩, hP⟩
    · rw [split3]
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · simp only [b1]; exact hu
      · simp only [b2]; exact card_not hu (by omega)
      · simp only [b3]; exact hG.1 i
    · rw [split3]
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · rw [split3]
        refine ⟨fun i' _ _ => by show build u G _ = build u G _; rw [b1, b1], fun i' _ h => ?_, fun i' _ h => ?_⟩
        · simp [h2] at h
        · simp [h2] at h; omega
      · intro i' h; simp [h2] at h
      · intro i' h; simp [h2] at h; omega
    · rw [split3]
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · rw [split3]
        refine ⟨fun i' _ h => ?_, fun i' _ _ _ j => by show build u G _ j = !build u G _ j; rw [b1, b2], fun i' _ _ h => ?_⟩
        · simp [h2] at h; omega
        · simp at h
      · intro i' h; simp [h2] at h
      · intro i' h; simp [h2] at h; omega
  · intro H hH; exact bk H (mem_filter.1 hH).2.2.1
  · rintro ⟨u, G⟩ _
    exact Prod.ext (b1 u G z) (funext fun i => b3 u G i)

/-- The rows that meet the first s + s diagonal requirements. -/
def Top (u : Fin (s + s + N) → Bool) : Prop :=
  (∀ i : Fin s, u (Fin.castAdd N (Fin.castAdd s i)) = true) ∧ ∀ i : Fin s, u (Fin.castAdd N (Fin.natAdd s i)) = false

theorem count_top : #{u : Fin (s + s + N) → Bool | u ∈ words (s + s + N) (s + q) ∧ Top u} = N.choose q := by
  rw [← card_words N q]
  let f : (Fin N → Bool) → Fin (s + s + N) → Bool := fun v =>
    Fin.addCases (fun i => Fin.addCases (fun _ : Fin s => true) (fun _ : Fin s => false) i) v
  have f1 : ∀ v i, f v (Fin.castAdd N (Fin.castAdd s i)) = true := fun v i => by simp only [f]; rw [Fin.addCases_left, Fin.addCases_left]
  have f2 : ∀ v i, f v (Fin.castAdd N (Fin.natAdd s i)) = false := fun v i => by simp only [f]; rw [Fin.addCases_left, Fin.addCases_right]
  have f3 : ∀ v i, f v (Fin.natAdd (s + s) i) = v i := fun v i => by simp only [f]; rw [Fin.addCases_right]
  have cnt : ∀ u : Fin (s + s + N) → Bool, Top u → #{j | u j = true} = s + #{j | u (Fin.natAdd (s + s) j) = true} := by
    intro u hu
    rw [card3 fun j => u j = true]
    simp only [hu.1, hu.2]; simp
  refine card_nbij' (fun u j => u (Fin.natAdd (s + s) j)) f ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h1, h2⟩ := (mem_filter.1 hu).2
    have h1 := (mem_filter.1 h1).2
    rw [cnt u h2] at h1
    exact mem_filter.2 ⟨mem_univ _, by simpa using h1⟩
  · intro v hv
    have t : Top (f v) := ⟨f1 v, f2 v⟩
    refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩, t⟩
    rw [cnt _ t]; simp only [f3]; rw [(mem_filter.1 hv).2]
  · intro u hu
    obtain ⟨h1, h2⟩ := (mem_filter.1 hu).2
    funext i; revert i; rw [split3]
    exact ⟨fun i => by rw [f1, h2.1], fun i => by rw [f2, h2.2], fun i => by rw [f3]⟩
  · intro v _; funext i; exact f3 v i

/-- The number of regular tables. -/
def cnt (m n d e : ℕ) : ℕ := #{H : Fin m → Fin n → Bool | Regular d e H}

theorem count_all (hs : 1 ≤ s) :
    #{H : Fin (s + s + (q + q)) → Fin (s + s + (q + q)) → Bool | Regular (s + q) (s + q) H ∧ Repeated (s + s) H} =
      (s + s + (q + q)).choose (s + q) * cnt (q + q) (s + s + (q + q)) (s + q) q := by
  have := count_build (q := q) hs fun _ => True
  simp only [and_true] at this
  rw [this, cnt, ← card_words, ← card_product]
  congr 1
  ext w; simp [mem_product, words]

theorem count_top_all (hs : 1 ≤ s) (A : (Fin (s + s + (q + q)) → Bool) → Prop) (Q : (Fin (q + q) → Fin (s + s + (q + q)) → Bool) → Prop)
    (P : (Fin (s + s + (q + q)) → Fin (s + s + (q + q)) → Bool) → Prop) (hP : ∀ u G, P (build u G) ↔ A u ∧ Q G) :
    #{H : Fin (s + s + (q + q)) → Fin (s + s + (q + q)) → Bool | Regular (s + q) (s + q) H ∧ Repeated (s + s) H ∧ P H} =
      #{u : Fin (s + s + (q + q)) → Bool | u ∈ words (s + s + (q + q)) (s + q) ∧ A u} *
        #{G : Fin (q + q) → Fin (s + s + (q + q)) → Bool | Regular (s + q) q G ∧ Q G} := by
  rw [count_build hs P, ← card_product]
  congr 1
  ext w
  simp only [mem_filter, mem_product, mem_univ, true_and, hP]
  tauto

theorem top_build (u : Fin (s + s + N) → Bool) (G : Fin N → Fin (s + s + N) → Bool) :
    (∀ i : Fin s, build (s := s) u G (Fin.castAdd N (Fin.castAdd s i)) (Fin.castAdd N (Fin.castAdd s i)) = true) ∧
      (∀ i : Fin s, build (s := s) u G (Fin.castAdd N (Fin.natAdd s i)) (Fin.castAdd N (Fin.natAdd s i)) = true) ↔ Top u := by
  unfold Top
  simp only [b1, b2, Bool.not_eq_true']

theorem diag_build (u : Fin (s + s + N) → Bool) (G : Fin N → Fin (s + s + N) → Bool) :
    Prescribed (Function.Embedding.refl _) (build (s := s) u G) ↔ Top u ∧ Prescribed (Fin.natAddEmb (s + s)) G := by
  unfold Prescribed
  rw [split3, ← top_build u G, and_assoc]
  simp only [Function.Embedding.refl_apply, b3]
  rfl

end DiagonalRepeated
