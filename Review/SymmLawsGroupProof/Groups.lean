module

public import Review.SymmLawsGroupProof.Join
public import Review.SymmetricQuadratic.Solution

@[expose] public section

/-! # The background made of groups -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

/-- Letters of a hollow symmetric matrix of order `b` and small rank inside consecutive groups of size
`b`, the letter `c` between groups. -/
def groups {b : ℕ} (hb : 0 < b) (g : Fin b × Fin b → κ) (c : κ) (m : ℕ) : Fin m × Fin m → κ := fun e =>
  if e.1.1/b = e.2.1/b then g (⟨e.1.1%b, Nat.mod_lt _ hb⟩, ⟨e.2.1%b, Nat.mod_lt _ hb⟩) else c

theorem groups_entry (val : κ → ℂ) {b : ℕ} (hb : 0 < b) (g : Fin b × Fin b → κ) (c : κ) {m : ℕ} (i j : Fin m) :
    matrixOf val .hollow (groups hb g c m) i j = if i.1/b = j.1/b then
      matrixOf val .hollow g ⟨i.1%b, Nat.mod_lt _ hb⟩ ⟨j.1%b, Nat.mod_lt _ hb⟩ else val c := by
  have up : ∀ i j : Fin m, i < j → matrixOf val .hollow (groups hb g c m) i j = if i.1/b = j.1/b then
      matrixOf val .hollow g ⟨i.1%b, Nat.mod_lt _ hb⟩ ⟨j.1%b, Nat.mod_lt _ hb⟩ else val c := by
    intro i j h
    have h' : i.1 < j.1 := h
    rw [matrixOf_upper val _ _ h]
    unfold groups
    simp only
    split
    · next e =>
      rw [matrixOf_upper val _ _ (by
        simp only [Fin.lt_def]
        have h1 := Nat.div_add_mod i.1 b; have h2 := Nat.div_add_mod j.1 b
        rw [e] at h1; omega)]
    · rfl
  rcases lt_trichotomy i j with h | h | h
  · exact up i j h
  · subst h; simp [matrixOf]
  · rw [hollow_symm, up j i h]
    by_cases e : i.1/b = j.1/b
    · rw [ite_eq_left e, ite_eq_left e.symm, hollow_symm]
    · rw [ite_eq_right e, ite_eq_right fun h => e h.symm]

theorem rank_sum {I J S : Type} [Fintype I] [Fintype J] (s : Finset S) (f : S → Matrix I J ℂ) {r : ℕ} (h : ∀ x ∈ s, (f x).rank ≤ r) :
    (∑ x ∈ s, f x).rank ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have := rank_add (f a) (∑ x ∈ s, f x)
    have h1 := h a (mem_insert_self _ _)
    have h2 := ih fun x hx => h x (mem_insert_of_mem hx)
    rw [Nat.add_mul]; omega

theorem const_rank {I J : Type} [Fintype I] [Fintype J] (x : ℂ) : (Matrix.of fun (_ : I) (_ : J) => x).rank ≤ 1 := by
  have : (Matrix.of fun (_ : I) (_ : J) => x) = vecMulVec (fun _ => x) (fun _ => 1) := by
    ext; simp [vecMulVec_apply]
  rw [this]; exact rank_vecMulVec_le _ _

theorem groups_visible (val : κ → ℂ) {b : ℕ} (hb : 0 < b) (g : Fin b × Fin b → κ) (c : κ) (m : ℕ) :
    visible (matrixOf val .hollow (groups hb g c m)) (val c) ≤ (m/b+1)*((matrixOf val .hollow g).rank+1) + 1 := by
  set P := matrixOf val .hollow (groups hb g c m) with hP
  set H : Matrix (Fin b) (Fin b) ℂ := matrixOf val .hollow g - Matrix.of fun _ _ => val c with hH
  have rH : H.rank ≤ (matrixOf val .hollow g).rank + 1 := by
    have e : H = matrixOf val .hollow g + Matrix.of fun _ _ => -val c := by
      ext i j; simp [hH, sub_eq_add_neg]
    rw [e]; exact (rank_add _ _).trans (add_le_add le_rfl (const_rank _))
  set X : Matrix (Fin m) (Fin m) ℂ := P - Matrix.of fun _ _ => val c with hX
  have rX : X.rank ≤ (m/b+1)*((matrixOf val .hollow g).rank+1) := by
    have e : X = ∑ q ∈ range (m/b+1), (Matrix.of fun (i : Fin m) (x : Fin b) => if i.1/b = q ∧ (⟨i.1%b, Nat.mod_lt _ hb⟩ : Fin b) = x then (1:ℂ) else 0) * H *
        (Matrix.of fun (x : Fin b) (i : Fin m) => if i.1/b = q ∧ (⟨i.1%b, Nat.mod_lt _ hb⟩ : Fin b) = x then (1:ℂ) else 0) := by
      ext i j
      have hi : i.1/b < m/b+1 := Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)
      have t : ∀ q, ((Matrix.of fun (i : Fin m) (x : Fin b) => if i.1/b = q ∧ (⟨i.1%b, Nat.mod_lt _ hb⟩ : Fin b) = x then (1:ℂ) else 0) * H *
        (Matrix.of fun (x : Fin b) (i : Fin m) => if i.1/b = q ∧ (⟨i.1%b, Nat.mod_lt _ hb⟩ : Fin b) = x then (1:ℂ) else 0)) i j =
          if i.1/b = q then (if j.1/b = q then H ⟨i.1%b, Nat.mod_lt _ hb⟩ ⟨j.1%b, Nat.mod_lt _ hb⟩ else 0) else 0 := by
        intro q
        by_cases h1 : i.1/b = q <;> by_cases h2 : j.1/b = q <;> simp [Matrix.mul_apply, h1, h2]
      rw [Matrix.sum_apply, sum_congr rfl fun q _ => t q, sum_ite_eq, ite_eq_left (mem_range.2 hi)]
      rw [hX, Matrix.sub_apply, hP, groups_entry, hH, Matrix.sub_apply]
      by_cases h : i.1/b = j.1/b
      · simp [h]
      · simp [h, Ne.symm h]
    rw [e]
    refine (rank_sum (range (m/b+1)) _ (r := (matrixOf val .hollow g).rank+1) fun q _ => ?_).trans (by simp)
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans rH)
  have e : Matrix.fromCols X (Matrix.of fun (_ : Fin m) (_ : Unit) => val c) =
      X * Matrix.fromCols (1 : Matrix (Fin m) (Fin m) ℂ) 0 + (Matrix.of fun (_ : Fin m) (_ : Unit) => val c) * Matrix.fromCols 0 1 := by
    rw [mul_fromCols, mul_fromCols]
    ext i (j | j) <;> simp
  unfold visible
  rw [← hX, e]
  exact (rank_add _ _).trans (add_le_add ((rank_mul_le_left _ _).trans rX) ((rank_mul_le_left _ _).trans (const_rank _)))

theorem groups_mono (val : κ → ℂ) {b : ℕ} (hb : 0 < b) (g : Fin b × Fin b → κ) (c : κ) {m m' : ℕ} (h : m ≤ m') :
    visible (matrixOf val .hollow (groups hb g c m)) (val c) ≤ visible (matrixOf val .hollow (groups hb g c m')) (val c) := by
  unfold visible
  refine le_trans (le_of_eq ?_) (rank_sub _ (Fin.castLE h) (Sum.map (Fin.castLE h) id))
  congr 1
  ext i (j | j)
  · simp [groups_entry]
  · simp

theorem visible_none (val : κ → ℂ) (β : Fin 0 × Fin 0 → κ) (c : ℂ) : visible (matrixOf val .hollow β) c = 0 := by
  have := rank_le_card_height (Matrix.fromCols (matrixOf val .hollow β - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin 0) (_ : Unit) => c))
  simpa [visible] using this

theorem groups_dev {b : ℕ} (hb : 0 < b) (g : Fin b × Fin b → κ) (c : κ) (m : ℕ) :
    (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ groups hb g c m e ≠ c).card ≤ m*b := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin m)) ×ˢ range b) (fun e => (e.1, e.2.1%b))
    (fun e _ => by simp [Nat.mod_lt _ hb]) fun e he e' he' h => ?_).trans (by simp)
  have q : ∀ e : Fin m × Fin m, e ∈ (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ groups hb g c m e ≠ c) → e.1.1/b = e.2.1/b := by
    intro e he
    by_contra hh
    exact (mem_filter.1 he).2.2 (by unfold groups; rw [ite_eq_right hh])
  have h1 := q e he; have h2 := q e' he'
  simp only [Prod.mk.injEq] at h
  refine Prod.ext h.1 (Fin.ext ?_)
  rw [← Nat.div_add_mod e.2.1 b, ← Nat.div_add_mod e'.2.1 b, ← h1, ← h2, h.1, h.2]

/-- Hollow symmetric letters of rank `O(√b)` for every order `b`. -/
theorem small_group (val : κ → ℂ) (z : κ → ℤ) (hv : Function.Injective val) (z1 : ∑ a, z a = 1) (z0 : ∑ a, (z a : ℂ) * val a = 0) :
    ∃ C : ℕ, ∀ b : ℕ, ∃ g : Fin b × Fin b → κ, (matrixOf val .hollow g).rank^2 ≤ C*b := by
  have ne : Nonempty κ := by
    by_contra h; rw [not_nonempty_iff] at h; simp at z1
  obtain ⟨C, hC⟩ := FiniteMath.Verification.SymmetricQuadratic.rank_bound (univ.image val) (by
    refine ⟨fun x => z (Function.invFun val x), ?_, ?_⟩
    · rw [sum_image fun _ _ _ _ h => hv h, ← z1]
      exact sum_congr rfl fun a _ => by rw [Function.leftInverse_invFun hv]
    · rw [sum_image fun _ _ _ _ h => hv h, ← z0]
      exact sum_congr rfl fun a _ => by
        change z (Function.invFun val (val a)) • val a = _
        rw [Function.leftInverse_invFun hv, zsmul_eq_mul])
  refine ⟨C, fun b => ?_⟩
  obtain ⟨A, ⟨a1, a2, a3⟩, hA⟩ := hC b false
  have : ∀ e : Fin b × Fin b, ∃ a, e.1 < e.2 → val a = A e.1 e.2 := by
    intro e
    by_cases h : e.1 < e.2
    · obtain ⟨a, -, ha⟩ := mem_image.1 (a2 _ _ h); exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary κ, fun h' => absurd h' h⟩
  choose g hg using this
  refine ⟨g, ?_⟩
  have e : matrixOf val .hollow g = A := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · rw [matrixOf_upper val _ _ h]; exact hg (i, j) h
    · subst h; rw [a1]; simp [matrixOf]
    · rw [hollow_symm, matrixOf_upper val _ _ h]
      have := a3 j i
      simp only [Bool.false_eq_true, ite_false] at this
      rw [this]; exact hg (j, i) h
  rw [e]; exact hA

theorem pick_block (f : ℕ → ℕ) (hf : Monotone f) {n t : ℕ} (htn : t ≤ n) (hn : f n ≤ t) (h0 : f 0 = 0) :
    ∃ m ≤ n, m + t = n + f m := by
  have ex : ∃ m, n + f m ≤ m + t := ⟨n, by omega⟩
  set m := Nat.find ex with hm
  have h1 : n + f m ≤ m + t := Nat.find_spec ex
  have h2 : m ≤ n := Nat.find_min' ex (by omega)
  refine ⟨m, h2, ?_⟩
  by_cases h : m = 0
  · rw [h, h0] at h1 ⊢; omega
  · have h3 := Nat.find_min ex (show m-1 < m by omega)
    have h4 := hf (Nat.sub_le m 1)
    omega

theorem pick_hubs (f : ℕ → ℕ) (hf : Monotone f) {n t : ℕ} (hn : f n < t + 3) (h2 : t + 3 ≤ 2*n) :
    ∃ a ≤ n, ∃ u, 3 ≤ u ∧ u ≤ 4 ∧ 2*a + f (n-a) = t + u := by
  have ex : ∃ a, t + 3 ≤ 2*a + f (n-a) := ⟨n, by omega⟩
  set a := Nat.find ex with ha
  have h1 : t + 3 ≤ 2*a + f (n-a) := Nat.find_spec ex
  have h3 : a ≤ n := Nat.find_min' ex (by omega)
  have a0 : a ≠ 0 := by
    intro h; rw [h] at h1; simp at h1; omega
  have h4 := Nat.find_min ex (show a-1 < a by omega)
  have h5 := hf (show n - a ≤ n - (a-1) by omega)
  exact ⟨a, h3, 2*a + f (n-a) - t, by omega, by omega, by omega⟩

end FiniteMath.SymmLaws
