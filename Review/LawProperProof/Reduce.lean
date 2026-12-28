module

public import Review.LawProperProof.Strip

/-! Every matrix with the prescribed loss of rank passes one of boundedly many
kinds of tests on boundedly many rows and columns. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset JSS.Sparse JSS.Moving
open scoped Classical

variable {q m n k K W : ℕ} [Fact q.Prime]

abbrev Label (n c : ℕ) := Small n c × Small n c × PivotMaps n c

theorem card_Label (n c : ℕ) : Fintype.card (Label n c) ≤ (c+1) * (n+1)^(4*c) := by
  unfold Label
  rw [Fintype.card_prod, Fintype.card_prod]
  refine (Nat.mul_le_mul (card_small n c) (Nat.mul_le_mul (card_small n c) (card_pivotMaps n c))).trans ?_
  rw [Nat.mul_comm 4, pow_mul]
  exact le_of_eq (by ring)

/-- The numerical conditions on a label. -/
structure Valid (m K c : ℕ) (R C : Finset (Fin n)) (r : ℕ) : Prop where
  size : #R + #C ≤ c
  dead : DeadIn m R
  left : r ≤ #R
  right : r ≤ #C
  room : K + r ≤ n
  rows : #R - r < K
  cols : #C - r < K

theorem live_rank (hmn : m ≤ n) (X : Matrix (Fin m) (Fin n) (ZMod q)) (R : Finset (Fin n)) :
    (X.submatrix (fun x : live m R => x.val) id).rank ≤
      ((pad X).submatrix (fun x : R => x.val) id).rank := by
  have h := Matrix.rank_submatrix_le ((pad X).submatrix (fun x : R => x.val) id)
    (fun x : live m R => (⟨Fin.castLE hmn x.val,(mem_live (hmn := hmn)).mp x.property⟩ : R)) id
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext x y
  have : x.val.val < m := x.val.isLt
  simp [pad,this]

theorem col_rank (hmn : m ≤ n) (X : Matrix (Fin m) (Fin n) (ZMod q)) (C : Finset (Fin n)) :
    (X.submatrix id (fun x : C => x.val)).rank ≤
      ((pad X).submatrix id (fun x : C => x.val)).rank := by
  have h := Matrix.rank_submatrix_le ((pad X).submatrix id (fun x : C => x.val))
    (Fin.castLE hmn) id
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext x y
  simp [pad]

theorem pad_self (X : Matrix (Fin n) (Fin n) ℤ_[q]) : pad X = X := by
  ext i j
  simp [pad]

theorem deterministic_cover (hW : 1 ≤ W) (hmn : m ≤ n) (hK : K = k + (n-m))
    (X : Matrix (Fin m) (Fin n) ℤ_[q])
    (hX : (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ m) :
    (∃ R : Small m (pivotBound W K), ((X.map PadicInt.toZMod).submatrix
        (fun x : R.val => x.val) id).rank + k ≤ #R.val) ∨
    (∃ C : Small n (pivotBound W K), ((X.map PadicInt.toZMod).submatrix
        id (fun x : C.val => x.val)).rank + K ≤ #C.val) ∨
    ∃ l : Label n (pivotBound W K), Valid m K (pivotBound W K) l.1.val l.2.1.val l.2.2.1.val ∧
      Test W K l.1.val l.2.1.val l.2.2.2.1 l.2.2.2.2 X ∧
      (m = n → #l.1.val - l.2.2.1.val = 0 → #l.2.1.val - l.2.2.1.val = 0 →
        NoShortRight W (X.map PadicInt.toZMod) ∧ NoShortRight W (X.map PadicInt.toZMod)ᵀ) := by
  have hpad : ((pad X).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + K ≤ n := by
    rw [pad_map (fun z : ℤ_[q] => (z : ℚ_[q])) (by simp) X]
    have := pad_rank (X.map (fun z : ℤ_[q] => (z : ℚ_[q])))
    omega
  obtain ⟨R,C,r,i,j,hc,hi,hj,hsR,hsC,hroom,hrest⟩ := split_claim W K (pad X) hpad
  have hrR : r ≤ #R := by
    let f : Fin r → R := fun u => ⟨i u,hi u⟩
    have hf : Function.Injective f := fun _ _ h => i.injective (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective f hf
  have hrC : r ≤ #C := by
    let f : Fin r → C := fun u => ⟨j u,hj u⟩
    have hf : Function.Injective f := fun _ _ h => j.injective (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective f hf
  have hmap : (pad X).map PadicInt.toZMod = pad (X.map PadicInt.toZMod) :=
    pad_map _ (map_zero _) X
  rw [hmap] at hsR hsC
  have h1 := live_rank hmn (X.map PadicInt.toZMod) R
  have h2 := col_rank hmn (X.map PadicInt.toZMod) C
  have h3 := card_live_ge hmn R
  have h4 := card_live_le hmn R
  have hrows : ((X.map PadicInt.toZMod).submatrix (fun x : live m R => x.val) id).rank ≤ #(live m R) :=
    (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe _)
  by_cases hR : #R - r < K
  · by_cases hC : #C - r < K
    · obtain ⟨hconf,hconf',hY⟩ := hrest hR hC
      right; right
      have dead : DeadIn m R := by
        intro u hu
        by_contra hn
        let x : Fin n → ZMod q := Pi.single u 1
        have hker : ((pad X).map PadicInt.toZMod)ᵀ *ᵥ x = 0 := by
          rw [Matrix.mulVec_single_one]
          funext v
          have : ¬u.val < m := by omega
          simp [pad,this]
        have hcard : (pivotSupport x).card ≤ W := by
          have : pivotSupport x ⊆ {u} := by
            intro v hv
            rw [mem_singleton]
            by_contra hne
            exact mem_pivotSupport.mp hv (Pi.single_eq_of_ne hne _)
          exact (card_le_card this).trans (by simpa using hW)
        have := hconf' x hker hcard u hn
        simp [x] at this
      refine ⟨(⟨R,by omega⟩,⟨C,by omega⟩,⟨⟨r,by omega⟩,(i,j)⟩),⟨hc,dead,hrR,hrC,hroom,hR,hC⟩,
        ⟨by dsimp only; omega,by dsimp only; omega,?_⟩,?_⟩
      · dsimp only
        rw [shift,ite_eq_left ⟨hi,hj⟩]
        exact hY
      · dsimp only
        rintro rfl e1 e2
        rw [pad_self] at hconf hconf' hmap
        rw [← hmap] at hsR hsC
        refine ⟨no_short_of_confined (hsC.trans (by omega)) hconf,?_⟩
        rw [← Matrix.transpose_map] at hconf' ⊢
        refine no_short_of_confined (C := R) ?_ hconf'
        rw [Matrix.transpose_map,← Matrix.transpose_submatrix,Matrix.rank_transpose,hsR]
        omega
    · right; left
      exact ⟨⟨C,by omega⟩,by dsimp only; omega⟩
  · left
    exact ⟨⟨live m R,by omega⟩,by dsimp only; omega⟩

end JSS.Proper
