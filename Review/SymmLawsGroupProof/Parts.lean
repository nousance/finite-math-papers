module

public import Review.SymmLawsGroupProof.Counts

@[expose] public section

/-! # A less likely zero with prescribed zero diagonal -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

theorem rank_of_sub {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (M : Matrix I I ℂ) (g : J → I)
    (h : (M.submatrix g g).det ≠ 0) : Fintype.card J ≤ M.rank :=
  card_le_rank' M g fun v hv => eq_zero_of_mulVec_eq_zero h (by
    funext k; simpa [Matrix.mulVec, dotProduct] using hv k)

theorem const_det (val : κ → ℂ) {k : Kind} (hk : k ≠ .free) (x : κ) (hx : val x ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (ha : k = .alternating → Even s) : (matrixOf val k (fun _ : Fin s × Fin s => x)).det ≠ 0 := by
  cases k with
  | free => exact absurd rfl hk
  | hollow => exact const_hollow val x hx hs
  | alternating => exact const_alternating val x hx (ha rfl)

theorem place_block (val : κ → ℂ) (k : Kind) {a m h : ℕ} (Y : Fin a → Fin m → κ) (β : Fin m × Fin m → κ) (c : κ) (i j : Fin a) :
    matrixOf val k (place (fun _ _ => c) Y β) (Fin.castAdd m i) (Fin.castAdd m j) =
      matrixOf val k (fun _ : Fin (a+h) × Fin (a+h) => c) (Fin.castAdd h i) (Fin.castAdd h j) := by
  have pl : ∀ i j : Fin a, place (fun _ _ => c) Y β (Fin.castAdd m i, Fin.castAdd m j) = c := by
    intro i j; simp only [place, Fin.addCases_left]
  have up : ∀ i j : Fin a, i < j → matrixOf val k (place (fun _ _ => c) Y β) (Fin.castAdd m i) (Fin.castAdd m j) =
      matrixOf val k (fun _ : Fin (a+h) × Fin (a+h) => c) (Fin.castAdd h i) (Fin.castAdd h j) := by
    intro i j hij
    rw [matrixOf_upper val k _ (show Fin.castAdd m i < Fin.castAdd m j from hij),
      matrixOf_upper val k _ (show Fin.castAdd h i < Fin.castAdd h j from hij), pl]
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact up i j h1
  · subst h1
    simp only [matrixOf, of_apply, lt_irrefl, ite_false, pl]
  · rw [matrixOf_lower val k _ (show Fin.castAdd m j < Fin.castAdd m i from h1),
      matrixOf_lower val k _ (show Fin.castAdd h j < Fin.castAdd h i from h1), up j i h1]

/-- The probability of rank `t`, or of rank at most `t`. -/
def rankPr (p : κ → ℝ) (val : κ → ℂ) (k : Kind) (n t : ℕ) (exactRank : Bool) : ℝ :=
  pr p fun ω : Fin n × Fin n → κ => if exactRank then (matrixOf val k ω).rank = t else (matrixOf val k ω).rank ≤ t

theorem close {P X M L q δ' h n t D : ℝ} (hX : X ≤ M - L + n*(h+1)) (q0 : 0 ≤ q) (qδ : q ≤ δ') (hn : 0 ≤ n*(h+1))
    (htn : t ≤ n) (hP : P ≤ X*q + (D+n+t)*δ') : P ≤ (M-L)*q + (n*(h+3) + D)*δ' := by
  have h1 : X*q ≤ (M - L + n*(h+1))*q := by gcongr
  have h2 : n*(h+1)*q ≤ n*(h+1)*δ' := by gcongr
  have h3 : t*δ' ≤ n*δ' := by gcongr; linarith
  linarith

theorem parts_exact {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) {k : Kind} (hk : k ≠ .free) (c z : κ) (hz : val z = 0) (hc : val c ≠ 0)
    {n t h : ℕ} (h2 : 2 ≤ h) (ht : h ≤ t) (htn : t ≤ n) (hp : Even (t-h)) (ha : k = .alternating → Even h) :
    0 < rankPr p val k n t true ∧ -lg (rankPr p val k n t true) ≤
      ((n:ℝ)*(n-1)/2 - lead n t) * lg (1/p c) + ((n:ℝ)*(h+3) + (n*(n/h) : ℕ)) * lg (1/δ) := by
  have hh : 0 < h := by omega
  have p1 : p c ≤ 1 := by rw [← h1]; exact single_le_sum (fun b _ => δ0.le.trans (hδ b)) (mem_univ c)
  have pc : 0 < p c := δ0.trans_le (hδ c)
  have q0 : 0 ≤ lg (1/p c) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ pc]; linarith)
  have qδ : lg (1/p c) ≤ lg (1/δ) := lg_mono (by positivity) (one_div_le_one_div_of_le δ0 (hδ c))
  have ntr : (t:ℝ) ≤ n := by exact_mod_cast htn
  have Bd := const_det val hk c hc h2 ha
  have Dn : ∀ m ≤ n, (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧
      (if parts hh e.1 = parts hh e.2 then z else c) ≠ c).card ≤ n*(n/h) := by
    intro m hm
    refine (card_le_card fun e he => ?_).trans ((parts_same (m := m) hh).trans
      (Nat.mul_le_mul hm (Nat.div_le_div_right hm)))
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨he.1, by by_contra h; exact he.2 (by rw [ite_eq_right h])⟩
  rcases le_total ((n:ℝ)*t/2 - (t:ℝ)^2/8) ((t:ℝ)^2/2) with hr | hr
  · obtain ⟨a, rfl⟩ : ∃ a, t = a + h := ⟨t-h, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
    obtain ⟨ρ, hρ⟩ := (parts_surjective (m := m) hh (by omega)).hasRightInverse
    have key := free_branch δ0 hδ δ1 h1 val k (D := (a+m)*((a+m)/h)) c (fun _ _ : Fin a => c)
      (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c)
      (matrixOf val k (fun _ : Fin h × Fin h => c)) (fun j => some (parts hh j))
      (fun i j => parts_back val k hk z c hz hh i j) (fun j hj => by simp at hj) (Dn m (by omega)) (by
        have := rank_of_sub (J := Fin (a+h)) (matrixOf val k (place (fun _ _ : Fin a => c) (fun _ _ => c)
          (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c)))
          (Fin.addCases (Fin.castAdd m) fun q => Fin.natAdd a (ρ q)) ?_
        · simpa using this
        have e : (matrixOf val k (place (fun _ _ : Fin a => c) (fun _ _ => c)
          (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c))).submatrix
          (Fin.addCases (Fin.castAdd m) fun q => Fin.natAdd a (ρ q)) (Fin.addCases (Fin.castAdd m) fun q => Fin.natAdd a (ρ q)) =
          matrixOf val k (fun _ : Fin (a+h) × Fin (a+h) => c) := by
          ext i j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp only [submatrix_apply, Fin.addCases_left]
            exact place_block val k _ _ _ i j
          · simp only [submatrix_apply, Fin.addCases_left, Fin.addCases_right]
            rw [matrixOf_upper val k _ (show Fin.castAdd m i < Fin.natAdd a (ρ j) by simp [Fin.lt_def]; omega),
              matrixOf_upper val k _ (show Fin.castAdd h i < Fin.natAdd a j by simp [Fin.lt_def]; omega), place_cross]
          · simp only [submatrix_apply, Fin.addCases_left, Fin.addCases_right]
            rw [matrixOf_lower val k _ (show Fin.castAdd m j < Fin.natAdd a (ρ i) by simp [Fin.lt_def]; omega),
              matrixOf_lower val k _ (show Fin.castAdd h j < Fin.natAdd a i by simp [Fin.lt_def]; omega),
              matrixOf_upper val k _ (show Fin.castAdd m j < Fin.natAdd a (ρ i) by simp [Fin.lt_def]; omega),
              matrixOf_upper val k _ (show Fin.castAdd h j < Fin.natAdd a i by simp [Fin.lt_def]; omega), place_cross]
          · simp only [submatrix_apply, Fin.addCases_right]
            rw [back_block val k _ (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c) (fun i j _ => by rw [place_inr]),
              parts_back val k hk z c hz hh, hρ, hρ, back_block val k _ (fun _ : Fin h × Fin h => c) (fun _ _ _ => rfl)]
            rfl
        rw [e]
        refine const_det val hk c hc (by omega) fun h' => ?_
        have := ha h'; rw [Nat.add_sub_cancel] at hp; exact hp.add this)
    refine ⟨by simpa [rankPr] using key.1, ?_⟩
    refine close (block_lead rfl rfl htn hr) q0 qδ (by positivity) ntr ?_
    simpa [rankPr] using key.2
  · obtain ⟨a, ha'⟩ := hp
    obtain rfl : t = 2*a + h := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n-a, by omega⟩
    obtain ⟨ρ, hρ⟩ := (parts_surjective (m := m) hh (by omega)).hasRightInverse
    have key := hub_branch δ0 hδ δ1 h1 val k (a := a) (D := (a+m)*((a+m)/h)) c z (by rw [hz]; exact hc.symm)
      (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c)
      (matrixOf val k (fun _ : Fin h × Fin h => c)) Bd (fun j => some (parts hh j))
      (fun i j => parts_back val k hk z c hz hh i j) (fun j hj => by simp at hj) ρ (fun q => by rw [hρ]) (by omega) (Dn m (by omega))
    refine ⟨by simpa [rankPr] using key.1, ?_⟩
    refine close (hub_lead rfl rfl (by omega) hr) q0 qδ (by positivity) ntr ?_
    simpa [rankPr] using key.2

end FiniteMath.SymmLaws
