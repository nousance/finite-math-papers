module

public import Review.SymmTypesProof.Lower

@[expose] public section

/-! # All tables with prescribed counts -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

variable {L : Finset ℂ}

/-- Tables of the model with prescribed counts. -/
def allTables (k : Kind) (n : ℕ) (m : ↥L → ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ), (∀ i < n, k.diag L (δ i)) ∧ (∀ l, cnt n ω l = m l) ∧ A = tab k n ω δ}

theorem allTables_finite (k : Kind) (n : ℕ) (m : ↥L → ℕ) : (allTables k n m).Finite := by
  have : allTables k n m ⊆ ⋃ T ∈ (range (n+1) : Finset ℕ), exactly k n m T := by
    rintro A ⟨ω, δ, h1, h2, h3⟩
    simp only [Set.mem_iUnion]
    exact ⟨A.rank, mem_range.2 (Nat.lt_succ_of_le ((rank_le_card_width _).trans (by simp))), ω, δ, h1, h2, h3, rfl⟩
  exact (Set.Finite.biUnion (Finset.finite_toSet _) fun T _ => exactly_finite k n m T).subset this

theorem occ_cnt {n : ℕ} (ω : ℕ → ℕ → ↥L) (l : ↥L) : occ (fun e : ↥(prs n) => ω e.1.1 e.1.2) l = cnt n ω l := by
  unfold occ cnt
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, h, rfl⟩; exact ⟨x.2, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩

theorem total_bounds (hL : 2 ≤ L.card) (k : Kind) (n : ℕ) (m : ↥L → ℕ) (hm : ∑ l, m l = n.choose 2) :
    Nat.multinomial univ m ≤ (allTables k n m).ncard ∧ (allTables k n m).ncard ≤ Nat.multinomial univ m * L.card^n := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < L.card by omega)
  have hm' : ∑ l, m l = Fintype.card ↥(prs n) := by rw [Fintype.card_coe, prs_card]; exact hm
  obtain ⟨𝒜, card𝒜, mem𝒜⟩ := fill_set (P := ↥(prs n)) m hm'
  rw [← card𝒜]
  constructor
  · obtain ⟨d, hd⟩ : ∃ d, k.diag L d := by cases k; exacts [⟨c, hc⟩, ⟨0, rfl⟩, ⟨0, rfl⟩]
    let ex : (↥(prs n) → ↥L) → ℕ → ℕ → ↥L := fun φ i j => if h : (i, j) ∈ prs n then φ ⟨_, h⟩ else ⟨c, hc⟩
    have exφ : ∀ φ, (fun e : ↥(prs n) => ex φ e.1.1 e.1.2) = φ := fun φ => by
      funext e
      have : (e.1.1, e.1.2) ∈ prs n := e.2
      simp only [ex, this, dite_true]
    rw [← card_image_of_injOn (f := fun φ => tab k n (ex φ) fun _ => d) (s := 𝒜), ← Set.ncard_coe_finset]
    · refine Set.ncard_le_ncard ?_ (allTables_finite k n m)
      intro A hA
      obtain ⟨φ, hφ, rfl⟩ := mem_image.1 (mem_coe.1 hA)
      refine ⟨ex φ, fun _ => d, fun _ _ => hd, fun l => ?_, rfl⟩
      rw [← occ_cnt, exφ]; exact (mem𝒜 φ).1 hφ l
    · intro φ _ ψ _ h
      rw [← exφ φ, ← exφ ψ]
      funext e
      have := mem_prs.1 e.2
      exact tab_letters k h this.1 this.2
  · have ch : ∀ A : Matrix (Fin n) (Fin n) ℂ, ∃ x : (↥(prs n) → ↥L) × (Fin n → ↥L), A ∈ allTables k n m → x.1 ∈ 𝒜 ∧
        ∃ ω δ, (∀ i < n, k.diag L (δ i)) ∧ A = tab k n ω δ ∧ (∀ e : ↥(prs n), x.1 e = ω e.1.1 e.1.2) ∧ (k = .free → ∀ i : Fin n, (x.2 i : ℂ) = δ i) := by
      intro A
      by_cases h : A ∈ allTables k n m
      · obtain ⟨ω, δ, h1, h2, h3⟩ := h
        refine ⟨(fun e => ω e.1.1 e.1.2, fun i => if h : δ i ∈ L then ⟨_, h⟩ else ⟨c, hc⟩), fun _ => ⟨(mem𝒜 _).2 fun l => ?_, ω, δ, h1, h3, fun _ => rfl, ?_⟩⟩
        · rw [occ_cnt]; exact h2 l
        · rintro rfl i
          have : δ i ∈ L := h1 i i.2
          simp only [this, dite_true]
      · exact ⟨(fun _ => ⟨c, hc⟩, fun _ => ⟨c, hc⟩), fun h' => absurd h' h⟩
    choose Φ hΦ using ch
    have : (allTables k n m).ncard ≤ (𝒜 ×ˢ (univ : Finset (Fin n → ↥L))).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn Φ (fun A hA => ?_) ?_ (Finset.finite_toSet _)
      · exact mem_coe.2 (mem_product.2 ⟨(hΦ A hA).1, mem_univ _⟩)
      · intro A hA A' hA' h
        obtain ⟨-, ω, δ, h1, h2, h3, h4⟩ := hΦ A hA
        obtain ⟨-, ω', δ', g1, g2, g3, g4⟩ := hΦ A' hA'
        rw [h2, g2]
        refine mat_congr _ _ (fun i j hij hj => ?_) fun i hi => ?_
        · have := h3 ⟨(i, j), mem_prs.2 ⟨hij, hj⟩⟩
          rw [h, g3] at this; exact this.symm
        · by_cases hk : k = .free
          · have := h4 hk ⟨i, hi⟩
            rw [h, g4 hk] at this; exact this.symm
          · have a := h1 i hi; have b := g1 i hi
            cases k
            · exact absurd rfl hk
            · exact a.trans b.symm
            · exact a.trans b.symm
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at this
    exact this

/-- The logarithm of the number of all tables is `M` times the entropy up to a linear error. -/
theorem total_log (hL : 2 ≤ L.card) (k : Kind) {n : ℕ} (hn : 2 ≤ n) (m : ↥L → ℕ) (hm : ∑ l, m l = n.choose 2) (h0 : ∀ l, 0 < m l) :
    0 < (allTables k n m).ncard ∧ |Real.log (allTables k n m).ncard - ∑ l, (m l:ℝ) * Real.log ((n.choose 2 : ℕ) / m l)| ≤
      (4 * L.card + L.card) * n := by
  obtain ⟨h1, h2⟩ := total_bounds hL k n m hm
  have mp : 0 < Nat.multinomial univ m := Nat.multinomial_pos _ _
  have tp := mp.trans_le h1
  refine ⟨tp, ?_⟩
  have K2 : (2:ℝ) ≤ L.card := by exact_mod_cast hL
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have l1 : Real.log (Nat.multinomial univ m) ≤ Real.log (allTables k n m).ncard := Real.log_le_log (by exact_mod_cast mp) (by exact_mod_cast h1)
  have l2 : Real.log (allTables k n m).ncard ≤ Real.log (Nat.multinomial univ m) + n * L.card := by
    have : Real.log (allTables k n m).ncard ≤ Real.log ((Nat.multinomial univ m : ℝ) * (L.card:ℝ)^n) :=
      Real.log_le_log (by exact_mod_cast tp) (by exact_mod_cast h2)
    refine this.trans ?_
    rw [Real.log_mul (by exact_mod_cast mp.ne') (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < L.card)
    have h3 : (n:ℝ) * Real.log L.card ≤ n * L.card := by gcongr; linarith
    linarith
  have a1 := multi_lower m
  have a2 := multi_upper m
  rw [hm] at a1 a2
  set M : ℝ := ((n.choose 2 : ℕ):ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.choose_pos hn
  have Mn : M + 1 ≤ (n:ℝ)^2 := by rw [hM, choose_real]; nlinarith
  have e : ∑ l, (m l:ℝ) * Real.log (M / m l) = M * Real.log M - ∑ l, (m l:ℝ) * Real.log (m l) := by
    have : M = ∑ l, (m l:ℝ) := by rw [hM, ← hm]; push_cast; rfl
    calc _ = ∑ l, ((m l:ℝ) * Real.log M - (m l:ℝ) * Real.log (m l)) := sum_congr rfl fun l _ => by
            rw [Real.log_div M0.ne' (by exact_mod_cast (h0 l).ne')]; ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← this]
  have lgM : ∀ x : ℝ, 0 ≤ x → x ≤ M → Real.log (x+1) + 1 ≤ 2*n := by
    intro x x0 hx
    have h3 : Real.log (x+1) ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_pow] at h3
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < n)
    push_cast at h3; linarith
  have b1 : ∑ l, (Real.log ((m l:ℝ) + 1) + 1) ≤ L.card * (2*n) := by
    refine (sum_le_sum fun l _ => lgM (m l) (Nat.cast_nonneg _) ?_).trans (le_of_eq ?_)
    · rw [hM, ← hm]; exact_mod_cast single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ l)
    · rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe]
  have b2 := lgM M M0.le le_rfl
  rw [e, abs_le]
  constructor <;> nlinarith

end FiniteMath.SymmTypes
