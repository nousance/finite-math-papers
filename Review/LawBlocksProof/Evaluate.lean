module

public import Review.LawBlocksProof.Marks
public import Review.LawProperProof.Explicit

/-! The expected number of patterns for the fair bit and the fair sign, and its
value for one and two missing dimensions. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Blocks

open Finset JSS.Proper JSS.Moving
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {w : ι → ℝ} {k m n : ℕ}

/-- If every multiplier sends every letter to a letter of mass `c`, a pattern pays `c` for each copy. -/
theorem colMass_uniform (hs : ∑ i, w i = 1) {c : ℝ} (hc : ∀ g : ratios a, ∀ x, atom a w ((g:F) * a x) = c)
    {f : Row (Fin m) a} (hf : f ∈ patterns univ k) {z : ℕ} (h0 : atom a w 0 ^ n = z * c ^ n) :
    colMass a w f ^ n = (∏ i, zeros z f i : ℕ) * (c^n)^k := by
  obtain ⟨adm,hk⟩ := mem_patterns.mp hf
  have hblock (h : Fin m → Option (ratios a)) : JSS.Proper.blockMass a w h = ∏ l, (h l).elim 1 (fun _ => c) := by
    unfold JSS.Proper.blockMass
    have (x : ι) : ∏ l, (h l).elim 1 (fun g => atom a w ((g:F) * a x)) = ∏ l, (h l).elim 1 (fun _ => c) := by
      apply prod_congr rfl
      intro l _
      rcases h l with _ | g
      · rfl
      · exact hc g x
    simp_rw [this]
    rw [← sum_mul,hs,one_mul]
  have hprod : colMass a w f = ∏ l, (match f l with
      | none => 1 | some none => atom a w 0 | some (some _) => c) := by
    rw [colMass_eq adm]
    have step (i : Fin m) : factor (atom a w 0) (JSS.Proper.blockMass a w) f i =
        (match f i with | some none => atom a w 0 | _ => 1) * ∏ l, (copies f i l).elim 1 (fun _ => c) := by
      have nocopy (hne : f i ≠ none) (l : Fin m) : copies f i l = none := by
        rw [Option.eq_none_iff_forall_ne_some]
        intro g hg
        exact hne (adm.2 l i g (copies_eq_some.mp hg)).2.2
      unfold factor
      rcases e : f i with _ | _ | ⟨r,g⟩
      · simp [hblock]
      · simp [nocopy (by simp [e])]
      · simp [nocopy (by simp [e])]
    simp_rw [step]
    rw [prod_mul_distrib,prod_comm,← prod_mul_distrib]
    apply prod_congr rfl
    intro l _
    rcases e : f l with _ | _ | ⟨r,g⟩
    · have : ∀ i, copies f i l = none := fun i => by simp [copies,e]
      simp [this]
    · have : ∀ i, copies f i l = none := fun i => by simp [copies,e]
      simp [this]
    · rw [prod_eq_single r]
      · simp [copies,e]
      · intro i _ hi
        simp [copies,e,hi.symm]
      · simp
  have hcard : (c^n)^k = ∏ l, if f l ≠ none then c^n else 1 := by
    rw [prod_ite,prod_const,prod_const_one,mul_one,← hk]
    rfl
  rw [hprod,← prod_pow,hcard]
  push_cast
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  unfold zeros
  rcases f l with _ | _ | _
  · simp
  · simp [h0]
  · simp

theorem expected_uniform (hs : ∑ i, w i = 1) {c : ℝ}
    (hc : ∀ g : ratios a, ∀ x, atom a w ((g:F) * a x) = c) {z : ℕ} (h0 : atom a w 0 ^ n = z * c ^ n) :
    expected a w k m n = number (ratios a) z m k * (c^n)^k := by
  have h := colMass_sum (α := Fin m) (a := a) hs n k k le_rfl
  rw [Fintype.card_fin] at h
  change _ = expected a w k m n at h
  rw [← h]
  unfold number
  rw [Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun f hf => colMass_uniform hs hc hf h0

theorem ratios_bits : ratios (![0,1] : Fin 2 → F) = {1} := by
  ext g
  rw [mem_ratios,mem_singleton]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    fin_cases x <;> fin_cases y <;> simp_all
  · rintro rfl
    exact ⟨1,1,by simp,by simp,by simp⟩

theorem expected_bits (k m n : ℕ) :
    expected (![0,1] : Fin 2 → F) (fun _ => 1/2) k m n =
      Nat.stirlingSecond (m+1) (m+1-k) * ((1/2:ℝ)^n)^k := by
  have hcard : Fintype.card (ratios (![0,1] : Fin 2 → F)) = 1 := by
    rw [Fintype.card_coe,ratios_bits,card_singleton]
  have hg (g : ratios (![0,1] : Fin 2 → F)) : (g:F) = 1 :=
    mem_singleton.mp ((Finset.ext_iff.mp ratios_bits _).mp g.property)
  rw [← number_bits hcard]
  apply expected_uniform (by simp)
  · intro g x
    rw [hg,one_mul]
    unfold atom
    fin_cases x <;> simp [Fin.sum_univ_two]
  · unfold atom
    simp [Fin.sum_univ_two]

theorem ratios_signs (h2 : (2:F) ≠ 0) : ratios (![1,-1] : Fin 2 → F) = {1,-1} := by
  ext g
  rw [mem_ratios,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    fin_cases x <;> fin_cases y <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨0,0,by simp,by simp,by simp⟩
    · exact ⟨1,0,by simp,by simp,by simp⟩

theorem one_ne_neg (h2 : (2:F) ≠ 0) : (1:F) ≠ -1 := by
  intro h
  apply h2
  calc (2:F) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← h]
    _ = 0 := by ring

theorem expected_signs (h2 : (2:F) ≠ 0) (k : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    expected (![1,-1] : Fin 2 → F) (fun _ => 1/2) k m n =
      2^k * Nat.stirlingSecond m (m-k) * ((1/2:ℝ)^n)^k := by
  have hne := one_ne_neg h2
  have hcard : Fintype.card (ratios (![1,-1] : Fin 2 → F)) = 2 := by
    rw [Fintype.card_coe,ratios_signs h2,card_pair hne]
  have h := number_signs hcard hm k
  have h' : (number (ratios (![1,-1] : Fin 2 → F)) 0 m k : ℝ) = 2^k * Nat.stirlingSecond m (m-k) := by
    rw [h]; push_cast; ring
  rw [← h']
  apply expected_uniform (by simp)
  · intro g x
    have hg : (g:F) = 1 ∨ (g:F) = -1 := by
      have := (Finset.ext_iff.mp (ratios_signs h2) _).mp g.property
      rwa [mem_insert,mem_singleton] at this
    unfold atom
    rcases hg with hg | hg <;> rw [hg] <;> fin_cases x <;> simp [Fin.sum_univ_two,hne,hne.symm]
  · unfold atom
    simp [Fin.sum_univ_two]
    omega

theorem expected_one (a : ι → F) (w : ι → ℝ) (m n : ℕ) :
    expected a w 1 m n = m * atom a w 0^n + m.choose 2 * blockSum a w n 1 := by
  rw [expected_explicit]
  have h : Fintype.piFinset (fun _ : Fin 1 => range (1+1)) = {fun _ => 0,fun _ => 1} := by
    ext c
    rw [Fintype.mem_piFinset,mem_insert,mem_singleton]
    constructor
    · intro h
      have := mem_range.mp (h 0)
      rcases (by omega : c 0 = 0 ∨ c 0 = 1) with h | h
      · exact Or.inl (funext fun i => by rw [Subsingleton.elim i 0,h])
      · exact Or.inr (funext fun i => by rw [Subsingleton.elim i 0,h])
    · rintro (rfl | rfl) <;> simp
  have hne : (fun _ => 0 : Fin 1 → ℕ) ≠ fun _ => 1 := fun h => by simpa using congrFun h 0
  rw [sum_range_succ,sum_range_one,h,sum_pair hne,sum_pair hne]
  have h2 : (m.choose 2 : ℝ) = (m.descFactorial 2 : ℝ) / 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast [Nat.factorial]; ring
  rw [h2]
  simp [Nat.factorial]
  ring

theorem expected_two (a : ι → F) (w : ι → ℝ) (m n : ℕ) :
    expected a w 2 m n = m.choose 2 * (atom a w 0^n)^2 + 3 * m.choose 3 * atom a w 0^n * blockSum a w n 1 +
      m.choose 3 * blockSum a w n 2 + 3 * m.choose 4 * blockSum a w n 1^2 := by
  rw [expected_explicit]
  have sum_pi (f : (Fin 2 → ℕ) → ℝ) : ∑ c ∈ Fintype.piFinset (fun _ : Fin 2 => range (2+1)), f c =
      ∑ x ∈ range 3, ∑ y ∈ range 3, f ![x,y] := by
    rw [← sum_product']
    refine sum_bij' (fun c _ => (c 0,c 1)) (fun p _ => ![p.1,p.2]) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Fintype.mem_piFinset] at hc
      exact mem_product.mpr ⟨hc 0,hc 1⟩
    · intro p hp
      rw [Fintype.mem_piFinset]
      intro i
      obtain ⟨h1,h2⟩ := mem_product.mp hp
      fin_cases i
      · exact h1
      · exact h2
    · intro c _
      funext i
      fin_cases i <;> rfl
    · intro p _; rfl
    · intro c _
      congr 1
      funext i
      fin_cases i <;> rfl
  have h2 : (m.choose 2 : ℝ) = (m.descFactorial 2 : ℝ) / 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast [Nat.factorial]; ring
  have h3 : (m.choose 3 : ℝ) = (m.descFactorial 3 : ℝ) / 6 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast [Nat.factorial]; ring
  have h4 : (m.choose 4 : ℝ) = (m.descFactorial 4 : ℝ) / 24 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast [Nat.factorial]; ring
  simp_rw [sum_pi]
  rw [h2,h3,h4]
  simp [sum_range_succ,Fin.sum_univ_two,Fin.prod_univ_two,Nat.factorial]
  ring

/-- The biased coin. -/
theorem coin_blocks (n : ℕ) : blockSum (![0,1] : Fin 2 → F) ![1/4,3/4] n 1 = (5/8:ℝ)^n ∧
    blockSum (![0,1] : Fin 2 → F) ![1/4,3/4] n 2 = (7/16:ℝ)^n := by
  have hg (g : ratios (![0,1] : Fin 2 → F)) : (g:F) = 1 :=
    mem_singleton.mp ((Finset.ext_iff.mp ratios_bits _).mp g.property)
  let one : ratios (![0,1] : Fin 2 → F) := ⟨1,by rw [ratios_bits]; exact mem_singleton_self _⟩
  have hu (j : ℕ) : blockSum (![0,1] : Fin 2 → F) ![1/4,3/4] n j =
      ((1/4:ℝ)^(j+1) + (3/4:ℝ)^(j+1))^n := by
    unfold blockSum
    rw [sum_eq_single (fun _ => one)]
    · congr 1
      unfold pattern
      simp [one,atom,Fin.sum_univ_two,pow_succ,mul_comm]
    · intro g _ hne
      exact absurd (funext fun i => Subtype.ext ((hg (g i)).trans rfl)) hne
    · simp
  constructor
  · rw [hu]; norm_num
  · rw [hu]; norm_num

end JSS.Blocks
