module

public import Review.DiagonalMomentProof.Balance
public import Review.DiagonalIdentitiesProof.Words

@[expose] public section

/-! # The exponential moment of a linear form

The unordered pairs of rows are split into the m involutions i -> c - i of the cyclic group, so a linear form is the
average of m sums over disjoint pairs. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalMoment
open Finset
open DiagonalIdentities (Regular w)
open scoped Classical

variable {m n d e : ℕ}

/-- The value of a bit. -/
def bit (b : Bool) : ℝ := if b = true then 1 else 0

/-- Rows i and j replaced by their intersection and union. -/
def key (i j : Fin m) (H : Fin m → Fin n → Bool) : Fin m → Fin n → Bool :=
  fun r l => if r = i then H i l && H j l else if r = j then H i l || H j l else H r l

/-- Columns where i and j differ. -/
def dis (i j : Fin m) (H : Fin m → Fin n → Bool) : Finset (Fin n) := {l | H i l ≠ H j l}

/-- Row i gets a one at the columns A of the discordant set, row j at the others. -/
def put (i j : Fin m) (H : Fin m → Fin n → Bool) (A : Finset (Fin n)) : Fin m → Fin n → Bool :=
  fun r l => if H i l ≠ H j l then (if r = i then decide (l ∈ A) else if r = j then decide (l ∉ A) else H r l) else H r l

/-- Regular tables. -/
def tables (m n d e : ℕ) : Finset (Fin m → Fin n → Bool) := {H | Regular d e H}

lemma count_split (x : Fin n → Bool) (I : Finset (Fin n)) :
    #{l | x l = true} = #{l ∈ I | x l = true} + #{l ∈ Iᶜ | x l = true} := by
  rw [← card_filter_add_card_filter_not (s := univ.filter fun l => x l = true) (fun l => l ∈ I)]
  congr 2 <;> · ext l; simp [and_comm]

/-- The tables with the same key as H are the tables put i j H A with half the discordant columns in A. -/
lemma fiber {i j : Fin m} (ij : i ≠ j) {H : Fin m → Fin n → Bool} (h : Regular d e H) :
    ∃ k, #(dis i j H) = 2 * k ∧
      (tables m n d e).filter (fun K => key i j K = key i j H) = ((dis i j H).powersetCard k).image (put i j H) := by
  have row : ∀ K : Fin m → Fin n → Bool, (∀ l, l ∉ dis i j H → K i l = K j l) →
      #{l | K i l = true} = #{l ∈ dis i j H | K i l = true} + #{l ∈ (dis i j H)ᶜ | K i l = true} ∧
      #{l | K j l = true} = #{l ∈ dis i j H | K j l = true} + #{l ∈ (dis i j H)ᶜ | K i l = true} := by
    intro K hK
    refine ⟨count_split _ _, ?_⟩
    rw [count_split (K j) (dis i j H)]
    congr 2; ext l; simp only [mem_filter, mem_compl]
    exact and_congr_right fun hl => by rw [hK l hl]
  have out : ∀ l, l ∉ dis i j H → H i l = H j l := by intro l hl; simpa [dis] using hl
  have comp : #{l ∈ dis i j H | H i l = true} + #{l ∈ dis i j H | H j l = true} = #(dis i j H) := by
    rw [← card_filter_add_card_filter_not (s := dis i j H) (fun l => H i l = true)]
    congr 2; ext l; simp only [mem_filter, and_congr_right_iff]
    intro hl; have : H i l ≠ H j l := by simpa [dis] using hl
    cases h1 : H i l <;> cases h2 : H j l <;> simp_all
  have rH := row H out
  rw [h.1 i, h.1 j] at rH
  set k := #{l ∈ dis i j H | H i l = true} with hk
  have ck : #(dis i j H) = 2 * k := by omega
  refine ⟨k, ck, ?_⟩
  ext K
  simp only [mem_filter, mem_image, mem_powersetCard, tables, mem_univ, true_and]
  constructor
  · rintro ⟨hK, kk⟩
    have ki : ∀ l, (K i l && K j l) = (H i l && H j l) := by
      intro l; have := congr_fun (congr_fun kk i) l; simpa [key] using this
    have kj : ∀ l, (K i l || K j l) = (H i l || H j l) := by
      intro l; have := congr_fun (congr_fun kk j) l; simpa [key, ij.symm] using this
    have kr : ∀ r l, r ≠ i → r ≠ j → K r l = H r l := by
      intro r l h1 h2; have := congr_fun (congr_fun kk r) l; simpa [key, h1, h2] using this
    have agree : ∀ l, l ∉ dis i j H → K i l = H i l ∧ K j l = H j l := by
      intro l hl; have a := out l hl; have b := ki l; have c := kj l
      revert a b c; cases K i l <;> cases K j l <;> cases H i l <;> cases H j l <;> simp
    have rK := row K fun l hl => by rw [(agree l hl).1, (agree l hl).2, out l hl]
    rw [hK.1 i, hK.1 j] at rK
    refine ⟨{l ∈ dis i j H | K i l = true}, ⟨filter_subset _ _, ?_⟩, ?_⟩
    · have : #{l ∈ (dis i j H)ᶜ | K i l = true} = #{l ∈ (dis i j H)ᶜ | H i l = true} := by
        congr 1; ext l; simp only [mem_filter, mem_compl]
        exact and_congr_right fun hl => by rw [(agree l hl).1]
      omega
    · funext r l
      unfold put
      by_cases c : H i l ≠ H j l
      · have cd : l ∈ dis i j H := by simpa [dis] using c
        have b := ki l; have c' := kj l
        rw [ite_eq_left c]
        by_cases r1 : r = i
        · subst r1; simp [cd]
        · by_cases r2 : r = j
          · subst r2; simp only [r1, ite_false, ite_true, mem_filter, cd, true_and]
            revert c b c'; cases K i l <;> cases K r l <;> cases H i l <;> cases H r l <;> simp
          · simp [r1, r2, kr r l r1 r2]
      · have cd : l ∉ dis i j H := by simpa [dis] using c
        rw [ite_eq_right c]
        by_cases r1 : r = i
        · subst r1; exact (agree l cd).1.symm
        · by_cases r2 : r = j
          · subst r2; exact (agree l cd).2.symm
          · exact (kr r l r1 r2).symm
  · rintro ⟨A, ⟨hA, cA⟩, rfl⟩
    have pi : ∀ l, put i j H A i l = if l ∈ dis i j H then decide (l ∈ A) else H i l := by
      intro l; simp [put, dis]
    have pj : ∀ l, put i j H A j l = if l ∈ dis i j H then decide (l ∉ A) else H j l := by
      intro l; simp [put, dis, ij.symm]
    have pr : ∀ r l, r ≠ i → r ≠ j → put i j H A r l = H r l := by
      intro r l h1 h2; simp [put, h1, h2]
    have rK := row (put i j H A) fun l hl => by rw [pi, pj, ite_eq_right hl, ite_eq_right hl, out l hl]
    have c1 : {l ∈ dis i j H | put i j H A i l = true} = A := by
      ext l; simp only [mem_filter, pi]
      constructor
      · rintro ⟨a, b⟩; simpa [a] using b
      · intro a; simp [hA a, a]
    have c2 : {l ∈ dis i j H | put i j H A j l = true} = dis i j H \ A := by
      ext l; simp only [mem_filter, pj, mem_sdiff]
      exact and_congr_right fun a => by simp [a]
    have c3 : {l ∈ (dis i j H)ᶜ | put i j H A i l = true} = {l ∈ (dis i j H)ᶜ | H i l = true} := by
      ext l; simp only [mem_filter, mem_compl]
      exact and_congr_right fun a => by rw [pi, ite_eq_right a]
    rw [c1, c2, c3, card_sdiff_of_subset hA, cA, ck] at rK
    refine ⟨⟨fun r => ?_, fun l => ?_⟩, ?_⟩
    · by_cases r1 : r = i
      · rw [r1, rK.1]; omega
      · by_cases r2 : r = j
        · rw [r2, rK.2]; omega
        · rw [← h.1 r]; congr 1; ext l; rw [mem_filter, mem_filter, pr r l r1 r2]
    · rw [← h.2 l]
      by_cases cd : l ∈ dis i j H
      · -- one of the two rows has a one
        have two : ∀ K : Fin m → Fin n → Bool, K i l ≠ K j l → #{r | K r l = true} = 1 + #{r | r ≠ i ∧ r ≠ j ∧ K r l = true} := by
          intro K hK
          have : ∃ a, (a = i ∨ a = j) ∧ ∀ r, K r l = true ↔ r = a ∨ (r ≠ i ∧ r ≠ j ∧ K r l = true) := by
            cases h1 : K i l
            · have h2 : K j l = true := by rw [h1] at hK; simpa using hK.symm
              refine ⟨j, Or.inr rfl, fun r => ?_⟩
              by_cases r1 : r = i
              · subst r1; simp [h1, ij]
              · by_cases r2 : r = j
                · subst r2; simp [h2]
                · simp [r1, r2]
            · have h2 : K j l = false := by rw [h1] at hK; simpa using hK.symm
              refine ⟨i, Or.inl rfl, fun r => ?_⟩
              by_cases r1 : r = i
              · subst r1; simp [h1]
              · by_cases r2 : r = j
                · subst r2; simp [h2, ij.symm]
                · simp [r1, r2]
          obtain ⟨a, a0, ha⟩ := this
          have : (univ.filter fun r => K r l = true) = insert a (univ.filter fun r => r ≠ i ∧ r ≠ j ∧ K r l = true) := by
            ext r; rw [mem_filter, mem_insert, mem_filter]; simpa using ha r
          rw [this, card_insert_of_notMem, add_comm]
          rcases a0 with rfl | rfl <;> simp
        rw [two H (by simpa [dis] using cd), two (put i j H A) (by rw [pi, pj, ite_eq_left cd, ite_eq_left cd]; by_cases l ∈ A <;> simp [*])]
        congr 2; ext r; simp only [mem_filter, mem_univ, true_and]
        exact and_congr_right fun r1 => and_congr_right fun r2 => by rw [pr r l r1 r2]
      · congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
        rw [show put i j H A r l = H r l by simp [put, out l cd]]
    · funext r l
      unfold key
      rw [pi, pj]
      by_cases cd : l ∈ dis i j H
      · have c : H i l ≠ H j l := by simpa [dis] using cd
        simp only [cd, ite_true]
        split_ifs with r1 r2
        · revert c; cases H i l <;> cases H j l <;> simp
        · revert c; by_cases l ∈ A <;> cases H i l <;> cases H j l <;> simp [*]
        · exact pr r l r1 r2
      · simp only [cd, ite_false]
        split_ifs with r1 r2
        · rfl
        · rfl
        · exact pr r l r1 r2

lemma put_inj {i j : Fin m} (H : Fin m → Fin n → Bool) {A A' : Finset (Fin n)} (h : A ⊆ dis i j H) (h' : A' ⊆ dis i j H)
    (e : put i j H A = put i j H A') : A = A' := by
  have a : ∀ l, l ∈ dis i j H → (l ∈ A ↔ l ∈ A') := by
    intro l hl
    have := congr_fun (congr_fun e i) l
    have c : H i l ≠ H j l := by simpa [dis] using hl
    simpa [put, c] using this
  ext l
  exact ⟨fun k => (a l (h k)).1 k, fun k => (a l (h' k)).2 k⟩

/-- One pair of rows. -/
lemma pair_step {i j : Fin m} (ij : i ≠ j) (b : Fin n → ℝ) (g : (Fin m → Fin n → Bool) → ℝ) (g0 : ∀ H, 0 ≤ g H)
    (hg : ∀ H K, key i j H = key i j K → g H = g K) :
    ∑ H ∈ tables m n d e, g H * Real.exp (∑ l, b l * (bit (H i l) - bit (H j l))) ≤
      (∑ H ∈ tables m n d e, g H) * Real.exp (∑ l, b l ^ 2) := by
  rw [← sum_fiberwise_of_maps_to (s := tables m n d e) (t := (tables m n d e).image (key i j)) (g := key i j)
      (fun H hH => mem_image_of_mem _ hH),
    ← sum_fiberwise_of_maps_to (s := tables m n d e) (t := (tables m n d e).image (key i j)) (g := key i j)
      (fun H hH => mem_image_of_mem _ hH) g, sum_mul]
  apply sum_le_sum
  intro K hK
  obtain ⟨H, hH, rfl⟩ := mem_image.1 hK
  have h : Regular d e H := by simpa [tables] using hH
  have c1 : ∀ K ∈ (tables m n d e).filter (fun K => key i j K = key i j H), g K = g H := fun K hK => hg _ _ (mem_filter.1 hK).2
  rw [sum_congr rfl fun K hK => by rw [c1 K hK], sum_congr rfl c1, ← mul_sum, sum_const, nsmul_eq_mul]
  obtain ⟨k, ck, fib⟩ := fiber ij h
  have inj : Set.InjOn (put i j H) ((dis i j H).powersetCard k : Set (Finset (Fin n))) := by
    intro A hA A' hA' e
    exact put_inj H (mem_powersetCard.1 (mem_coe.1 hA)).1 (mem_powersetCard.1 (mem_coe.1 hA')).1 e
  rw [fib, sum_image inj, card_image_of_injOn inj]
  have val : ∀ A ∈ (dis i j H).powersetCard k, ∑ l, b l * (bit (put i j H A i l) - bit (put i j H A j l)) =
      ∑ l ∈ A, b l - ∑ l ∈ dis i j H \ A, b l := by
    intro A hA
    have h1 := (mem_powersetCard.1 hA).1
    have p : ∀ l, b l * (bit (put i j H A i l) - bit (put i j H A j l)) =
        (if l ∈ A then b l else 0) - (if l ∈ dis i j H \ A then b l else 0) := by
      intro l
      by_cases cd : l ∈ dis i j H
      · have c : H i l ≠ H j l := by simpa [dis] using cd
        by_cases a : l ∈ A <;> simp [put, bit, c, ij.symm, cd, a]
      · have c : H i l = H j l := by simpa [dis] using cd
        have a : l ∉ A := fun a => cd (h1 a)
        simp [put, c, cd, a]
    rw [sum_congr rfl fun l _ => p l, sum_sub_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
  rw [sum_congr rfl fun A hA => by rw [val A hA]]
  have B := balanced b k (dis i j H) ck
  have B2 : ∑ l ∈ dis i j H, b l ^ 2 ≤ ∑ l, b l ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  calc _ ≤ g H * (#((dis i j H).powersetCard k) * Real.exp (∑ l, b l ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (B.trans _) (g0 H)
        gcongr
    _ = _ := by ring

/-- A set of disjoint pairs i, s i. -/
lemma many (s : Fin m → Fin m) (hs : ∀ i, s (s i) = i) (b : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (hS : ∀ i ∈ S, i < s i) :
    ∑ H ∈ tables m n d e, Real.exp (∑ i ∈ S, ∑ l, b i l * (bit (H i l) - bit (H (s i) l))) ≤
      #(tables m n d e) * Real.exp (∑ i ∈ S, ∑ l, b i l ^ 2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h0 := hS i (mem_insert_self _ _)
    have h1 := fun r hr => hS r (mem_insert_of_mem hr)
    have := pair_step (m := m) (n := n) (d := d) (e := e) h0.ne (b i)
      (fun H => Real.exp (∑ i ∈ S, ∑ l, b i l * (bit (H i l) - bit (H (s i) l)))) (fun _ => (Real.exp_pos _).le) (by
        intro H K hk
        have a : ∀ r l, r ≠ i → r ≠ s i → H r l = K r l := by
          intro r l r1 r2; have := congr_fun (congr_fun hk r) l; simpa [key, r1, r2] using this
        congr 1
        apply sum_congr rfl; intro r hr
        have q1 : r ≠ i := fun e => hi (e ▸ hr)
        have q2 : r ≠ s i := by rintro rfl; have := h1 _ hr; rw [hs] at this; exact absurd h0 this.not_gt
        have q3 : s r ≠ i := by intro e; apply q2; rw [← e, hs]
        have q4 : s r ≠ s i := by intro e; apply q1; rw [← hs r, e, hs]
        apply sum_congr rfl; intro l _
        rw [a r l q1 q2, a (s r) l q3 q4])
    simp only [sum_insert hi]
    rw [sum_congr rfl fun H _ => by rw [add_comm, Real.exp_add]]
    refine this.trans ?_
    rw [add_comm, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih h1) (Real.exp_pos _).le

end DiagonalMoment
