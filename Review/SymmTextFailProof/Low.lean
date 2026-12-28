module

public import Review.SymmTextFailProof.Tail
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-! # Free hubs on a balanced complete tripartite graph -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

variable {n : ℕ}

/-- The number of edge edits between two graphs. -/
def edits (X Y : Board n) : ℕ := (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ X p.1 p.2 ≠ Y p.1 p.2).card

def cutBit (D : Finset (Fin n)) (i j : Fin n) : Bool := (decide (i ∈ D) ^^ decide (j ∈ D))

/-- Some block of order `m` becomes empty after switching along a cut. -/
def EmptyBlock (Y : Board n) (m : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧ ∃ D : Finset (Fin n), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Y i j = cutBit D i j

def lowX (h : ℕ) (ω : Sym2 (Fin n) → Bool) : Board n := fun i j =>
  if i = j then false else if i.1 < h ∨ j.1 < h then ω s(i,j) else decide (i.1 % 3 ≠ j.1 % 3)

theorem lowX_good (h : ℕ) (ω : Sym2 (Fin n) → Bool) (hollow : Bool) : Good (lowX h ω) hollow := by
  refine ⟨fun i j => ?_, fun _ i => by simp [lowX]⟩
  simp only [lowX, eq_comm (a := i), or_comm (a := i.1 < h), Sym2.eq_swap (a := i), ne_comm (a := i.1 % 3)]

def core (n h : ℕ) : Finset (Fin n) := univ.filter fun i => h ≤ i.1

theorem core_card {h : ℕ} (hn : h ≤ n) : (core n h).card + h = n := by
  have e : (core n h)ᶜ = univ.image (Fin.castLE hn) := by
    ext i
    simp only [core, mem_compl, mem_filter, mem_univ, true_and, not_le, mem_image]
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  have h1 := card_add_card_compl (core n h)
  rwa [e, card_image_of_injective _ (Fin.castLE_injective hn), card_univ, Fintype.card_fin, Fintype.card_fin] at h1

theorem lowX_rank {h : ℕ} (hn : h ≤ n) (ω : Sym2 (Fin n) → Bool) : (rational (lowX h ω)).rank ≤ 2*h+3 := by
  have e2 : dg (univ : Finset (Fin n)) = 1 := by ext i j; simp [dg, Matrix.one_apply, diagonal_apply]
  have g := dg_grow (subset_univ (core n h)) (rational (lowX h ω))
  rw [e2, one_mul, mul_one, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at g
  have r : (dg (core n h) * rational (lowX h ω) * dg (core n h)).rank ≤ 3 := by
    let A : Matrix (Fin n) (Fin 3) ℚ := Matrix.of fun i c => if h ≤ i.1 ∧ i.1 % 3 = c.1 then 1 else 0
    let B : Matrix (Fin 3) (Fin n) ℚ := Matrix.of fun c j => if h ≤ j.1 ∧ c.1 ≠ j.1 % 3 then 1 else 0
    have : dg (core n h) * rational (lowX h ω) * dg (core n h) = A * B := by
      ext i j
      rw [dg_apply, Matrix.mul_apply, sum_eq_single (⟨i.1 % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)]
      · simp only [core, mem_filter, mem_univ, true_and, A, B, of_apply, and_true, rational, lowX]
        by_cases hi : h ≤ i.1
        · by_cases hj : h ≤ j.1
          · by_cases hij : i = j
            · subst hij; simp
            · simp [hi, hj, hij, hi.not_gt, hj.not_gt]
          · simp [hj]
        · simp [hi]
      · intro c _ hc
        have : i.1 % 3 ≠ c.1 := fun e => hc (Fin.ext e.symm)
        simp [A, this]
      · simp
    rw [this]
    exact (rank_mul_le_left _ _).trans ((rank_le_width _).trans le_rfl)
  have := core_card hn
  omega

theorem lowX_fix {h : ℕ} (ω ω' : Sym2 (Fin n) → Bool) (e : lowX h ω = lowX h ω') :
    ∀ a ∈ outer true (core n h), ω a = ω' a := by
  intro a ha
  induction a using Sym2.ind with
  | _ x y =>
    simp only [outer, core, mem_filter, mem_univ, true_and, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, true_implies] at ha
    have h1 : x.1 < h ∨ y.1 < h := by omega
    have := congrFun (congrFun e x) y
    simpa only [lowX, ha.2, h1, if_false, if_true] using this

/-- Discrepancies between the graph and a cut inside `S`. -/
def disc (X : Board n) (S D : Finset (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ X p.1 p.2 ≠ cutBit D p.1 p.2).card

theorem disc_le (X Y : Board n) (S D : Finset (Fin n))
    (hY : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Y i j = cutBit D i j) : disc X S D ≤ edits X Y := by
  refine card_le_card fun p hp => ?_
  obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_univ _, h1, by rw [hY _ h2 _ h3 h1.ne]; exact h4⟩

theorem cutBit_symm (D : Finset (Fin n)) (i j : Fin n) : cutBit D i j = cutBit D j i := Bool.xor_comm _ _

/-- Rectangles of discrepancies. -/
theorem disc_rect {X : Board n} (sX : ∀ i j, X i j = X j i) {S D P Q : Finset (Fin n)} (hP : P ⊆ S) (hQ : Q ⊆ S)
    (dis : Disjoint P Q) (T : Finset (Fin n × Fin n)) (hT : T ⊆ P ×ˢ Q) (h : ∀ q ∈ T, X q.1 q.2 ≠ cutBit D q.1 q.2) :
    T.card ≤ disc X S D := by
  refine card_le_card_of_injOn (fun q => if q.1 < q.2 then q else (q.2, q.1)) ?_ ?_
  · intro q hq
    have hq := mem_coe.1 hq
    obtain ⟨h1, h2⟩ := mem_product.1 (hT hq)
    have ne : q.1 ≠ q.2 := fun e => disjoint_left.1 dis h1 (e ▸ h2)
    have h3 := h q hq
    simp only
    split
    · rename_i hl
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hl, hP h1, hQ h2, h3⟩)
    · rename_i hl
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hl) ne.symm, hQ h2, hP h1, ?_⟩)
      rw [sX, cutBit_symm]; exact h3
  · intro q hq q' hq' e
    obtain ⟨h1, h2⟩ := mem_product.1 (hT (mem_coe.1 hq))
    obtain ⟨h1', h2'⟩ := mem_product.1 (hT (mem_coe.1 hq'))
    have cross : ∀ {a b : Fin n}, a ∈ P → b ∈ Q → a ≠ b := fun ha hb e => disjoint_left.1 dis ha (e ▸ hb)
    simp only at e
    split at e <;> split at e
    · exact e
    · exact absurd (Prod.ext_iff.1 e).1 (cross h1 h2')
    · exact absurd (Prod.ext_iff.1 e).1.symm (cross h1' h2)
    · exact Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1

theorem class_card (h c : ℕ) (hc : c < 3) : (n-h)/3 ≤ (univ.filter fun i : Fin n => h ≤ i.1 ∧ i.1 % 3 = c).card := by
  have lt : ∀ k : Fin ((n-h)/3), h + 3*k.1 + (c + 3 - h % 3) % 3 < n := fun k => by have := k.2; omega
  calc (n-h)/3 = (univ : Finset (Fin ((n-h)/3))).card := by simp
    _ ≤ _ := card_le_card_of_injOn (fun k => ⟨_, lt k⟩)
      (fun k _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, by simp only; omega, by simp only; omega⟩))
      (fun k _ k' _ e => by simp only [Fin.mk.injEq] at e; exact Fin.ext (by omega))

/-- Few hubs in the block: the core gives many discrepancies for every choice of the free bits. -/
theorem few_hubs {h b : ℕ} (hn : h ≤ n) (ω : Sym2 (Fin n) → Bool) (S D : Finset (Fin n)) (hS : S.card = n - b) (hb : b ≤ n)
    (hh : h ≤ b) {q : ℕ} (hq : 2*q + (b - h + (S \ core n h).card) ≤ (n-h)/3) : q*q ≤ disc (lowX h ω) S D := by
  have miss : (core n h \ S).card = b - h + (S \ core n h).card := by
    have h1 := card_sdiff_add_card_inter (core n h) S
    have h2 := card_sdiff_add_card_inter S (core n h)
    have h3 := core_card hn
    rw [inter_comm] at h2
    omega
  have each : ∀ c : Fin 3, ∃ σ : Bool, q ≤ (S.filter fun i => (h ≤ i.1 ∧ i.1 % 3 = c.1) ∧ decide (i ∈ D) = σ).card := by
    intro c
    have h1 := class_card (n := n) h c.1 c.2
    have h2 : (univ.filter fun i : Fin n => h ≤ i.1 ∧ i.1 % 3 = c.1).card ≤
        (S.filter fun i => h ≤ i.1 ∧ i.1 % 3 = c.1).card + (core n h \ S).card := by
      refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
      have hi := (mem_filter.1 hi).2
      by_cases his : i ∈ S
      · exact mem_union_left _ (mem_filter.2 ⟨his, hi⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hi.1⟩, his⟩)
    have h3 := card_filter_add_card_filter_not (s := S.filter fun i => h ≤ i.1 ∧ i.1 % 3 = c.1) (fun i => i ∈ D)
    rw [filter_filter, filter_filter] at h3
    by_contra hcon
    push Not at hcon
    have h4 := hcon true
    have h5 := hcon false
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h4 h5
    omega
  choose σ hσ using each
  obtain ⟨c, c', hcc, e⟩ : ∃ c c' : Fin 3, c ≠ c' ∧ σ c = σ c' := by
    by_contra hcon
    push Not at hcon
    have a := hcon 0 1 (by decide)
    have b := hcon 0 2 (by decide)
    have d := hcon 1 2 (by decide)
    revert a b d
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> simp
  refine (Nat.mul_le_mul (hσ c) (hσ c')).trans ?_
  rw [← card_product]
  refine disc_rect (lowX_good h ω true).1 (filter_subset _ _) (filter_subset _ _) ?_ _ subset_rfl ?_
  · refine disjoint_left.2 fun i hi hi' => ?_
    have h1 := (mem_filter.1 hi).2.1.2
    have h2 := (mem_filter.1 hi').2.1.2
    exact hcc (Fin.ext (h1.symm.trans h2))
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨-, ⟨a1, a2⟩, a3⟩ := mem_filter.1 h1
    obtain ⟨-, ⟨b1, b2⟩, b3⟩ := mem_filter.1 h2
    have ne : p.1.1 % 3 ≠ p.2.1 % 3 := by rw [a2, b2]; exact fun e => hcc (Fin.ext e)
    have ne' : p.1 ≠ p.2 := fun e => ne (by rw [e])
    simp only [lowX, ne', a1.not_gt, b1.not_gt, or_self, if_false, cutBit, a3, b3, e]
    simp [ne]

def cutSym (D : Finset (Fin n)) : Sym2 (Fin n) → Bool := Sym2.lift ⟨cutBit D, cutBit_symm D⟩

/-- Fewer than an eighth of the free bits in the block disagree with the cut. -/
def Rare (h : ℕ) (q : Finset (Fin n) × Finset (Fin n)) (ω : Sym2 (Fin n) → Bool) : Prop :=
  8*disc (lowX h ω) q.1 q.2 < (q.1 \ core n h).card * (q.1 ∩ core n h).card

/-- Many hubs in the block: few discrepancies are rare. -/
theorem many_hubs {h : ℕ} (S D : Finset (Fin n)) :
    ((univ.filter (Rare h (S, D))).card : ℝ) ≤
      (2:ℝ)^(Fintype.card (Sym2 (Fin n))) * (3/4)^((S \ core n h).card * (S ∩ core n h).card) := by
  set T := (S \ core n h) ×ˢ (S ∩ core n h) with hT
  have dis : Disjoint (S \ core n h) (S ∩ core n h) :=
    disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 h1).2 (mem_inter.1 h2).2
  have inj : Set.InjOn (fun q : Fin n × Fin n => s(q.1, q.2)) T := by
    intro q hq q' hq' e
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨h1', h2'⟩ := mem_product.1 (mem_coe.1 hq')
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext a b
    · exact absurd (a ▸ h1) (fun h3 => disjoint_left.1 dis h3 h2')
  set A := T.image fun q => s(q.1, q.2) with hA
  have cA : A.card = (S \ core n h).card * (S ∩ core n h).card := by rw [hA, card_image_of_injOn inj, card_product]
  rw [← cA]
  refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) (tail A (cutSym D))
  have hω := (mem_filter.1 hω).2
  simp only [Rare] at hω
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have key : (A.filter fun a => ω a ≠ cutSym D a).card ≤ disc (lowX h ω) S D := by
    rw [hA, filter_image]
    refine card_image_le.trans (disc_rect (lowX_good h ω true).1 sdiff_subset inter_subset_left dis _ (filter_subset _ _) ?_)
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    have ne : q.1 ≠ q.2 := fun e => disjoint_left.1 dis h3 (e ▸ h4)
    have lt : q.1.1 < h := by
      have := (mem_sdiff.1 h3).2
      simpa [core] using this
    simp only [lowX, ne, lt, true_or, if_true, if_false]
    exact h2
  omega

theorem low_exponent {n t h c N : ℕ} (hn' : h ≤ n) (hc : c + h = n) (hn : 4000 ≤ n) (h1 : 2*h+3 ≤ t) (h2 : t ≤ 2*h+4)
    (htn : (t:ℝ) ≤ 4*n/5) (fin : 2^(h*c + h.choose 2 + if true then 0 else h) ≤ 2*N) :
    (2:ℝ)^(lead n t - 4*n) ≤ N := by
  have fin' : (2:ℝ)^(h*c + h.choose 2 + if true then 0 else h) ≤ 2*(N:ℝ) := by exact_mod_cast fin
  simp only [if_true, add_zero] at fin'
  refine le_of_mul_le_mul_left (le_trans ?_ fin') two_pos
  rw [← Real.rpow_natCast]
  calc 2*(2:ℝ)^(lead n t - 4*n) = (2:ℝ)^(1 + (lead n t - 4*n)) := by rw [Real.rpow_add two_pos, Real.rpow_one]
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have cc : (c : ℝ) = n - h := by
        have : (c : ℝ) + h = n := by exact_mod_cast hc
        linarith
      rw [lead_low (Nat.cast_nonneg _) htn]
      push_cast
      rw [Nat.cast_choose_two, cc]
      have a1 : (2*h:ℝ) + 3 ≤ t := by have : 2*h+3 ≤ t := h1
                                      exact_mod_cast this
      have a2 : (t:ℝ) ≤ 2*h+4 := by have : t ≤ 2*h+4 := h2
                                    exact_mod_cast this
      have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
      have n0 : (4000:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg h0 (sub_nonneg.2 a1), mul_nonneg h0 (sub_nonneg.2 a2)]

set_option maxHeartbeats 400000 in
theorem low_graphs {t : ℕ} (hn : 4000 ≤ n) (ht : 3 ≤ t) (htn : (t:ℝ) ≤ 4*n/5) (hollow : Bool) :
    (2:ℝ)^(lead n t - 4*n) ≤ ((family n t hollow false).filter fun X =>
      ∀ Y : Board n, EmptyBlock Y (n - t/2) → 1/2400*(n:ℝ)^2 ≤ edits X Y).card := by
  have htn' : 5*t ≤ 4*n := by
    have : 5*(t:ℝ) ≤ 4*n := by linarith
    exact_mod_cast this
  set h := (t-3)/2 with hh
  have hn' : h ≤ n := by omega
  let I : Finset (Finset (Fin n) × Finset (Fin n)) :=
    univ.filter fun q => q.1.card = n - t/2 ∧ n < 60*(q.1 \ core n h).card
  have size : ∀ q ∈ I, n*n ≤ 300*((q.1 \ core n h).card * (q.1 ∩ core n h).card) := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
    have h3 := card_sdiff_add_card_inter q.1 (core n h)
    have h4 : (q.1 \ core n h).card ≤ h := by
      have h5 := core_card hn'
      have h6 : q.1 \ core n h ⊆ (core n h)ᶜ := fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
      have h7 := card_le_card h6
      rw [card_compl, Fintype.card_fin] at h7
      omega
    have h5 : n ≤ 5*(q.1 ∩ core n h).card := by omega
    calc n*n ≤ (60*(q.1 \ core n h).card)*(5*(q.1 ∩ core n h).card) := Nat.mul_le_mul h2.le h5
      _ = _ := by ring
  obtain ⟨𝒢, h𝒢, half⟩ := half_left I (Rare h) (q := (3/4:ℝ)^(5*(2*n+1))) (fun q hq => by
    refine (many_hubs q.1 q.2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_of_le_one (a := (3/4:ℝ)) (by norm_num) (by norm_num) ?_
    have := size q hq
    nlinarith) (by
    have c1 : (I.card : ℝ) ≤ (4:ℝ)^n := by
      have : I.card ≤ 4^n := (card_le_univ _).trans (by
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]; norm_num)
      exact_mod_cast this
    have c2 : (3/4:ℝ)^(5*(2*n+1)) ≤ (1/4)^(n+1) := by
      rw [pow_mul]
      calc ((3/4:ℝ)^5)^(2*n+1) ≤ (1/4)^(2*n+1) := by gcongr; norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (I.card : ℝ) * (3/4)^(5*(2*n+1)) ≤ 4^n * (1/4)^(n+1) := by gcongr
      _ = 1/4 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by norm_num)
  have cnt := image_count (lowX h) (outer true (core n h)) lowX_fix _ half
  have sub : 𝒢.image (lowX h) ⊆ (family n t hollow false).filter fun X =>
      ∀ Y : Board n, EmptyBlock Y (n - t/2) → 1/2400*(n:ℝ)^2 ≤ edits X Y := by
    intro X hX
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hX
    have hω := h𝒢 ω hω
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, lowX_good h ω hollow, ?_⟩, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      exact (lowX_rank hn' ω).trans (by omega)
    · rintro Y ⟨S, hS, D, hY⟩
      have le := disc_le (lowX h ω) Y S D hY
      have nat : n*n ≤ 2400*edits (lowX h ω) Y := by
        by_cases hm : n < 60*(S \ core n h).card
        · have hI : (S, D) ∈ I := mem_filter.2 ⟨mem_univ _, hS, hm⟩
          have h1 := hω _ hI
          have h2 := size _ hI
          simp only [Rare, not_lt] at h1 h2
          omega
        · have h1 := few_hubs hn' ω S D hS (by omega) (by omega : h ≤ t/2) (q := n/20) (by omega)
          have h2 : n ≤ 21*(n/20) := by omega
          have h3 : n*n ≤ 441*(n/20*(n/20)) := by
            calc n*n ≤ (21*(n/20))*(21*(n/20)) := Nat.mul_le_mul h2 h2
              _ = _ := by ring
          omega
      have : (n:ℝ)*n ≤ 2400*edits (lowX h ω) Y := by exact_mod_cast nat
      nlinarith
  have fin := cnt.trans (Nat.mul_le_mul_left 2 (card_le_card sub))
  rw [outer_card true (core_card hn')] at fin
  exact low_exponent hn' (core_card hn') hn (by omega) (by omega) htn fin

end FiniteMath.SymmText
