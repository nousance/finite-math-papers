module

public import Review.BallsConcentrateProof.Final
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Small balanced patterns contain two cycles -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

/-- Balance of the neighbours of each line, in the form used below. -/
structure Side {α β : Type} (E : α → β → Prop) (t : β → Bool) : Prop where
  one : ∀ {i k}, E i k → ∃ k', E i k' ∧ t k' ≠ t k
  two : ∀ {i k k'}, E i k → E i k' → k ≠ k' → t k = t k' →
    ∃ m m', E i m ∧ E i m' ∧ m ≠ m' ∧ t m ≠ t k ∧ t m' ≠ t k

def Has {a b : ℕ} {α β : Type} (E : α → β → Prop) (H : Finset (Fin a × Fin b)) : Prop :=
  ∃ (e : Fin a → α) (f : Fin b → β), Function.Injective e ∧ Function.Injective f ∧
    ∀ p ∈ H, E (e p.1) (f p.2)

lemma inj3 {α : Type} {x y z : α} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

lemma inj4 {α : Type} {x y z w : α} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w)
    (h6 : z ≠ w) : Function.Injective ![x, y, z, w] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

variable {α β : Type} {E : α → β → Prop} {s : α → Bool} {t : β → Bool}

lemma has_shared {x y y' : α} {k₀ k₁ k₂ k₃ : β} (hx : x ≠ y) (hx' : x ≠ y') (hy : y ≠ y')
    (h1 : k₀ ≠ k₁) (h2 : k₀ ≠ k₂) (h3 : k₀ ≠ k₃) (h4 : k₁ ≠ k₂) (h5 : k₁ ≠ k₃) (h6 : k₂ ≠ k₃)
    (e0 : E x k₀) (e1 : E x k₁) (e2 : E y k₀) (e3 : E y k₁) (e4 : E x k₂) (e5 : E x k₃)
    (e6 : E y' k₂) (e7 : E y' k₃) : Has E shared := by
  refine ⟨![x, y, y'], ![k₀, k₁, k₂, k₃], inj3 hx hx' hy, inj4 h1 h2 h3 h4 h5 h6, ?_⟩
  intro p hp
  simp only [shared, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa

lemma bne {x y e : Bool} (h : x ≠ e) (h' : y ≠ e) : x = y := by
  cases x <;> cases y <;> cases e <;> simp at h h' ⊢

/-- One column of some sign: a rectangle or two squares sharing it. -/
lemma one_col (hr : Side E t) (hc : Side (fun k i => E i k) s) {ε : Bool} {c : β}
    (hu : ∀ i k, E i k → t k = ε → k = c) (hne : ∃ i k, E i k) :
    (∃ m, m ≠ c ∧ ∀ i k, E i k ↔ (E i c ∧ (k = c ∨ k = m))) ∨ Has (fun k i => E i k) shared := by
  have ac {i k} (h : E i k) : E i c := by
    by_cases hk : t k = ε
    · rwa [← hu i k h hk]
    · obtain ⟨k', h1, h2⟩ := hr.one h
      rwa [← hu i k' h1 (bne h2 (Ne.symm hk))]
  have un {i m m'} (h : E i m) (h' : E i m') (hm : m ≠ c) (hm' : m' ≠ c) : m = m' := by
    by_contra hn
    have t1 : t m ≠ ε := fun h1 => hm (hu i m h h1)
    have t2 : t m' ≠ ε := fun h1 => hm' (hu i m' h' h1)
    obtain ⟨k, k', a1, a2, a3, a4, a5⟩ := hr.two h h' hn (bne t1 t2)
    exact a3 ((hu i k a1 (bne a4 t1.symm)).trans (hu i k' a2 (bne a5 t1.symm)).symm)
  have mi {i} (h : E i c) : ∃ m, E i m ∧ m ≠ c := by
    obtain ⟨m, h1, h2⟩ := hr.one h
    exact ⟨m, h1, fun h => h2 (by rw [h])⟩
  obtain ⟨ρ, k, hρ⟩ := hne
  have hρc := ac hρ
  obtain ⟨m, hm, hmc⟩ := mi hρc
  by_cases all : ∀ i, E i c → E i m
  · left
    refine ⟨m, hmc, fun i k => ⟨fun h => ⟨ac h, ?_⟩, ?_⟩⟩
    · by_cases hk : k = c
      · exact Or.inl hk
      · exact Or.inr (un h (all i (ac h)) hk hmc)
    · rintro ⟨h, rfl | rfl⟩
      exacts [h, all i h]
  · right
    push Not at all
    obtain ⟨ρ', h1, h2⟩ := all
    obtain ⟨m', hm', hmc'⟩ := mi h1
    have mm' : m ≠ m' := fun h => h2 (h ▸ hm')
    obtain ⟨a, ha, sa⟩ := hc.one hm
    obtain ⟨a', ha', sa'⟩ := hc.one hm'
    have sep {i j} (hi : E i m) (hj : E j m') : i ≠ j := fun h => mm' (un hi (h ▸ hj) hmc hmc')
    exact has_shared (E := fun k i => E i k) (x := c) (y := m) (y' := m') (k₀ := ρ) (k₁ := a)
      (k₂ := ρ') (k₃ := a') hmc.symm hmc'.symm mm' (fun h => sa (by rw [h])) (sep hm hm') (sep hm ha')
      (sep ha hm') (sep ha ha') (fun h => sa' (by rw [h])) hρc (ac ha) hm ha h1 (ac ha') hm' ha'

/-- Both columns see the same single row of the other sign. -/
lemma common_row (hr : Side E t) (hc : Side (fun k i => E i k) s) {ε δ : Bool} {c₁ c₂ : β}
    (hcc : c₁ ≠ c₂) (t1 : t c₁ = ε) (t2 : t c₂ = ε) (hC : ∀ i k, E i k → t k = ε → k = c₁ ∨ k = c₂)
    {p₁ p₂ : α} (hpp : p₁ ≠ p₂) (s1 : s p₁ = δ) (s2 : s p₂ = δ)
    (hR : ∀ i k, E i k → s i = δ → i = p₁ ∨ i = p₂) (e1 : E p₁ c₁) (e2 : E p₂ c₂)
    (hn : ¬ ∃ a₁ a₂, a₁ ≠ a₂ ∧ E a₁ c₁ ∧ E a₂ c₂ ∧ s a₁ ≠ δ ∧ s a₂ ≠ δ) : Has E shared := by
  obtain ⟨a, ha, sa⟩ := hc.one e1
  obtain ⟨a', ha', sa'⟩ := hc.one e2
  rw [s1] at sa; rw [s2] at sa'
  obtain rfl : a = a' := by
    by_contra h; exact hn ⟨a, a', h, ha, ha', sa, sa'⟩
  -- each column meets just one row of sign δ
  have q1 : ¬ E p₂ c₁ := fun h => by
    obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := hc.two e1 h hpp (s1.trans s2.symm)
    rw [s1] at h4 h5
    by_cases h6 : m = a
    · exact hn ⟨m', a, fun h => h3 (h6.trans h.symm), h2, ha', h5, sa⟩
    · exact hn ⟨m, a, h6, h1, ha', h4, sa⟩
  have q2 : ¬ E p₁ c₂ := fun h => by
    obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := hc.two e2 h hpp.symm (s2.trans s1.symm)
    rw [s2] at h4 h5
    by_cases h6 : m = a
    · exact hn ⟨a, m', fun h => h3 (h6.trans h), ha, h2, sa, h5⟩
    · exact hn ⟨a, m, fun h => h6 h.symm, ha, h1, sa, h4⟩
  have u1 {m m'} (h : E p₁ m) (h' : E p₁ m') (hm : t m ≠ ε) (hm' : t m' ≠ ε) : m = m' := by
    by_contra hne
    obtain ⟨k, k', a1, a2, a3, a4, a5⟩ := hr.two h h' hne (bne hm hm')
    have b1 := (hC _ k a1 (bne a4 hm.symm)).resolve_right fun h => q2 (h ▸ a1)
    have b2 := (hC _ k' a2 (bne a5 hm.symm)).resolve_right fun h => q2 (h ▸ a2)
    exact a3 (b1.trans b2.symm)
  have u2 {m m'} (h : E p₂ m) (h' : E p₂ m') (hm : t m ≠ ε) (hm' : t m' ≠ ε) : m = m' := by
    by_contra hne
    obtain ⟨k, k', a1, a2, a3, a4, a5⟩ := hr.two h h' hne (bne hm hm')
    have b1 := (hC _ k a1 (bne a4 hm.symm)).resolve_left fun h => q1 (h ▸ a1)
    have b2 := (hC _ k' a2 (bne a5 hm.symm)).resolve_left fun h => q1 (h ▸ a2)
    exact a3 (b1.trans b2.symm)
  obtain ⟨m₁, m₂, f1, f2, f3, f4, f5⟩ := hr.two ha ha' hcc (t1.trans t2.symm)
  rw [t1] at f4 f5
  have pl {m} (h : E a m) : E p₁ m ∨ E p₂ m := by
    obtain ⟨i, h1, h2⟩ := hc.one h
    rcases hR i m h1 (bne h2 sa.symm) with rfl | rfl
    exacts [Or.inl h1, Or.inr h1]
  have fin {m m'} (g1 : E a m) (g2 : E a m') (g3 : m ≠ m') (g4 : t m ≠ ε) (g5 : t m' ≠ ε)
      (g6 : E p₁ m) (g7 : E p₂ m') : Has E shared :=
    has_shared (x := a) (y := p₁) (y' := p₂) (k₀ := c₁) (k₁ := m) (k₂ := c₂) (k₃ := m')
      (fun h => sa (h ▸ s1)) (fun h => sa (h ▸ s2)) hpp (fun h => g4 (h ▸ t1)) hcc
      (fun h => g5 (h ▸ t1)) (fun h => g4 (h ▸ t2)) g3 (fun h => g5 (h ▸ t2)) ha g1 e1 g6 ha' g2 e2 g7
  rcases pl f1 with h1 | h1 <;> rcases pl f2 with h2 | h2
  · exact absurd (u1 h1 h2 f4 f5) f3
  · exact fin f1 f2 f3 f4 f5 h1 h2
  · exact fin f2 f1 f3.symm f5 f4 h2 h1
  · exact absurd (u2 h1 h2 f4 f5) f3

/-- Two columns and two rows of some signs. -/
lemma two_two (hr : Side E t) (hc : Side (fun k i => E i k) s) {ε δ : Bool} {c₁ c₂ : β}
    (hcc : c₁ ≠ c₂) (t1 : t c₁ = ε) (t2 : t c₂ = ε) (hC : ∀ i k, E i k → t k = ε → k = c₁ ∨ k = c₂)
    {p₁ p₂ : α} (hpp : p₁ ≠ p₂) (s1 : s p₁ = δ) (s2 : s p₂ = δ)
    (hR : ∀ i k, E i k → s i = δ → i = p₁ ∨ i = p₂) (e1 : E p₁ c₁) (e2 : E p₂ c₂) :
    Has E shared ∨ Has (fun k i => E i k) shared ∨ Has E squares ∨ Has E eight := by
  by_cases hA : ∃ a₁ a₂, a₁ ≠ a₂ ∧ E a₁ c₁ ∧ E a₂ c₂ ∧ s a₁ ≠ δ ∧ s a₂ ≠ δ
  swap
  · exact Or.inl (common_row hr hc hcc t1 t2 hC hpp s1 s2 hR e1 e2 hA)
  by_cases hB : ∃ y₁ y₂, y₁ ≠ y₂ ∧ E p₁ y₁ ∧ E p₂ y₂ ∧ t y₁ ≠ ε ∧ t y₂ ≠ ε
  swap
  · exact Or.inr (Or.inl (common_row (E := fun k i => E i k) hc hr hpp s1 s2
      (fun k i h => hR i k h) hcc t1 t2 (fun k i h => hC i k h) e1 e2 hB))
  right; right
  -- the plus column of a row and the minus row of a column
  have pc {i k} (h : E i k) (hk : t k ≠ ε) : E i c₁ ∨ E i c₂ := by
    obtain ⟨k', h1, h2⟩ := hr.one h
    rcases hC i k' h1 (bne h2 hk.symm) with rfl | rfl
    exacts [Or.inl h1, Or.inr h1]
  have mr {i k} (h : E i k) (hi : s i = δ) : ∃ i', E i' k ∧ s i' ≠ δ := by
    obtain ⟨i', h1, h2⟩ := hc.one h; exact ⟨i', h1, hi ▸ h2⟩
  have mc {i k} (h : E i k) (hk : t k = ε) : ∃ k', E i k' ∧ t k' ≠ ε := by
    obtain ⟨k', h1, h2⟩ := hr.one h; exact ⟨k', h1, hk ▸ h2⟩
  have pr {i k} (h : E i k) (hi : s i ≠ δ) : ∃ i', E i' k ∧ s i' = δ := by
    obtain ⟨i', h1, h2⟩ := hc.one h; exact ⟨i', h1, bne h2 hi.symm⟩
  -- disjoint edges between minus rows and minus columns
  have G1 : ∃ a₁ a₂ y₁ y₂, a₁ ≠ a₂ ∧ y₁ ≠ y₂ ∧ E a₁ c₁ ∧ E a₂ c₂ ∧ E a₁ y₁ ∧ E a₂ y₂ ∧
      s a₁ ≠ δ ∧ s a₂ ≠ δ ∧ t y₁ ≠ ε ∧ t y₂ ≠ ε := by
    obtain ⟨a₁, a₂, h1, h2, h3, h4, h5⟩ := hA
    obtain ⟨m, m1, m2⟩ := mc h2 t1
    by_cases hd : ∃ y₁ y₂, y₁ ≠ y₂ ∧ E a₁ y₁ ∧ E a₂ y₂ ∧ t y₁ ≠ ε ∧ t y₂ ≠ ε
    · obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := hd
      exact ⟨a₁, a₂, y₁, y₂, h1, g1, h2, h3, g2, g3, h4, h5, g4, g5⟩
    · have only2 {y} (h : E a₂ y) (hy : t y ≠ ε) : y = m := by
        by_contra hne; exact hd ⟨m, y, fun h => hne h.symm, m1, h, m2, hy⟩
      obtain ⟨m', m1', m2'⟩ := mc h3 t2
      obtain rfl := only2 m1' m2'
      have only1 {y} (h : E a₁ y) (hy : t y ≠ ε) : y = m' := by
        by_contra hne; exact hd ⟨y, m', hne, h, m1', hy, m2'⟩
      have : ∃ i y, y ≠ m' ∧ E i y ∧ s i = δ ∧ t y ≠ ε := by
        obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := hB
        by_cases h : y₁ = m'
        · exact ⟨p₂, y₂, fun h' => g1 (h.trans h'.symm), g3, s2, g5⟩
        · exact ⟨p₁, y₁, h, g2, s1, g4⟩
      obtain ⟨i, y, hy, g1, g2, g3⟩ := this
      obtain ⟨a₃, k1, k2⟩ := mr g1 g2
      rcases pc k1 g3 with h | h
      · exact ⟨a₃, a₂, y, m', fun h' => hy (only2 (h' ▸ k1) g3), hy, h, h3, k1, m1', k2, h5, g3, m2⟩
      · exact ⟨a₁, a₃, m', y, fun h' => hy (only1 (h' ▸ k1) g3), hy.symm, h2, h, m1, k1, h4, k2, m2, g3⟩
  have G2 : ∃ a₁ a₂ y₁ y₂ q₁ q₂, a₁ ≠ a₂ ∧ y₁ ≠ y₂ ∧ q₁ ≠ q₂ ∧ E a₁ c₁ ∧ E a₂ c₂ ∧ E a₁ y₁ ∧
      E a₂ y₂ ∧ E q₁ y₁ ∧ E q₂ y₂ ∧ s a₁ ≠ δ ∧ s a₂ ≠ δ ∧ t y₁ ≠ ε ∧ t y₂ ≠ ε ∧
      s q₁ = δ ∧ s q₂ = δ := by
    obtain ⟨a₁, a₂, y₁, y₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := G1
    obtain ⟨q, g1, g2⟩ := pr h5 h7
    by_cases hd : ∃ q₁ q₂, q₁ ≠ q₂ ∧ E q₁ y₁ ∧ E q₂ y₂ ∧ s q₁ = δ ∧ s q₂ = δ
    · obtain ⟨q₁, q₂, k1, k2, k3, k4, k5⟩ := hd
      exact ⟨a₁, a₂, y₁, y₂, q₁, q₂, h1, h2, k1, h3, h4, h5, h6, k2, k3, h7, h8, h9, h10, k4, k5⟩
    · have only2 {i} (h : E i y₂) (hi : s i = δ) : i = q := by
        by_contra hne; exact hd ⟨q, i, fun h => hne h.symm, g1, h, g2, hi⟩
      obtain ⟨q', g1', g2'⟩ := pr h6 h8
      obtain rfl := only2 g1' g2'
      have only1 {i} (h : E i y₁) (hi : s i = δ) : i = q' := by
        by_contra hne; exact hd ⟨i, q', hne, h, g1', hi, g2'⟩
      have : ∃ p y, p ≠ q' ∧ s p = δ ∧ E p y ∧ t y ≠ ε := by
        by_cases h : p₁ = q'
        · obtain ⟨y, k1, k2⟩ := mc e2 t2
          exact ⟨p₂, y, fun h' => hpp (h.trans h'.symm), s2, k1, k2⟩
        · obtain ⟨y, k1, k2⟩ := mc e1 t1
          exact ⟨p₁, y, h, s1, k1, k2⟩
      obtain ⟨p, y₃, k1, k2, k3, k4⟩ := this
      have y1 : y₃ ≠ y₁ := fun h => k1 (only1 (h ▸ k3) k2)
      have y2 : y₃ ≠ y₂ := fun h => k1 (only2 (h ▸ k3) k2)
      obtain ⟨a₃, l1, l2⟩ := mr k3 k2
      by_cases c1 : a₃ = a₁
      · subst c1
        exact ⟨a₃, a₂, y₃, y₂, p, q', h1, y2, k1, h3, h4, l1, h6, k3, g1', h7, h8, k4, h10, k2, g2⟩
      by_cases c2 : a₃ = a₂
      · subst c2
        exact ⟨a₁, a₃, y₁, y₃, q', p, h1, y1.symm, k1.symm, h3, h4, h5, l1, g1, k3, h7, h8, h9, k4,
          g2, k2⟩
      rcases pc l1 k4 with h | h
      · exact ⟨a₃, a₂, y₃, y₂, p, q', c2, y2, k1, h, h4, l1, h6, k3, g1', l2, h8, k4, h10, k2, g2⟩
      · exact ⟨a₁, a₃, y₁, y₃, q', p, fun h' => c1 h'.symm, y1.symm, k1.symm, h3, h, h5, l1, g1, k3,
          h7, l2, h9, k4, g2, k2⟩
  obtain ⟨a₁, a₂, y₁, y₂, q₁, q₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := G2
  have ap {a p} (ha : s a ≠ δ) (hp : s p = δ) : p ≠ a := fun h => ha (h ▸ hp)
  have cy {c y} (hy : t y ≠ ε) (hc : t c = ε) : c ≠ y := fun h => hy (h ▸ hc)
  rcases hR _ _ h8 h14 with rfl | rfl <;> rcases hR _ _ h9 h15 with rfl | rfl
  · exact absurd rfl h3
  · left
    refine ⟨![q₁, a₁, q₂, a₂], ![c₁, y₁, c₂, y₂], inj4 (ap h10 h14) h3 (ap h11 h14)
      (ap h10 h15).symm h1 (ap h11 h15), inj4 (cy h12 t1) hcc (cy h13 t1) (cy h12 t2).symm h2
      (cy h13 t2), ?_⟩
    intro p hp
    simp only [squares, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa
  · right
    refine ⟨![q₂, a₁, q₁, a₂], ![y₂, c₁, y₁, c₂], inj4 (ap h10 h15) h3.symm (ap h11 h15)
      (ap h10 h14).symm h1 (ap h11 h14), inj4 (cy h13 t1).symm h2.symm (cy h13 t2).symm (cy h12 t1) hcc
      (cy h12 t2).symm, ?_⟩
    intro p hp
    simp only [eight, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa
  · exact absurd rfl h3

/-- At least two columns and at least two rows of some signs, and no more. -/
lemma two_sided (hr : Side E t) (hc : Side (fun k i => E i k) s) {ε δ : Bool} {c₁ c₂ : β}
    (hcc : c₁ ≠ c₂) (t1 : t c₁ = ε) (t2 : t c₂ = ε) (hC : ∀ i k, E i k → t k = ε → k = c₁ ∨ k = c₂)
    {p₁ p₂ : α} (hpp : p₁ ≠ p₂) (s1 : s p₁ = δ) (s2 : s p₂ = δ)
    (hR : ∀ i k, E i k → s i = δ → i = p₁ ∨ i = p₂) (a1 : ∃ i, E i c₁) (a2 : ∃ i, E i c₂)
    (b1 : ∃ k, E p₁ k) (b2 : ∃ k, E p₂ k) :
    Has E shared ∨ Has (fun k i => E i k) shared ∨ Has E squares ∨ Has E eight := by
  have col {c} (hx : ∃ i, E i c) : E p₁ c ∨ E p₂ c := by
    obtain ⟨i, hi⟩ := hx
    by_cases h : s i = δ
    · rcases hR i c hi h with rfl | rfl
      exacts [Or.inl hi, Or.inr hi]
    · obtain ⟨i', h1, h2⟩ := hc.one hi
      rcases hR i' c h1 (bne h2 (Ne.symm h)) with rfl | rfl
      exacts [Or.inl h1, Or.inr h1]
  have row {p} (hx : ∃ k, E p k) : E p c₁ ∨ E p c₂ := by
    obtain ⟨k, hk⟩ := hx
    by_cases h : t k = ε
    · rcases hC p k hk h with rfl | rfl
      exacts [Or.inl hk, Or.inr hk]
    · obtain ⟨k', h1, h2⟩ := hr.one hk
      rcases hC p k' h1 (bne h2 (Ne.symm h)) with rfl | rfl
      exacts [Or.inl h1, Or.inr h1]
  have straight (e1 : E p₁ c₁) (e2 : E p₂ c₂) :=
    two_two hr hc hcc t1 t2 hC hpp s1 s2 hR e1 e2
  have crossed (e1 : E p₂ c₁) (e2 : E p₁ c₂) :=
    two_two hr hc hcc t1 t2 hC hpp.symm s2 s1 (fun i k h h' => (hR i k h h').symm) e1 e2
  rcases row b1 with h | h <;> rcases row b2 with h' | h'
  · rcases col a2 with h2 | h2
    exacts [crossed h' h2, straight h h2]
  · exact straight h h'
  · exact crossed h' h
  · rcases col a1 with h1 | h1
    exacts [straight h1 h', crossed h1 h]

end BallsConc
