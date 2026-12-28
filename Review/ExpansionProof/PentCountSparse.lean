module
public import Review.ExpansionProof.PentCountDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-!
# Short words determine an automorphism from four data

The words of weight two identify both doubled pairs. Once labels 0, 4,
6 and the sign of 0 are fixed, the words of weight three identify all
other singleton positions and the signs.
-/

def Pair (i j : Label) : Prop :=
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)

instance (i j : Label) : Decidable (Pair i j) := by unfold Pair; infer_instance

private def validZ (x : Label → ℤ) : Prop :=
  x 0 + x 1 + x 2 + x 3 = 0 ∧ x 4 + x 5 = x 0 + x 1 ∧ x 6 + x 7 = x 0 + x 2

private instance (x : Label → ℤ) : Decidable (validZ x) := by unfold validZ; infer_instance

private def unitZ (i : Label) (b : Bool) : Label → ℤ :=
  fun j => if j = i then (if b then 1 else -1) else 0

private theorem unitZ_cast (i : Label) (b : Bool) (j : Label) :
    (unitZ i b j : ℝ) = (Pi.single i (sign b) : Vec) j := by
  cases b <;> simp [unitZ,Pi.single_apply,sign,FiniteMath.Review.ExpansionGeometry.sign]

private theorem validZ_iff (x : Label → ℤ) :
    validZ x ↔ OK (fun j => (x j : ℝ)) := by
  simp only [validZ, OK]
  norm_cast

set_option maxRecDepth 4096 in
private theorem pair_check : ∀ (i j : Label) (b d : Bool), i ≠ j →
    validZ (unitZ i b - unitZ j d) → Pair i j ∧ b = d := by
  decide +kernel

private theorem triple_check : ∀ (j : Label) (b d : Bool) (a : Bool),
    let k : Label := if a then 6 else 4
    j ≠ 0 → j ≠ k →
    validZ (unitZ 0 true - unitZ j b + unitZ k d) →
    j = (if a then 1 else 2) ∧ b = true ∧ d = true := by
  decide +kernel

private theorem put_single (c : Code) (i : Label) :
    put c (Pi.single i 1) = Pi.single (c.1 i) (sign (c.2 i)) := by
  ext j
  obtain ⟨k,rfl⟩ := c.1.surjective j
  rw [put_at]
  by_cases h : k = i
  · subst k; simp
  · simp [h]

theorem Stable.pair {c : Code} (h : Stable c) {i j : Label} (hi : Pair i j) :
    Pair (c.1 i) (c.1 j) ∧ c.2 i = c.2 j := by
  have hn : i ≠ j := by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  apply pair_check _ _ _ _ (c.1.injective.ne hn)
  rw [validZ_iff]
  have hs : OK (Pi.single i 1 - Pi.single j 1) := by
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [OK, Pi.single_apply]
  have ht := h _ hs
  rw [map_sub, put_single, put_single] at ht
  simpa only [Pi.sub_apply, Int.cast_sub, unitZ_cast, Pi.sub_def] using ht

private theorem triple_fixed {c : Code} (h : Stable c) (h₀ : c.1 0 = 0) (hb : c.2 0 = true)
    (a : Bool) (hk : c.1 (if a then 6 else 4) = (if a then 6 else 4)) :
    let j : Label := if a then 1 else 2
    c.1 j = j ∧ c.2 j = true ∧ c.2 (if a then 6 else 4) = true := by
  let j : Label := if a then 1 else 2
  let k : Label := if a then 6 else 4
  have hne : c.1 j ≠ 0 := h₀ ▸ c.1.injective.ne (show j ≠ 0 by cases a <;> decide)
  have hne' : c.1 j ≠ k := by
    rw [← show c.1 k = k from hk]
    exact c.1.injective.ne (by cases a <;> decide)
  apply triple_check _ _ _ a hne hne'
  rw [validZ_iff]
  have hs : OK (Pi.single 0 1 - Pi.single j 1 + Pi.single k 1) := by
    cases a <;> norm_num [OK, j, k, Pi.single_apply]
  have ht := h _ hs
  rw [map_add, map_sub, put_single, put_single, put_single, h₀, hb,
    show c.1 k = k from hk] at ht
  simpa only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, unitZ_cast,
    Pi.sub_def, Pi.add_def] using ht


def anchor (c : Code) := (c.1 0, c.1 4, c.1 6, c.2 0)

private theorem fixed {c : Code} (h : Stable c)
    (h₀ : c.1 0 = 0) (h₄ : c.1 4 = 4) (h₆ : c.1 6 = 6) (hb : c.2 0 = true) :
    (∀ i, c.1 i = i) ∧ (∀ i, c.2 i = true) := by
  obtain ⟨h₁,b₁,b₆⟩ : c.1 1 = 1 ∧ c.2 1 = true ∧ c.2 6 = true :=
    triple_fixed h h₀ hb true h₆
  obtain ⟨h₂,b₂,b₄⟩ : c.1 2 = 2 ∧ c.2 2 = true ∧ c.2 4 = true :=
    triple_fixed h h₀ hb false h₄
  obtain ⟨g₅,e₅⟩ := h.pair (show Pair 4 5 by decide)
  obtain ⟨g₇,e₇⟩ := h.pair (show Pair 6 7 by decide)
  have h₅ : c.1 5 = 5 := by simpa [Pair,h₄] using g₅
  have h₇ : c.1 7 = 7 := by simpa [Pair,h₆] using g₇
  have h₃ : c.1 3 = 3 := by
    obtain ⟨i,hi⟩ := c.1.surjective 3
    fin_cases i <;> simp_all only [Fin.reduceFinMk]
  have b₃ : c.2 3 = true := by
    let x : Vec := ![1,-1,-1,1,0,0,0,0]
    have hx : OK x := by norm_num [OK,x]
    have he := (h x hx).1
    have ho (i : Label) (g : c.1 i = i) : put c x i = sign (c.2 i) * x i := by
      simpa only [g] using put_at c x i
    rw [ho 0 h₀,ho 1 h₁,ho 2 h₂,ho 3 h₃,hb,b₁,b₂] at he
    cases hg : c.2 3
    · norm_num [x,hg,sign,FiniteMath.Review.ExpansionGeometry.sign] at he
    · rfl
  constructor
  · intro i
    fin_cases i <;> assumption
  · have b₅ := e₅.symm.trans b₄
    have b₇ := e₇.symm.trans b₆
    intro i
    fin_cases i <;> assumption

theorem stable_anchor_injective {c d : Code} (hc : Stable c) (hd : Stable d)
    (ha : anchor c = anchor d) : c = d := by
  simp only [anchor, Prod.mk.injEq] at ha
  obtain ⟨h₀,h₄,h₆,hb⟩ := ha
  have hb' : (thenCode c (back d)).2 0 = true := by
    change Classes.orient (d.2 (d.1.symm (c.1 0))) (c.2 0) = true
    rw [h₀,hb,Equiv.symm_apply_apply]
    cases d.2 0 <;> rfl
  obtain ⟨hi,hs⟩ := fixed (hc.trans hd.back_stable)
    (by simp [h₀]) (by simp [h₄]) (by simp [h₆]) hb'
  have he (i : Label) : c.1 i = d.1 i := by
    simpa using congrArg d.1 (show d.1.symm (c.1 i) = i from hi i)
  apply code_ext he
  intro i
  have hg := hs i
  change Classes.orient (d.2 (d.1.symm (c.1 i))) (c.2 i) = true at hg
  rw [he,Equiv.symm_apply_apply] at hg
  cases a : c.2 i <;> cases b : d.2 i <;> simp [a,b,Classes.orient] at hg ⊢

theorem stable_anchor_shape {c : Code} (hc : Stable c) :
    (c.1 0).val < 4 ∧
    ((c.1 4 = 4 ∨ c.1 4 = 5) ∧ (c.1 6 = 6 ∨ c.1 6 = 7) ∨
      (c.1 4 = 6 ∨ c.1 4 = 7) ∧ (c.1 6 = 4 ∨ c.1 6 = 5)) := by
  have h₀ : (c.1 0).val < 4 := by
    by_contra! hn
    obtain ⟨j,hj⟩ : ∃ j, Pair (c.1 0) j := by
      have he : ∀ i : Label, 4 ≤ i.val → ∃ j, Pair i j := by decide
      exact he _ hn
    have he := (hc.back_stable.pair hj).1
    simp [Pair] at he
  have h₄ := (hc.pair (show Pair 4 5 by decide)).1
  have h₆ := (hc.pair (show Pair 6 7 by decide)).1
  have hn : c.1 4 ≠ c.1 6 := c.1.injective.ne (by decide)
  have hn' : c.1 4 ≠ c.1 7 := c.1.injective.ne (by decide)
  refine ⟨h₀, ?_⟩
  unfold Pair at h₄ h₆
  grind

end FiniteMath.Boundary.Pent
end
