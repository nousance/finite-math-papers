module

public import Review.BinaryProductProof.CapacityPartners
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-! # A relation between four columns

A second pair with the sum `p + q` gives three splittings. Each row vanishes in two of them, so one
of the three has at least two thirds of the rows. Without such a relation the denser half of the
rows is again a system with many columns, and a relation there lifts. -/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

namespace System
variable {S : System} {p q u v : S.I → ℝ}

def one (x : ℝ) : ℕ := if x = 0 then 1 else 0

theorem values {a b c d : ℝ} (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d)
    (h : a+b = c+d) : 2 ≤ one (a+b) + one (a+-c) + one (a+-d) := by
  unfold one
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> first | (norm_num at h; done) | norm_num

theorem opposite_sign {a b c d : ℝ} (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d)
    (h : a+b = c+d) (e : a = -c) : a = -b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> first | (norm_num at h; done) | (norm_num at e; done) | norm_num

theorem Core.second (c : S.Core p q) (hu : u ∈ S.B) (hv : v ∈ S.B) (h : p+q = u+v) (ne : u ≠ p) :
    S.Core p (-u) := by
  refine ⟨c.left, S.closed u hu, fun e => c.opp ?_, by rw [neg_neg]; exact ne.symm⟩
  funext i
  exact opposite_sign (S.signs p c.left i) (S.signs q c.right i) (S.signs u hu i) (S.signs v hv i)
    (congrFun h i) (congrFun e i)

theorem zeros_count (s : S.I → ℝ) : #(S.zeros s) = ∑ i, one (s i) := by
  rw [zeros, card_filter]; rfl

/-- One relation between four columns gives a star. -/
theorem Core.relation (c : S.Core p q) (hu : u ∈ S.B) (hv : v ∈ S.B) (h : p+q = u+v) (np : u ≠ p)
    (nq : u ≠ q) (many : S.rank + 5 ≤ S.b) (large : 15*2^S.rank ≤ 32*Fintype.card S.I) :
    ∃ p q, S.Core p q ∧ 2*(S.b - S.rank + 1) ≤ #(S.partners (p+q)) := by
  have c2 := c.second hu hv h np
  have c3 : S.Core p (-v) := by
    refine c.second hv hu (by rw [h, add_comm]) fun e => nq ?_
    rw [e, add_comm u] at h
    exact (add_left_cancel h).symm
  have total : 2 * Fintype.card S.I ≤
      #(S.zeros (p+q)) + #(S.zeros (p+-u)) + #(S.zeros (p+-v)) := by
    rw [zeros_count, zeros_count, zeros_count, ← sum_add_distrib, ← sum_add_distrib, ← card_univ,
      mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => values (S.signs p c.left i) (S.signs q c.right i)
      (S.signs u hu i) (S.signs v hv i) (congrFun h i)
  rcases (show 2*Fintype.card S.I ≤ 3*#(S.zeros (p+q)) ∨ 2*Fintype.card S.I ≤ 3*#(S.zeros (p+-u)) ∨
      2*Fintype.card S.I ≤ 3*#(S.zeros (p+-v)) by omega) with e | e | e
  · exact ⟨_, _, c, c.star many large e⟩
  · exact ⟨_, _, c2, c2.star many large e⟩
  · exact ⟨_, _, c3, c3.star many large e⟩

/-- No column but `p` and `q` has a partner, for any `p` and `q`. -/
def Free (S : System) : Prop := ∀ p q u v, S.Core p q → u ∈ S.B → v ∈ S.B → p+q = u+v → u = p ∨ u = q

theorem lift {s : Finset S.I} {x : s → ℝ} (h : x ∈ project s S.B) :
    ∃ f ∈ S.B, restrict s f = x := by
  obtain ⟨f, hf, e⟩ := mem_image.mp h
  exact ⟨f, hf, e⟩

/-- If one dimension is lost, a star on the rows with `s = 0` lifts to a relation. -/
theorem Core.lift_star (c : S.Core p q) (rk : c.on.rank + 1 = S.rank) (free : S.Free)
    {x y : c.on.I → ℝ} (d : c.on.Core x y) (many : 7 ≤ #(c.on.partners (x+y))) : False := by
  obtain ⟨i, hi⟩ := c.nonzero
  have hi := c.out (mem_compl.mp hi)
  have pick : ∀ w ∈ c.on.partners (x+y), ∃ f ∈ S.B, ∃ g ∈ S.B,
      restrict (S.zeros (p+q)) f = w ∧ restrict (S.zeros (p+q)) g = x+y-w := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_partners.mp hw
    obtain ⟨f, hf, e⟩ := lift (S := S) h1
    obtain ⟨g, hg, e'⟩ := lift (S := S) h2
    exact ⟨f, hf, g, hg, e, e'⟩
  choose! f hf g hg ef eg using pick
  have maps : ∀ w ∈ c.on.partners (x+y), f w i + g w i ∈ ({0, 2, -2} : Finset ℝ) := by
    intro w hw
    rcases sum_signs (S.signs _ (hf w hw) i) (S.signs _ (hg w hw) i) with e | e | e <;> simp [e]
  have three : #({0, 2, -2} : Finset ℝ) ≤ 3 := card_le_three
  obtain ⟨t, _, two⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps (n := 2) (by omega)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #((c.on.partners (x+y)).filter fun w => f w i + g w i = t) by omega)
  have small : #({w, x+y-w} : Finset (c.on.I → ℝ)) ≤ 2 := card_le_two
  obtain ⟨w', hw', no⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt small two)
  simp only [mem_insert, mem_singleton, not_or] at no
  obtain ⟨hw, vw⟩ := mem_filter.mp hw
  obtain ⟨hw', vw'⟩ := mem_filter.mp hw'
  have same : f w + g w = f w' + g w' := by
    have mem : ∀ {h}, h ∈ S.B → h ∈ space S.B := fun h => Submodule.subset_span h
    obtain ⟨a, ha⟩ := c.multiple rk (w := (f w + g w) - (f w' + g w'))
      ((space S.B).sub_mem ((space S.B).add_mem (mem (hf w hw)) (mem (hg w hw)))
        ((space S.B).add_mem (mem (hf w' hw')) (mem (hg w' hw')))) (by
        intro j hj
        have e1 := congrFun (ef w hw) ⟨j, hj⟩
        have e2 := congrFun (eg w hw) ⟨j, hj⟩
        have e3 := congrFun (ef w' hw') ⟨j, hj⟩
        have e4 := congrFun (eg w' hw') ⟨j, hj⟩
        let k : c.on.I := ⟨j, hj⟩
        change f w j = w k at e1
        change g w j = (x+y) k - w k at e2
        change f w' j = w' k at e3
        change g w' j = (x+y) k - w' k at e4
        rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply]
        linarith)
    have at_i := congrFun ha i
    rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, vw, vw', sub_self, Pi.smul_apply, smul_eq_mul] at at_i
    have a0 : a = 0 := by
      rcases hi with e | e <;> rw [e] at at_i <;> linarith
    rw [a0, zero_smul] at ha
    exact sub_eq_zero.mp ha
  have core : S.Core (f w) (g w) := by
    refine ⟨hf w hw, hg w hw, fun e => ?_, fun e => ?_⟩
    · have : w = x+y-w := by rw [← eg w hw, ← e, ef w hw]
      apply d.ne
      funext j
      have := congrFun this j
      rw [Pi.sub_apply, Pi.add_apply] at this
      rcases c.on.signs x d.left j with a | a <;> rcases c.on.signs y d.right j with b | b <;>
        rcases c.on.signs w (mem_partners.mp hw).1 j with e | e <;> rw [a, b, e] at this <;>
        rw [a, b] <;> norm_num at this
    · have : w = -(x+y-w) := by
        have e := congrArg (restrict (S.zeros (p+q))) e
        rw [map_neg, ef w hw, eg w hw] at e
        exact e
      apply d.sum_ne
      rw [neg_sub, eq_sub_iff_add_eq] at this
      exact add_eq_left.mp this
  rcases free _ _ _ _ core (hf w' hw') (hg w' hw') same with e | e
  · exact no.1 (by rw [← ef w hw, ← e, ef w' hw'])
  · exact no.2 (by rw [← eg w hw, ← e, ef w' hw'])

end System
end SignProjection
