module

public import Review.LawEveryProof.Graphs
public import FiniteMath.FiniteLaw.JSSTails
public import FiniteMath.FiniteLaw.JSSUniform

@[expose] public section

/-!
# Small coranks: the mask estimate for a general group

Lemma "mask estimate for a general group". The group `G` is killed by `q^J` and the letters act through natural
coefficients that are distinct modulo `q`. For a uniformly random `v` in `G^b` and a measure `μ` on strings of mass
at most one with atoms at most `M`, the strings whose sums lie in a set `E` of density `λ` have mass at least `u`
with probability at most `(2λ/u)^j`, if `u ≥ 2 q^j M`. In Lean this is the property `JSS.Weighted.Tail`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {c : ι → ℕ}
variable {G : Type*} [AddCommGroup G] [Fintype G] {J b j : ℕ}

omit [Fintype ι] in
/-- Strings that are independent modulo `q` have sums that are independent and uniform in `G`. -/
theorem independent_sums (hG : ∀ y : G, (q ^ J : ℕ) • y = 0) (t : Fin j → Fin b → ι)
    (ht : LinearIndependent (ZMod q) (fun i l => ((c (t i l) : ℕ) : ZMod q))) (E : G → Prop) :
    pr (fun v : Fin b → G => ∀ i, E (wordSum c v (t i))) = pr E ^ j := by
  have h := Smooth.pr_onto (natTupleMap (fun i l => c (t i l)) : (Fin b → G) →+ (Fin j → G))
    (nat_tuple_onto ht hG) (fun y => ∀ i, E (y i))
  refine h.trans ?_
  rw [pr, pr, expect_pow, Fintype.piFinset_univ]
  apply expect_congr rfl
  intro y _
  by_cases hy : ∀ i, E (y i) <;> simp [flag, prod_boole, hy]

/-- The mask estimate. -/
theorem mask_tail (hG : ∀ y : G, (q ^ J : ℕ) • y = 0) (hc : Function.Injective fun s => ((c s : ℕ) : ZMod q))
    {μ : (Fin b → ι) → ℝ} {M τ : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M) (hsum : ∑ x, μ x ≤ 1)
    (hτ : 0 < τ) (hsize : 2 * (q : ℝ) ^ j * M ≤ τ) :
    Weighted.Tail j τ μ (wordSum c : (Fin b → G) → (Fin b → ι) → G) := by
  intro D
  have hinj : Function.Injective (fun x : Fin b → ι => fun i => ((c (x i) : ℕ) : ZMod q)) :=
    fun x y h => funext fun i => hc (congrFun h i)
  refine (Smooth.pr_mono fun v hv => le_of_lt hv).trans ?_
  exact weighted_tuple_tail (q := q) hinj (wordSum c) hμ hM hsum D hτ hsize
    (fun t ht => (independent_sums hG t ht D).le)

end FiniteMath.LawEvery.Small
