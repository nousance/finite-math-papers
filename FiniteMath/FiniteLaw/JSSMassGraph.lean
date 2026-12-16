module

public import FiniteMath.FiniteLaw.JSSMassMoments

@[expose] public section

/-!
# Mass of a graph of homogeneous pivot coordinates

The graph is first summed over independent pivot letters. All remaining
random quantities are functions of the same free mask.
-/

namespace JSS
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {q k : ℕ} [Fact q.Prime]
variable {w : ι → ℝ} {a : ι → ZMod q} {β : ℝ}

private theorem sparse_scale_pos (hpos : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hk : 0 < k) (hb : 0 ≤ β) (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k) :
    0 < β := by
  by_contra! h
  obtain rfl := le_antisymm h hb
  rw [zero_pow hk.ne'] at hm
  have hne : (univ : Finset ι).Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hs
    exact zero_ne_one hs
  exact (sum_pos (fun i _ => pow_pos (hpos i) (k+1)) hne).not_ge hm

variable {F P : Type} [Fintype F] [Fintype P]

omit [Fact q.Prime] in
private theorem sparse_pivot_sum [DecidableEq P] (w : ι → ℝ) (a : ι → ZMod q)
    (z : P → ZMod q) :
    (∑ y : P → ι, if ∀ j, a (y j) = z j then maskMass w y else 0) =
      ∏ j, symbolMass w a (z j) := by
  unfold symbolMass
  rw [prod_univ_sum (fun _ : P => (univ : Finset ι))
    (fun j i => if a i = z j then w i else 0), Fintype.piFinset_univ]
  apply sum_congr rfl
  intro y _
  simp [prod_ite_zero, maskMass]

/-- Joint law of the free and pivot masks. The pivot dimension may be zero. -/
theorem sparse_graph_mass_le [DecidableEq F] [DecidableEq P]
    (hpos : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) (hb : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (L : (F → ZMod q) →ₗ[ZMod q] (P → ZMod q)) (hc : Fintype.card P ≤ k) :
    (∑ x : F → ι, ∑ y : P → ι,
       if ∀ j, a (y j) = L (a ∘ x) j then maskMass w x * maskMass w y else 0) ≤
      β ^ Fintype.card P := by
  have hw : ∀ i, 0 ≤ w i := fun i => (hpos i).le
  have hp := sparse_scale_pos hpos hs hk hb hm
  let f : P → (F → ι) → ℝ := fun j x => symbolMass w a (L (a ∘ x) j)
  have hf : ∀ j x, 0 ≤ f j x := fun _ _ => symbolMass_nonneg hw _
  have hm' (j : P) : (∑ x, maskMass w x * f j x ^ k) ≤ β ^ k := by
    let l : (F → ZMod q) →ₗ[ZMod q] ZMod q := (LinearMap.proj j).comp L
    exact sparse_form_moment hw hs ha hm hz l
  refine le_trans (le_of_eq ?_) (sparse_product hk hc hp (maskMass w)
    (maskMass_nonneg hw) (maskMass_sum hs) f hf hm')
  apply sum_congr rfl
  intro x _
  change _ = maskMass w x * ∏ j, symbolMass w a (L (a ∘ x) j)
  rw [← sparse_pivot_sum w a (L (a ∘ x)), mul_sum]
  simp only [mul_ite, mul_zero]

/-- A sufficient family of pivot implications bounds the original mask event. -/
theorem sparse_pivot_mass_le {J : Type} [Fintype J] [DecidableEq J]
    (hpos : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) (hb : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (p : J → Prop) [DecidablePred p]
    (L : ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ({j // p j} → ZMod q))
    (hc : Fintype.card {j // p j} ≤ k)
    (E : (J → ι) → Prop) [DecidablePred E]
    (hE : ∀ x, E x → ∀ j : {j // p j}, a (x j) = L (fun i => a (x i)) j) :
    (∑ x : J → ι, if E x then ∏ j, w (x j) else 0) ≤ β ^ Fintype.card {j // p j} := by
  let G : ({j // ¬p j} → ι) × ({j // p j} → ι) → ℝ := fun z =>
    if ∀ j, a (z.2 j) = L (a ∘ z.1) j then maskMass w z.1 * maskMass w z.2 else 0
  have hG : ∑ z, G z ≤ β ^ Fintype.card {j // p j} := by
    rw [Fintype.sum_prod_type]
    exact sparse_graph_mass_le hpos hs ha hk hb hm hz L hc
  let e := (Equiv.piEquivPiSubtypeProd p (fun _ => ι)).trans (Equiv.prodComm _ _)
  rw [← e.sum_comp G] at hG
  refine le_trans (sum_le_sum ?_) hG
  intro x _
  have hmass : maskMass w (e x).1 * maskMass w (e x).2 = ∏ j, w (x j) := by
    rw [mul_comm]
    exact Fintype.prod_subtype_mul_prod_subtype p (fun j => w (x j))
  unfold G
  rw [hmass]
  split
  · rename_i hx
    exact le_of_eq (ite_eq_left (hE x hx)).symm
  · split
    · exact prod_nonneg fun _ _ => (hpos _).le
    · exact le_rfl

end
end JSS
