module

public import Review.MarginTailProof.Free

@[expose] public section

/-! # Minimal dependencies modulo an existing family -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {I : Type} [Fintype I] {X : I → Word n} {W : Finset (Word n)}

abbrev enum (W : Finset (Word n)) : W → Word n := Subtype.val

def Fault (X : I → Word n) (W : Finset (Word n)) : Prop :=
  ∃ (μ : I → ℚ) (q : ℚ) (ν : Word n → ℚ), (∃ y ∈ W, ν y ≠ 0) ∧
    ∀ j, val μ q (col X j) = ∑ y ∈ W, ν y * bit (y j)

lemma fail_eq (W : Finset (Word n)) (ν : W → ℚ) (j : Fin n) :
    (∑ i, if enum W i j then ν i else 0) =
      ∑ y ∈ W, (if h : y ∈ W then ν ⟨y, h⟩ else 0) * bit (y j) := by
  rw [← sum_coe_sort W]
  apply sum_congr rfl
  intro y _
  simp [enum, y.2, bit, mul_ite]

lemma fault_free (hX : Free X) (H : ¬ Fault X W) : Free (Sum.elim X (enum W)) := by
  intro μ q h
  have f (j : Fin n) : val (μ ∘ Sum.inl) q (col X j) =
      ∑ i, if enum W i j then (μ ∘ Sum.inr) i else 0 := by
    have a : val μ q (col (Sum.elim X (enum W)) j) = 0 := sub_eq_zero.2 (h j).symm
    rw [col_sum, val_sum] at a
    exact sub_eq_zero.1 a
  have z (i : W) : μ (.inr i) = 0 := by
    by_contra hz
    apply H
    refine ⟨μ ∘ Sum.inl, q, fun y => if h : y ∈ W then μ (.inr ⟨y,h⟩) else 0,
      ⟨i, i.2, by simpa [i.2] using hz⟩, fun j => ?_⟩
    exact (f j).trans (fail_eq W (μ ∘ Sum.inr) j)
  obtain ⟨u,r⟩ := free_zero hX (μ ∘ Sum.inl) q (fun j => by rw [f]; simp [z])
  exact ⟨funext fun i => Sum.rec (fun i => congrFun u i) z i, r⟩

lemma fault_of_dep (X : I → Word n) (hn : 0 < n) (H : ¬ Free (enum W)) : Fault X W := by
  unfold Free at H
  push Not at H
  obtain ⟨μ, q, h, bad⟩ := H
  have : ∃ y, μ y ≠ 0 := by
    by_contra! z
    have eq := show μ = 0 from funext z
    have a := h ⟨0, hn⟩
    simp [eq] at a
    exact bad eq a.symm
  obtain ⟨i,hi⟩ := this
  exact ⟨0, q, fun y => if h : y ∈ W then μ ⟨y,h⟩ else 0,
    ⟨i, i.2, by simpa [i.2] using hi⟩, fun j => by rw [val_nil, ← fail_eq, h]⟩

lemma fault_min (H : Fault X W) :
    ∃ (A : Finset (Word n)) (μ : I → ℚ) (q : ℚ) (ν : Word n → ℚ),
    A ⊆ W ∧ A.Nonempty ∧ (∀ y ∈ A, ν y ≠ 0) ∧
    (∀ j, val μ q (col X j) = ∑ y ∈ A, ν y * bit (y j)) ∧
    (∀ y ∈ A, ¬ Fault X (A.erase y)) := by
  let S := W.powerset.filter (Fault X)
  obtain ⟨A, ha, m⟩ := exists_min_image S card
    ⟨W, mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), H⟩⟩
  obtain ⟨a, μ, q, ν, ⟨y, hy, ny⟩, eq⟩ := mem_filter.1 ha
  have sub := mem_powerset.1 a
  have min (z) (hz : z ∈ A) : ¬ Fault X (A.erase z) := by
    intro bad
    exact (Nat.not_le.2 (card_erase_lt_of_mem hz))
      (m _ (mem_filter.2 ⟨mem_powerset.2 ((erase_subset z A).trans sub), bad⟩))
  refine ⟨A, μ, q, ν, sub, ⟨y,hy⟩, ?_, eq, min⟩
  intro z hz h
  apply min z hz
  exact ⟨μ,q,ν,⟨y, mem_erase.2 ⟨fun e => ny (e ▸ h), hy⟩, ny⟩,
    fun j => by rw [eq, ← add_sum_erase A _ hz, h, zero_mul, zero_add]⟩


lemma extend_dep (hX : Free X) (H : Fault X W) :
    ∃ (A : Finset (Word n)) (y : Word n) (μ : I ⊕ A → ℚ) (q : ℚ),
    A ⊆ W ∧ y ∈ W ∧ y ∉ A ∧ Free (Sum.elim X (enum A)) ∧
    Fits (Sum.elim X (enum A)) y μ q ∧ (∀ i : A, μ (.inr i) ≠ 0) ∧ Fault X (insert y A) := by
  obtain ⟨D, α, q, ν, sub, ⟨y,hy⟩, nz, eq, min⟩ := fault_min H
  let A := D.erase y
  let t := (ν y)⁻¹
  let μ : I ⊕ A → ℚ := Sum.elim (fun i => t * α i) (fun i => t * ν i)
  have t0 : t ≠ 0 := inv_ne_zero (nz y hy)
  refine ⟨A, y, μ, t*q, (erase_subset _ _).trans sub, sub hy, notMem_erase _ _,
    fault_free hX (min y hy), ?_, fun i => mul_ne_zero t0 (nz i (mem_of_mem_erase i.2)), ?_⟩
  swap
  · unfold A
    rw [insert_erase hy]
    exact ⟨α,q,ν,⟨y,hy,nz y hy⟩,eq⟩
  intro j
  have left : val (μ ∘ Sum.inl) (t*q) (col X j) = t * val α q (col X j) := by
    change val (fun i => t * α i) (t*q) (col X j) = _
    simp only [MarginGain.val, mul_sub, mul_sum, mul_ite, mul_zero]
  have right : (∑ i : A, if col (enum A) j i then (μ ∘ Sum.inr) i else 0) =
      t * ∑ z ∈ A, ν z * bit (z j) := by
    rw [← sum_coe_sort A, mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [μ, Function.comp_apply, Sum.elim_inr, col, enum, bit, mul_ite, mul_zero, mul_one]
    rfl
  rw [col_sum, val_sum, left, eq, ← add_sum_erase D _ hy]
  change _ - (∑ i : A, if col (enum A) j i then (μ ∘ Sum.inr) i else 0) = _
  rw [right, mul_add, ← mul_assoc, inv_mul_cancel₀ (nz y hy), one_mul, add_sub_cancel_right]

lemma dep_free (hn : 0 < n) (h : ¬ Free (enum W)) :
    ∃ (A : Finset (Word n)) (y : Word n) (μ : A → ℚ) (q : ℚ),
    A ⊆ W ∧ y ∈ W ∧ y ∉ A ∧ Free (enum A) ∧ Fits (enum A) y μ q ∧ (∀ i : A, μ i ≠ 0) ∧
      Fault (Fin.elim0 : Fin 0 → Word n) (insert y A) := by
  let X : Fin 0 → Word n := Fin.elim0
  obtain ⟨A,y,μ,q,sub,hy,ne,f,H,nz,fault⟩ := extend_dep (free_empty hn X) (fault_of_dep X hn h)
  refine ⟨A,y,μ ∘ Sum.inr,q,sub,hy,ne,?_,?_,nz,fault⟩
  · exact free_equiv f (Equiv.emptySum (Fin 0) A).symm
  · intro j
    have := H j
    rw [col_sum, val_sum] at this
    simpa [show val (μ ∘ Sum.inl) q (col X j) = q by simp [MarginGain.val]] using this

lemma outside_two {A : Finset (Word n)} {y : Word n} (hy : ¬ InSpace X y)
    (sep : ∀ z ∈ A, y ∉ line X z) (μ : I ⊕ A → ℚ) (q : ℚ)
    (fits : Fits (Sum.elim X (enum A)) y μ q) :
    ∃ i j : A, i ≠ j := by
  by_contra! h
  have : Subsingleton A := ⟨h⟩
  cases isEmpty_or_nonempty A with
  | inl hA =>
    apply hy
    refine ⟨μ ∘ Sum.inl, q, fun j => ?_⟩
    rw [← fits j, col_sum, val_sum]
    simp [MarginGain.val]
  | inr hA =>
    obtain ⟨z⟩ := hA
    apply sep z z.2
    refine mem_filter.2 ⟨mem_univ _, -μ (.inr z), μ ∘ Sum.inl, q, fun j => ?_⟩
    rw [← fits j, col_sum, val_sum]
    change val (μ ∘ Sum.inl) q (col X j) - (∑ i : A, if (i : Word n) j then μ (.inr i) else 0) = _
    rw [Fintype.sum_eq_single z (fun i ne => False.elim (ne (h i z)))]
    simp only [bit, mul_ite, mul_one, mul_zero]
    by_cases z1 : (z : Word n) j = true <;> simp [z1]; ring

end MarginPoly.Tail
