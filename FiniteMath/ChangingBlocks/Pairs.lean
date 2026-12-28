module

public import FiniteMath.ChangingBlocks.Bound
public import FiniteMath.ChangingBlocks.PairsChance
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Two mixtures with the same reports

Colour the slots with b-1 colours, as equally as possible, and permute the entries of one
point by all permutations that keep the colours. A block of b slots contains two slots of
one colour, and a report with this block does not see their exchange. So the even and the
odd permutations give two mixtures with the same reports.

For pooled blocks through one slot, the corners of a small cube in m-b+1 other slots do
the same: a block contains one of these slots, and the report does not see this coordinate.
-/

open Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-! ## Permutations that keep the colours -/

/-- The slots can be coloured with prescribed numbers of slots of each colour. -/
theorem exists_colouring {c : ℕ} (size : Fin c → ℕ) (h : ∑ j, size j = Fintype.card ι) :
    ∃ f : ι → Fin c, ∀ j, Fintype.card {i // f i = j} = size j := by
  let e : ι ≃ Σ j, Fin (size j) := Fintype.equivOfCardEq (by simp [h])
  refine ⟨fun i => (e i).1, fun j => ?_⟩
  rw [← Fintype.card_fin (size j)]
  exact Fintype.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype j))

/-- Some vector of slot probabilities has different entries. -/
theorem exists_different [Nonempty ι] : ∃ p ∈ simplex ι, p.Injective := by
  let e := Fintype.equivFin ι
  have pos : 0 < ∑ j, (((e j : ℕ) : ℝ) + 1) :=
    Finset.sum_pos (fun j _ => by positivity) univ_nonempty
  refine ⟨fun i => (((e i : ℕ) : ℝ) + 1) / ∑ j, (((e j : ℕ) : ℝ) + 1),
    ⟨fun i => by positivity, ?_⟩, fun i j h => ?_⟩
  · rw [← Finset.sum_div, div_self pos.ne']
  · have h := (div_left_inj₀ pos.ne').mp h
    exact e.injective (Fin.ext (by exact_mod_cast add_right_cancel h))

/-- At the bound one pair of mixtures works for all group sizes: F(m, b)/2 types on each
side, all different and with equal weights, and the same reports for every n, with the
labels of the block lost or the block pooled. -/
theorem invisible_pair (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) :
    ∃ p q : Fin (bound (Fintype.card ι) b / 2) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ allBlocks ι b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance lost B x (p i) = ∑ i, chance lost B x (q i) ∧
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨sum, _, two⟩ := bound_parts (Fintype.card ι) b hb hm
  obtain ⟨f, hf⟩ := exists_colouring (ι := ι)
    (fun j : Fin (b-1) => (Fintype.card ι + j)/(b-1))
    (by rw [← Finset.sum_range fun j => (Fintype.card ι + j)/(b-1), sum])
  obtain ⟨p, ⟨nonneg, one⟩, inj⟩ := exists_different (ι := ι)
  let G : Finset (Equiv.Perm ι) := univ.filter fun σ => f ∘ σ = f
  have cG : G.card = 2 * (bound (Fintype.card ι) b / 2) := by
    rw [Nat.mul_div_cancel' two, ← Fintype.card_subtype, DomMulAct.stabilizer_card, bound,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun j _ => by rw [hf j]
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := b) hm
  -- two slots of B with the same colour are exchanged
  have turn : ∀ B ∈ allBlocks ι b, ∃ t : Equiv.Perm ι → Equiv.Perm ι, ∀ σ ∈ G, t σ ∈ G ∧
      t (t σ) = σ ∧ (Equiv.Perm.sign (t σ) = 1 ↔ ¬ Equiv.Perm.sign σ = 1) ∧
      ∀ R ∈ ({lost, pooled} : Set (Kind ι)), ∀ (n : ℕ) (x : Fin n → ι),
        chance R B x (fun i => p (t σ i)) = chance R B x fun i => p (σ i) := by
    intro B hB
    obtain ⟨k, hk, l, hl, kl, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := B) (t := (univ : Finset (Fin (b-1)))) (f := f)
      (by rw [Finset.card_univ, Fintype.card_fin, show B.card = b from hB]; omega)
      fun _ _ => mem_univ _
    have keep : ∀ i, f (Equiv.swap k l i) = f i := fun i => by
      by_cases ik : i = k
      · rw [ik, Equiv.swap_apply_left, e]
      · by_cases il : i = l
        · rw [il, Equiv.swap_apply_right, e]
        · rw [Equiv.swap_apply_of_ne_of_ne ik il]
    have fix : ∀ i ∉ B, Equiv.swap k l i = i := fun i hi =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hk)) fun h => hi (h ▸ hl)
    refine ⟨fun σ => σ * Equiv.swap k l, fun σ hσ => ⟨?_, ?_, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨mem_univ _, funext fun i => ?_⟩
      have := congrFun (Finset.mem_filter.mp hσ).2 (Equiv.swap k l i)
      exact this.trans (keep i)
    · simp [mul_assoc]
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap kl]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
    · rintro R (rfl | rfl) n x
      · exact chance_lost_perm fix x fun i => p (σ i)
      · exact chance_pooled_perm fix x fun i => p (σ i)
  obtain ⟨r, s, hr, hs, ir, is, ne, same⟩ := exists_pair G (fun σ => Equiv.Perm.sign σ = 1)
    (fun σ i => p (σ i)) (O := allBlocks ι b) (K := {lost, pooled})
    (fun σ _ τ _ h => Equiv.ext fun i => inj (congrFun h i))
    (fun σ _ => ⟨fun i => nonneg _, (Equiv.sum_comp σ p).trans one⟩) ⟨B, hB⟩ turn cG
  exact ⟨r, s, hr, hs, ir, is, ne, fun B hB n x =>
    ⟨same B hB lost (by simp) n x, same B hB pooled (by simp) n x⟩⟩

/-! ## A small cube -/

/-- Corner A of the cube: 2/(2m) in the slots of A, 1/(2m) in the others, and the rest in
slot i. -/
noncomputable def corner (i : ι) (A : Finset ι) (j : ι) : ℝ :=
  if j = i then 1 - ∑ k ∈ univ.erase i, (if k ∈ A then 2 else 1) / (2 * Fintype.card ι : ℝ)
  else (if j ∈ A then 2 else 1) / (2 * Fintype.card ι : ℝ)

theorem corner_sum (i : ι) (A : Finset ι) : ∑ j, corner i A j = 1 := by
  rw [← Finset.add_sum_erase univ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, corner i A j =
      ∑ k ∈ univ.erase i, (if k ∈ A then 2 else 1) / (2 * Fintype.card ι : ℝ) :=
    Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [this, corner, ite_eq_left rfl]
  ring

theorem corner_mem (i : ι) (A : Finset ι) : corner i A ∈ simplex ι := by
  have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨fun j => ?_, corner_sum i A⟩
  unfold corner
  split_ifs
  · rw [sub_nonneg]
    calc ∑ k ∈ univ.erase i, (if k ∈ A then 2 else 1) / (2 * Fintype.card ι : ℝ)
        ≤ ∑ k : ι, (if k ∈ A then 2 else 1) / (2 * Fintype.card ι : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun k _ _ => by split_ifs <;> positivity
      _ ≤ ∑ _k : ι, 1 / (Fintype.card ι : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [div_le_div_iff₀ (by positivity) pos]
          split_ifs <;> linarith
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_one_div_cancel pos.ne'
  · positivity
  · positivity

/-- The corners are different. -/
theorem corner_injOn (i : ι) (S : Finset ι) (hi : i ∉ S) :
    Set.InjOn (corner i) (S.powerset : Set (Finset ι)) := by
  have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have key : ∀ A ⊆ S, ∀ j, j ∈ A ↔ j ≠ i ∧ corner i A j = 2 / (2 * Fintype.card ι : ℝ) := by
    intro A hA j
    by_cases ji : j = i
    · exact ⟨fun h => absurd (hA (ji ▸ h)) hi, fun h => absurd ji h.1⟩
    · rw [corner, ite_eq_right ji, div_left_inj₀ (by positivity)]
      by_cases h : j ∈ A <;> simp [h, ji]
  intro A hA A' hA' h
  ext j
  rw [key A (Finset.mem_powerset.mp hA), key A' (Finset.mem_powerset.mp hA'), h]

/-- The same for pooled blocks through one slot, with 2^(m-b) types on each side. -/
theorem invisible_pair_through (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) :
    ∃ p q : Fin (2^(Fintype.card ι - b)) → ι → ℝ,
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      p.Injective ∧ q.Injective ∧ (∀ i j, p i ≠ q j) ∧
      ∀ B ∈ blocksThrough i b, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance pooled B x (p i) = ∑ i, chance pooled B x (q i) := by
  obtain ⟨S, hS, cS⟩ := Finset.exists_subset_card_eq (s := univ.erase i)
    (n := Fintype.card ι - b + 1)
    (by rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]; omega)
  have iS : i ∉ S := fun h => Finset.notMem_erase i univ (hS h)
  obtain ⟨B, iB, _, hB⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ {i}) (n := b) (by rw [Finset.card_singleton]; omega) hm
  -- a slot k of the cube in B is put into A or taken out
  have turn : ∀ B ∈ blocksThrough i b, ∃ t : Finset ι → Finset ι, ∀ A ∈ S.powerset,
      t A ∈ S.powerset ∧ t (t A) = A ∧ (Even (t A).card ↔ ¬ Even A.card) ∧
      ∀ R ∈ ({pooled} : Set (Kind ι)), ∀ (n : ℕ) (x : Fin n → ι),
        chance R B x (corner i (t A)) = chance R B x (corner i A) := by
    intro B hB
    obtain ⟨cB, iB⟩ := hB
    obtain ⟨k, hk⟩ : (S ∩ B).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_union_add_card_inter S B
      have := Finset.card_le_univ (S ∪ B)
      omega
    obtain ⟨kS, kB⟩ := Finset.mem_inter.mp hk
    have see : ∀ A A' : Finset ι, (∀ j ≠ k, j ∈ A ↔ j ∈ A') → ∀ (n : ℕ) (x : Fin n → ι),
        chance pooled B x (corner i A) = chance pooled B x (corner i A') := by
      intro A A' h n x
      refine chance_pooled_congr (fun j hj => ?_)
        ((corner_sum i A).trans (corner_sum i A').symm) x
      have ji : j ≠ i := fun e => hj (e ▸ iB)
      have jk : j ≠ k := fun e => hj (e ▸ kB)
      simp only [corner, ite_eq_right ji, h j jk]
    refine ⟨fun A => if k ∈ A then A.erase k else insert k A, fun A hA => ?_⟩
    have hA := Finset.mem_powerset.mp hA
    by_cases h : k ∈ A
    · have c := Finset.card_erase_add_one h
      simp only [ite_eq_left h]
      refine ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hA), ?_, ?_, ?_⟩
      · rw [ite_eq_right (Finset.notMem_erase k A), Finset.insert_erase h]
      · rw [← c, Nat.even_add_one, not_not]
      · rintro R rfl n x
        exact see _ _ (fun j hj => by simp [hj]) n x
    · simp only [ite_eq_right h]
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset kS hA), ?_, ?_, ?_⟩
      · rw [ite_eq_left (Finset.mem_insert_self k A), Finset.erase_insert h]
      · rw [Finset.card_insert_of_notMem h, Nat.even_add_one]
      · rintro R rfl n x
        exact see _ _ (fun j hj => by simp [hj]) n x
  obtain ⟨r, s, hr, hs, ir, is, ne, same⟩ := exists_pair S.powerset (fun A => Even A.card)
    (corner i) (corner_injOn i S iS) (fun A _ => corner_mem i A) (O := blocksThrough i b)
    ⟨B, hB, Finset.singleton_subset_iff.mp iB⟩ {pooled} turn
    (N := 2^(Fintype.card ι - b)) (by rw [Finset.card_powerset, cS, pow_succ, Nat.mul_comm])
  exact ⟨r, s, hr, hs, ir, is, ne, fun B hB n x => same B hB pooled rfl n x⟩

end ChangingBlocks
