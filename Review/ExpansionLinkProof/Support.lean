module

public import Review.ExpansionLinkProof.SupportDefs

@[expose] public section

/-! # Signed partitions and the finished library of copy spaces -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSupport

open Finset Module
open scoped Classical
open FiniteMath.Boundary FiniteMath.Boundary.Expansion

variable {m k : ℕ}

theorem maximal_iff_family {V : Space m} : Maximal k V ↔ V ∈ Partition.family m k := by
  rw [Partition.family, mem_filter, Correction.mem_sign_pool]
  constructor
  · rintro ⟨hd, hc⟩
    have hc' : (Core.accepted V).card = 2 ^ finrank ℝ V := by
      rw [show finrank ℝ V = m - k by omega]
      exact hc
    obtain ⟨C, hC⟩ := (Core.maximal_iff V).mp hc'
    exact ⟨(congrArg Core.signSpan hC.symm).trans (C.span_eq.trans hC), hd, hc'⟩
  · rintro ⟨-, hd, hc⟩
    refine ⟨hd, ?_⟩
    rw [show m - k = finrank ℝ V by omega]
    exact hc

variable (S : SignedPartition m)

theorem mem_space {x : Fin m → ℝ} :
    x ∈ S.space ↔ ∀ i, x i = signs S.agrees i * x (S.least i) := Iff.rfl

theorem partition_mem : S.least ∈ Partition.partitions m S.blocks :=
  Partition.mem_partitions.mpr ⟨S.least_le, S.least_least, rfl⟩

theorem orient_mem : S.agrees ∈ Partition.orientations S.least :=
  Partition.mem_orientations.mpr S.agrees_least

theorem space_eq : S.space = (Partition.copies (partition_mem S) (orient_mem S)).space := by
  ext x
  rw [Partition.mem_space, mem_space]
  rfl

theorem space_injective {S T : SignedPartition m} (hb : S.blocks = T.blocks)
    (h : S.space = T.space) : S = T := by
  have hT : T.least ∈ Partition.partitions m S.blocks := hb ▸ partition_mem T
  have he : T.space = (Partition.copies hT (orient_mem T)).space := by
    ext x
    rw [Partition.mem_space, mem_space]
    rfl
  obtain ⟨h₁, h₂⟩ := Partition.copies_injective (partition_mem S) (orient_mem S) hT (orient_mem T)
    ((space_eq S).symm.trans (h.trans he))
  exact SignedPartition.ext h₁ h₂

theorem exists_partition {V : Space m} (hV : Maximal k V) :
    ∃ S : SignedPartition m, S.blocks + k = m ∧ S.space = V := by
  obtain ⟨t, C, ht, rfl⟩ := Partition.mem_family.mp (maximal_iff_family.mp hV)
  obtain ⟨hl, hi, hc⟩ := Partition.mem_partitions.mp (Partition.least_mem C)
  let S : SignedPartition m := ⟨Partition.least C, Partition.relative C, hl, hi,
    Partition.mem_orientations.mp (Partition.relative_mem C)⟩
  have hb : S.blocks = t := hc
  refine ⟨S, by omega, ?_⟩
  rw [← Partition.canonical C]
  ext x
  rw [Partition.mem_space, mem_space]
  rfl

theorem maximal_space (h : S.blocks + k = m) : Maximal k S.space :=
  maximal_iff_family.mpr (Partition.mem_family.mpr ⟨_, _, h, (space_eq S).symm⟩)

theorem partition_iff (V : Space m) :
    Maximal k V ↔ ∃! S : SignedPartition m, S.blocks + k = m ∧ S.space = V := by
  constructor
  · intro hV
    obtain ⟨S, hb, hS⟩ := exists_partition hV
    refine ⟨S, ⟨hb, hS⟩, fun T ⟨ht, hT⟩ => space_injective (by omega) (hT.trans hS.symm)⟩
  · rintro ⟨S, ⟨hb, rfl⟩, -⟩
    exact maximal_space S hb

theorem signs_cases (y : Fin m → Bool) (i : Fin m) : signs y i = 1 ∨ signs y i = -1 := by
  unfold signs
  cases y i <;> simp

theorem same_iff (i j : Fin m) : Same S.space i j ↔ S.least i = S.least j := by
  constructor
  · intro h
    by_contra hn
    let z : Fin m → ℝ := fun l => if S.least l = S.least i then signs S.agrees l else 0
    have hz : z ∈ S.space := by
      rw [mem_space]
      intro l
      have ho : signs S.agrees (S.least l) = 1 := by simp [signs, S.agrees_least]
      simp only [z, S.least_least, ho]
      split <;> simp
    have hi : z i ≠ 0 := by
      simp only [z, ite_true]
      rcases signs_cases S.agrees i with h | h <;> simp [h]
    have hj : z j = 0 := ite_eq_right (Ne.symm hn)
    rcases h with h | h
    · exact hi ((h z hz).trans hj)
    · exact hi ((h z hz).trans (by rw [hj, neg_zero]))
  · intro h
    have hx (x) (hx : x ∈ S.space) (l) := (mem_space S).mp hx l
    rcases signs_cases S.agrees i with hi | hi <;> rcases signs_cases S.agrees j with hj | hj
    · exact Or.inl fun x h' => by rw [hx x h' i, hx x h' j, hi, hj, h]
    · exact Or.inr fun x h' => by rw [hx x h' i, hx x h' j, hi, hj, h]; ring
    · exact Or.inr fun x h' => by rw [hx x h' i, hx x h' j, hi, hj, h]; ring
    · exact Or.inl fun x h' => by rw [hx x h' i, hx x h' j, hi, hj, h]

theorem span_space :
    Submodule.span ℝ (signs '' (accepted S.space : Set (Fin m → Bool))) = S.space := by
  have h := (Partition.copies (partition_mem S) (orient_mem S)).span_eq
  rw [← space_eq] at h
  exact h

theorem ncard_maximal (hk : k ≤ m) :
    {V : Space m | Maximal k V}.ncard = 2^k * Nat.stirlingSecond m (m-k) := by
  have h : {V : Space m | Maximal k V} = ↑(Partition.family m k) := by
    ext V
    exact maximal_iff_family
  rw [h, Set.ncard_coe_finset, Partition.card_family, Partition.A, ite_eq_left hk]

theorem chance (n : ℕ) {V : Space m} (hV : Maximal k V) :
    ((univ.filter fun x : Fin n → Fin m → Bool => ∀ j, signs (x j) ∈ V).card : ℝ) / 2^(m*n) =
      (1/2)^(k*n) := by
  have h : (univ.filter fun x : Fin n → Fin m → Bool => ∀ j, signs (x j) ∈ V) =
      Fintype.piFinset fun _ : Fin n => accepted V := by
    ext x
    simp [accepted]
  have hk : m * n = (m-k) * n + k * n := by rw [← add_mul, Nat.sub_add_cancel (by have := hV.1; omega)]
  rw [h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hV.2, hk, pow_add]
  push_cast
  rw [← pow_mul, one_div_pow]
  field_simp

end FiniteMath.Verification.ExpansionLinkSupport
end
