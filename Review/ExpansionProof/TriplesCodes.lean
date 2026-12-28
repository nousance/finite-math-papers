module

public import Review.ExpansionProof.TriplesProfile

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth.Triples

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ}

/-! # Signed presentations on a fixed active support

Each presentation assigns labels to named blocks and chooses a sign on
every label. For a fixed space the ambiguity is exactly a permutation of
the block names and an independent sign change on each block.
-/

/-- Assign each active label to a block, using each block at least twice. -/
def assignments (m k : ℕ) : Finset (Fin m → Fin k) :=
  univ.filter (fun f => ∀ j, 2 ≤ (univ.filter (fun i => f i = j)).card)

abbrev Presentation (m k : ℕ) := (Fin m → Fin k) × (Fin m → Bool)

def presentations (m k : ℕ) : Finset (Presentation m k) := assignments m k ×ˢ univ

theorem mem_presentations {D : Presentation m k} :
    D ∈ presentations m k ↔ ∀ j, 2 ≤ (univ.filter (fun i => D.1 i = j)).card := by
  simp [presentations, assignments]

theorem onto {D : Presentation m k} (h : D ∈ presentations m k) : Surjective D.1 := by
  intro j
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (mem_presentations.mp h j))
  exact ⟨i, (mem_filter.mp hi).2⟩

def realize (D : Presentation m k) : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := sign (D.2 i) * x (D.1 i)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def allowed (D : Presentation m k) : Space m := LinearMap.range (realize D)

theorem dim_allowed {D : Presentation m k} (h : D ∈ presentations m k) :
    finrank ℝ (allowed D) = k := by
  have hi : Injective (realize D) := by
    intro x y he
    funext j
    obtain ⟨i, rfl⟩ := onto h j
    exact mul_left_cancel₀ (sign_ne_zero (D.2 i)) (congrFun he i)
  rw [allowed, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

theorem sign_beq (a b : Bool) : sign (a == b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

/-- A basis vector of the free coordinates detects a change of block.
The all-ones input then detects the relative sign. -/
theorem allowed_eq_iff {D : Presentation m k} (h : D ∈ presentations m k)
    (C : SignedCopy m k) :
    allowed D = C.space ↔
      (∀ i, D.1 i = D.1 (C.rep (C.block i))) ∧
      (∀ i, D.2 i = (C.orient i == D.2 (C.rep (C.block i)))) := by
  constructor
  · intro he
    have ht (x : Fin k → ℝ) (i) :
        sign (D.2 i) * x (D.1 i) = sign (C.orient i) *
          (sign (D.2 (C.rep (C.block i))) * x (D.1 (C.rep (C.block i)))) :=
      C.mem_iff.mp (he ▸ (show realize D x ∈ allowed D from ⟨x, rfl⟩)) i
    constructor
    · intro i
      by_contra hn
      have hx := ht (Pi.single (D.1 i) 1) i
      simp [Ne.symm hn] at hx
    · intro i
      apply FiniteMath.Review.ExpansionGeometry.sign_injective
      simpa only [Pi.one_apply, mul_one, sign_beq] using ht 1 i
  · rintro ⟨hb, ho⟩
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [C.dim, dim_allowed h])
    rintro _ ⟨x, rfl⟩
    rw [C.mem_iff]
    intro i
    change sign (D.2 i) * x (D.1 i) = sign (C.orient i) *
      (sign (D.2 (C.rep (C.block i))) * x (D.1 (C.rep (C.block i))))
    rw [hb i, ho i, sign_beq, mul_assoc]

def normalize {D : Presentation m k} (h : D ∈ presentations m k) : SignedCopy m k where
  block := D.1
  rep := surjInv (onto h)
  orient i := D.2 i == D.2 (surjInv (onto h) (D.1 i))
  block_rep := surjInv_eq (onto h)
  orient_rep j := by simp [surjInv_eq]

theorem allowed_normalize {D : Presentation m k} (h : D ∈ presentations m k) :
    allowed D = (normalize h).space := by
  rw [allowed_eq_iff h]
  constructor
  · intro i
    exact (surjInv_eq (onto h) _).symm
  · intro i
    change D.2 i = ((D.2 i == D.2 (surjInv (onto h) (D.1 i))) ==
      D.2 (surjInv (onto h) (D.1 i)))
    cases D.2 i <;> cases D.2 (surjInv (onto h) (D.1 i)) <;> rfl

def full (m : ℕ) := (planes m 3).filter (fun V => active V = univ)

theorem allowed_full (hd : k + 3 = m) {D : Presentation m k} (h : D ∈ presentations m k) :
    allowed D ∈ full m := by
  rw [allowed_normalize h, full, mem_filter, mem_three_iff, full_iff]
  refine ⟨⟨_, normalize h, hd, rfl⟩, fun j => ?_⟩
  rw [size_eq]
  exact mem_presentations.mp h j

/-- The possible changes of presentation of a fixed signed copy space. -/
abbrev Changes (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

def relabel (C : SignedCopy m k) (r : Changes k) : Presentation m k :=
  (r.1 ∘ C.block, fun i => C.orient i == r.2 (C.block i))

theorem relabel_injective (C : SignedCopy m k) : Injective (relabel C) := by
  intro r s h
  apply Prod.ext
  · apply Equiv.ext
    intro j
    simpa [relabel, C.block_rep] using congrFun (congrArg Prod.fst h) (C.rep j)
  · funext j
    simpa [relabel, C.block_rep, C.orient_rep] using congrFun (congrArg Prod.snd h) (C.rep j)

theorem relabel_mem (C : SignedCopy m k) (hc : active C.space = univ) (r : Changes k) :
    relabel C r ∈ presentations m k := by
  rw [mem_presentations]
  intro j
  have h := (full_iff C).mp hc (r.1.symm j)
  simpa only [relabel, comp_apply, ← r.1.eq_symm_apply, size_eq] using h

theorem allowed_eq_relabel {D : Presentation m k} (h : D ∈ presentations m k)
    (C : SignedCopy m k) : allowed D = C.space ↔ ∃ r, relabel C r = D := by
  rw [allowed_eq_iff h]
  constructor
  · rintro ⟨hb, ho⟩
    have hs : Surjective (D.1 ∘ C.rep) := by
      intro j
      obtain ⟨i, rfl⟩ := onto h j
      exact ⟨C.block i, (hb i).symm⟩
    let p := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, rfl⟩)
    refine ⟨(p, D.2 ∘ C.rep), ?_⟩
    exact Prod.ext (funext fun i => (hb i).symm) (funext fun i => (ho i).symm)
  · rintro ⟨r, rfl⟩
    simp [relabel, C.block_rep, C.orient_rep]

theorem card_fiber (C : SignedCopy m k) (hc : active C.space = univ) :
    ((presentations m k).filter (fun D => allowed D = C.space)).card = k.factorial * 2 ^ k := by
  have he : (presentations m k).filter (fun D => allowed D = C.space) =
      univ.image (relabel C) := by
    ext D
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h, he⟩
      obtain ⟨r, hr⟩ := (allowed_eq_relabel h C).mp he
      exact ⟨r, mem_univ _, hr⟩
    · rintro ⟨r, -, rfl⟩
      have hr := relabel_mem C hc r
      exact ⟨hr, (allowed_eq_relabel hr C).mpr ⟨r, rfl⟩⟩
  rw [he, card_image_of_injective _ (relabel_injective C), card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The presentation count, with every block permutation and block sign
accounted for exactly once in each fiber. -/
theorem count_presentations (hd : k + 3 = m) :
    (assignments m k).card * 2 ^ m = (full m).card * (k.factorial * 2 ^ k) := by
  have hm : Set.MapsTo (allowed (m := m) (k := k)) (↑(presentations m k)) (↑(full m)) :=
    fun D h => allowed_full hd (D := D) h
  have hf (V : Space m) (h : V ∈ full m) :
      ((presentations m k).filter (fun D => allowed D = V)).card = k.factorial * 2 ^ k := by
    obtain ⟨hV, ha⟩ := mem_filter.mp h
    obtain ⟨l, C, hl, rfl⟩ := mem_three_iff.mp hV
    have : l = k := by omega
    subst l
    exact card_fiber C ha
  have he := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl hf, sum_const, smul_eq_mul] at he
  simpa only [presentations, card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using he

/-! The remaining checks use only functions on at most six labels. -/

theorem four : (full 4).card = 8 := by
  have h := count_presentations (k := 1) (m := 4) rfl
  rw [show (assignments 4 1).card = 1 by decide +kernel] at h
  norm_num [Nat.factorial] at h
  omega

theorem five : (full 5).card = 80 := by
  have h := count_presentations (k := 2) (m := 5) rfl
  rw [show (assignments 5 2).card = 20 by decide +kernel] at h
  norm_num [Nat.factorial] at h
  omega

theorem six : (full 6).card = 120 := by
  have h := count_presentations (k := 3) (m := 6) rfl
  rw [show (assignments 6 3).card = 90 by decide +kernel] at h
  norm_num [Nat.factorial] at h
  omega

end FiniteMath.Boundary.Expansion.Sixth.Triples
end
