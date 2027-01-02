module

public import Review.NearFair.Analytic.CircuitPairCertificate
public import Review.NearFair.Analytic.CircuitClassification
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Normalizing two arbitrary four-row circuits -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

def firstFour (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩

def lastFour (i : Fin 4) : Fin 8 := ⟨4 + i.val, by omega⟩

/-- An arbitrary first four rows and at most four further distinct rows can
be placed in one injective eight-row selection with the prescribed order. -/
theorem exists_eight_extension {m : ℕ} (hm : 8 ≤ m)
    (a : Fin 4 ↪ Fin m) (T : Finset (Fin m)) (hT : T.card ≤ 4)
    (hdisj : ∀ i, a i ∉ T) :
    ∃ e : Fin 8 ↪ Fin m, (∀ i, e (firstFour i) = a i) ∧
      ∀ j : Fin T.card, e ⟨4 + j.val, by omega⟩ = subsetEmbedding T j := by
  let f : Fin 4 ⊕ Fin T.card → Fin m := Sum.elim
    (fun i => ⟨i.val, by omega⟩) (fun j => ⟨4 + j.val, by omega⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        congr 1
        apply Fin.ext
        exact congrArg (fun z : Fin m => z.val) hxy
      | inr y =>
        have h := congrArg Fin.val hxy
        dsimp [f] at h
        omega
    | inr x =>
      cases y with
      | inl y =>
        have h := congrArg Fin.val hxy
        dsimp [f] at h
        omega
      | inr y =>
        congr 1
        apply Fin.ext
        have h := congrArg Fin.val hxy
        dsimp [f] at h
        omega
  let g : Fin 4 ⊕ Fin T.card → Fin m := Sum.elim a (subsetEmbedding T)
  have hg : Function.Injective g := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (a.injective hxy)
      | inr y =>
        change a x = subsetEmbedding T y at hxy
        exact False.elim (hdisj x (hxy.symm ▸ subsetEmbedding_mem T y))
    | inr x =>
      cases y with
      | inl y =>
        change subsetEmbedding T x = a y at hxy
        exact False.elim (hdisj y (hxy ▸ subsetEmbedding_mem T x))
      | inr y => exact congrArg Sum.inr ((subsetEmbedding T).injective hxy)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨(Fin.castLEEmb hm).trans π.toEmbedding, ?_, ?_⟩
  · intro i
    exact hπ (Sum.inl i)
  · intro j
    exact hπ (Sum.inr j)

def selectedSet {r m : ℕ} (a : Fin r ↪ Fin m) : Finset (Fin m) := univ.map a

theorem mem_selectedSet {r m : ℕ} (a : Fin r ↪ Fin m) (i : Fin r) :
    a i ∈ selectedSet a := mem_map.mpr ⟨i, mem_univ i, rfl⟩

theorem sum_selectedSet {r m : ℕ} (a : Fin r ↪ Fin m) (f : Fin m → ℤ) :
    (∑ i, f (a i)) = ∑ i ∈ selectedSet a, f i := by simp [selectedSet]

def pairCoefficients {m : ℕ} (a : Fin 4 ↪ Fin m) (B : Finset (Fin m))
    (σ τ : Fin m → Bool) (i : Fin 4) : Fin 3 :=
  if a i ∈ B then if σ (a i) = τ (a i) then 2 else 0 else 1

theorem pairCoefficient_zero_iff {m : ℕ} (a : Fin 4 ↪ Fin m) (B : Finset (Fin m))
    (σ τ : Fin m → Bool) (i : Fin 4) :
    pairCoefficients a B σ τ i = 1 ↔ a i ∉ B := by
  by_cases hb : a i ∈ B <;> by_cases hs : σ (a i) = τ (a i) <;>
    simp [pairCoefficients, hb, hs]

theorem pairCoefficient_term {m : ℕ} (a : Fin 4 ↪ Fin m) (B : Finset (Fin m))
    (σ τ v : Fin m → Bool) (i : Fin 4) :
    ((pairCoefficients a B σ τ i).val - 1 : ℤ) * signInt (xor (σ (a i)) (v (a i))) =
      if a i ∈ B then signInt (xor (τ (a i)) (v (a i))) else 0 := by
  by_cases hb : a i ∈ B
  · cases hs : σ (a i) <;> cases ht : τ (a i) <;> cases hv : v (a i) <;>
      norm_num [pairCoefficients, hb, hs, ht, hv, signInt]
  · simp [pairCoefficients, hb]

theorem pairCoefficient_zeros {m : ℕ} (a : Fin 4 ↪ Fin m) (B : Finset (Fin m))
    (hB : B.card = 4) (σ τ : Fin m → Bool) :
    ((univ : Finset (Fin 4)).filter (fun i => pairCoefficients a B σ τ i = 1)).card =
      (B \ selectedSet a).card := by
  have hf : (univ : Finset (Fin 4)).filter (fun i => pairCoefficients a B σ τ i = 1) =
      univ.filter (fun i => a i ∉ B) := filter_congr (fun i _ => pairCoefficient_zero_iff a B σ τ i)
  rw [hf]
  have hm : (univ.filter (fun i : Fin 4 => a i ∉ B)).map a = selectedSet a \ B := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff, selectedSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  calc (univ.filter (fun i : Fin 4 => a i ∉ B)).card
      = (selectedSet a \ B).card := by rw [← hm, card_map]
    _ = (B \ selectedSet a).card := card_sdiff_comm (by simpa [selectedSet] using hB.symm)

theorem sum_filter_fin_lt {t r : ℕ} (htr : t ≤ r) (f : Fin r → ℤ) :
    (∑ j : Fin r, if j.val < t then f j else 0) =
      ∑ j : Fin t, f (Fin.castLE htr j) := by
  rw [← sum_filter]
  refine sum_bij (fun j hj => (⟨j.val, (mem_filter.mp hj).2⟩ : Fin t))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _ b _ hab
    exact Fin.ext (congrArg (fun j : Fin t => j.val) hab)
  · intro j _
    refine ⟨Fin.castLE htr j, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, ?_⟩
    rfl
  · intro j _
    rfl

theorem sum_subsetEmbedding_int {m : ℕ} (S : Finset (Fin m)) (f : Fin m → ℤ) :
    (∑ i : Fin S.card, f (subsetEmbedding S i)) = ∑ i ∈ S, f i := by
  have h := S.equivFin.symm.sum_comp (fun j : S => f j)
  exact h.trans (sum_coe_sort S f)

/-- Normalization of two arbitrary four-circuits. The same embedding and
coordinate flips work for every column, before the random matrix is chosen. -/
theorem exists_circuit_pair_normal_form {m : ℕ} (hm : 8 ≤ m)
    (a : Fin 4 ↪ Fin m) (B : Finset (Fin m)) (hB : B.card = 4)
    (σ τ : Fin m → Bool) :
    ∃ e : Fin 8 ↪ Fin m, ∃ μ : Fin 8 → Bool, ∀ v : Fin m → Bool,
      (∑ i : Fin 4, signInt (xor (σ (a i)) (v (a i)))) = 0 →
      (∑ j ∈ B, signInt (xor (τ j) (v j))) = 0 →
      canonicalCircuitPair (pairCoefficients a B σ τ)
        (fun l => xor (μ l) (v (e l))) := by
  let A := selectedSet a
  let T := B \ A
  have hT : T.card ≤ 4 := (card_le_card sdiff_subset).trans_eq hB
  have hdisj (i : Fin 4) : a i ∉ T := by
    intro hi
    exact (mem_sdiff.mp hi).2 (mem_selectedSet a i)
  obtain ⟨e, hefirst, henew⟩ := exists_eight_extension hm a T hT hdisj
  let μ : Fin 8 → Bool := fun l => if e l ∈ A then σ (e l) else τ (e l)
  have hμfirst (i : Fin 4) : μ (firstFour i) = σ (a i) := by
    simp only [μ, hefirst]
    exact ite_eq_left (mem_selectedSet a i)
  have hμnew (j : Fin T.card) : μ ⟨4 + j.val, by omega⟩ = τ (subsetEmbedding T j) := by
    have hn : subsetEmbedding T j ∉ A := (mem_sdiff.mp (subsetEmbedding_mem T j)).2
    simp only [μ, henew, ite_eq_right hn]
  refine ⟨e, μ, ?_⟩
  intro v hfirst hsecond
  have hleft :
      (∑ i : Fin 4, ((pairCoefficients a B σ τ i).val - 1 : ℤ) *
        signInt (xor (μ (firstFour i)) (v (e (firstFour i))))) =
      ∑ j ∈ A ∩ B, signInt (xor (τ j) (v j)) := by
    calc (∑ i : Fin 4, ((pairCoefficients a B σ τ i).val - 1 : ℤ) *
          signInt (xor (μ (firstFour i)) (v (e (firstFour i)))))
        = ∑ i : Fin 4, if a i ∈ B then signInt (xor (τ (a i)) (v (a i))) else 0 := by
            apply sum_congr rfl
            intro i _
            rw [hμfirst, hefirst]
            exact pairCoefficient_term a B σ τ v i
      _ = ∑ j ∈ A, if j ∈ B then signInt (xor (τ j) (v j)) else 0 :=
            sum_selectedSet a (fun j => if j ∈ B then signInt (xor (τ j) (v j)) else 0)
      _ = ∑ j ∈ A ∩ B, signInt (xor (τ j) (v j)) := by
            rw [← sum_filter, filter_mem_eq_inter]
  have hright :
      (∑ j : Fin 4, if j.val < T.card then
        signInt (xor (μ (lastFour j)) (v (e (lastFour j)))) else 0) =
      ∑ j ∈ T, signInt (xor (τ j) (v j)) := by
    rw [sum_filter_fin_lt hT]
    calc (∑ j : Fin T.card,
        signInt (xor (μ (lastFour (Fin.castLE hT j))) (v (e (lastFour (Fin.castLE hT j))))))
        = ∑ j : Fin T.card, signInt (xor (τ (subsetEmbedding T j)) (v (subsetEmbedding T j))) := by
            apply sum_congr rfl
            intro j _
            change signInt (xor (μ ⟨4 + j.val, by omega⟩) (v (e ⟨4 + j.val, by omega⟩))) = _
            rw [hμnew, henew]
      _ = ∑ j ∈ T, signInt (xor (τ j) (v j)) :=
            sum_subsetEmbedding_int T (fun j => signInt (xor (τ j) (v j)))
  constructor
  · change (∑ i : Fin 4, signInt (xor (μ (firstFour i)) (v (e (firstFour i))))) = 0
    simpa only [hμfirst, hefirst] using hfirst
  · change (∑ i : Fin 4, ((pairCoefficients a B σ τ i).val - 1 : ℤ) *
        signInt (xor (μ (firstFour i)) (v (e (firstFour i))))) +
      (∑ j : Fin 4, if j.val < ((univ : Finset (Fin 4)).filter
          (fun i => pairCoefficients a B σ τ i = 1)).card then
        signInt (xor (μ (lastFour j)) (v (e (lastFour j)))) else 0) = 0
    rw [pairCoefficient_zeros a B hB σ τ, hleft, hright]
    have hsum := sum_inter_add_sum_sdiff B A (fun j => signInt (xor (τ j) (v j)))
    rw [inter_comm B A] at hsum
    exact hsum.trans hsecond

end

end FiniteMath.NearFair.Analytic
