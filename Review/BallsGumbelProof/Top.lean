module

public import Review.BallsGumbelProof.Moments
public import Mathlib.Data.Multiset.Sort

@[expose] public section

/-! # The two largest values -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat

section
variable {ι : Type} [Fintype ι]

/-- The j-th largest value, starting at 0, with multiplicity. -/
def top (m : Multiset ℝ) (j : ℕ) : ℝ := (m.sort (· ≥ ·)).getD j 0

lemma top_split {Z : ι → ℝ} (c : 2 ≤ Fintype.card ι) :
    ∃ K : ι, top (univ.val.map Z) 0 = Z K ∧ (∀ I, Z I ≤ Z K) ∧ (∃ J, J ≠ K ∧ top (univ.val.map Z) 1 = Z J) ∧
      ∀ J, J ≠ K → Z J ≤ top (univ.val.map Z) 1 := by
  set m := univ.val.map Z with hm
  have e : ((m.sort (· ≥ ·) : List ℝ) : Multiset ℝ) = m := Multiset.sort_eq _ _
  have so := Multiset.pairwise_sort m (· ≥ ·)
  have len : (m.sort (· ≥ ·)).length = Fintype.card ι := by rw [Multiset.length_sort, hm, Multiset.card_map]; rfl
  unfold top
  revert e so len
  generalize m.sort (· ≥ ·) = l
  intro e so len
  match l, e, so, len with
  | [], _, _, len => simp at len; omega
  | [_], _, _, len => simp at len; omega
  | a :: b :: r, e, so, _ =>
    have am : a ∈ m := by rw [← e]; simp
    obtain ⟨K, _, hK⟩ := Multiset.mem_map.1 am
    have sp : m = Z K ::ₘ (univ.erase K).val.map Z := by
      rw [hm, ← Multiset.map_cons Z K, erase_val, Multiset.cons_erase (mem_univ_val K)]
    have rest : ((b :: r : List ℝ) : Multiset ℝ) = (univ.erase K).val.map Z := by
      rw [sp, ← Multiset.cons_coe, hK] at e
      exact (Multiset.cons_inj_right _).1 e
    rw [List.pairwise_cons, List.pairwise_cons] at so
    have low : ∀ J, J ≠ K → Z J ≤ b := fun J hJ => by
      have : Z J ∈ ((b :: r : List ℝ) : Multiset ℝ) := by
        rw [rest]; exact Multiset.mem_map_of_mem _ (mem_erase.2 ⟨hJ, mem_univ _⟩)
      rcases List.mem_cons.1 (Multiset.mem_coe.1 this) with q | q
      · exact q.le
      · exact so.2.1 _ q
    have ab : b ≤ a := so.1 b (by simp)
    refine ⟨K, by simpa using hK.symm, fun I => ?_, ?_, by simpa using low⟩
    · by_cases q : I = K
      · rw [q]
      · exact (low I q).trans (ab.trans hK.ge)
    · have : b ∈ (univ.erase K).val.map Z := by rw [← rest]; simp
      obtain ⟨J, j1, j2⟩ := Multiset.mem_map.1 this
      exact ⟨J, (mem_erase.1 j1).1, by simpa using j2.symm⟩

lemma top_zero {Z : ι → ℝ} (c : 2 ≤ Fintype.card ι) (t : ℝ) : top (univ.val.map Z) 0 ≤ t ↔ ∀ I, Z I ≤ t := by
  obtain ⟨K, a, b, _⟩ := top_split (Z := Z) c
  rw [a]; exact ⟨fun q I => (b I).trans q, fun q => q K⟩

lemma top_le {Z : ι → ℝ} (c : 2 ≤ Fintype.card ι) : top (univ.val.map Z) 1 ≤ top (univ.val.map Z) 0 := by
  obtain ⟨K, a, b, ⟨J, _, d⟩, _⟩ := top_split (Z := Z) c
  rw [a, d]; exact b J

lemma top_two {Z : ι → ℝ} (c : 2 ≤ Fintype.card ι) {s t : ℝ} (hst : t ≤ s) :
    s < top (univ.val.map Z) 0 ∧ top (univ.val.map Z) 1 ≤ t ↔ ∃ I, s < Z I ∧ ∀ J, J ≠ I → Z J ≤ t := by
  obtain ⟨K, a, b, ⟨J, j, d⟩, e⟩ := top_split (Z := Z) c
  rw [a]
  constructor
  · rintro ⟨u, v⟩; exact ⟨K, u, fun J hJ => (e J hJ).trans v⟩
  · rintro ⟨I, u, v⟩
    have : K = I := by
      by_contra q; linarith [v K q, b I]
    subst this
    exact ⟨u, d ▸ v J j⟩
end

/-- A cyclic table. -/
lemma tables_nonempty {n d : ℕ} (h : d ≤ n) : (BallsStrip.tables n d).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · obtain rfl : d = 0 := by omega
    exact ⟨fun i => i.elim0, mem_filter.2 ⟨mem_univ _, fun i => i.elim0, fun i => i.elim0⟩⟩
  haveI : NeZero n := ⟨n0.ne'⟩
  have c : #{j : Fin n | j.val < d} = d := by
    have : ({j : Fin n | j.val < d} : Finset (Fin n)) = (univ : Finset (Fin d)).map (Fin.castLEEmb h) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun q => ⟨⟨j, q⟩, rfl⟩, fun ⟨i, q⟩ => q ▸ i.2⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have r : ∀ i : Fin n, #{j : Fin n | (i + j).val < d} = d := fun i => by
    refine Eq.trans ?_ c
    refine card_bij' (fun j _ => i + j) (fun j _ => -i + j) ?_ ?_ ?_ ?_ <;> intro j hj <;> simp_all
  refine ⟨fun i j => decide ((i + j).val < d), mem_filter.2 ⟨mem_univ _, fun i => ?_, fun j => ?_⟩⟩
  · simpa using r i
  · simpa [add_comm] using r j

variable {sides : Finset Bool} {h : ℕ} {f : ℕ → ℝ} {η : ℝ}

lemma card_two (h0 : 0 < h) (hs : sides.Nonempty) : ∀ᶠ a in reg η, 2 ≤ Fintype.card (Idx sides h a.1) := by
  filter_upwards [(reg_fst (η := η)).eventually ((number_top (h := h) h0 hs).eventually_ge_atTop 2)] with a ha
  rw [card_idx]; exact_mod_cast ha

def tops (sides : Finset Bool) (h : ℕ) (f : ℕ → ℝ) (j : ℕ) (a : ℕ × ℕ) (X : BallsStrip.Table a.1) : ℝ :=
  top (univ.val.map fun I => value sides h f a I X) j

theorem gumbel_one (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (t : ℝ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => tops sides h f 0 a X ≤ t) (reg η) (𝓝 (G t)) := by
  refine (void h0 hs hη hf t).congr' ?_
  filter_upwards [card_two h0 hs] with a c
  congr 1; funext X; exact propext (top_zero c t).symm

theorem gumbel_two (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => y < tops sides h f 0 a X - tops sides h f 1 a X) (reg η) (𝓝 (Real.exp (-y))) := by
  refine gap_limit (z1 := tops sides h f 0) (z2 := tops sides h f 1) ?_ ?_ (gumbel_one h0 hs hη hf) (fun s t hst => ?_) hy
  · filter_upwards [card_two h0 hs] with a c X using top_le c
  · exact reg_iff.2 ⟨0, fun n d _ _ _ q => q⟩
  · refine (single h0 hs hη hf hst).congr' ?_
    filter_upwards [card_two h0 hs] with a c
    congr 1; funext X; exact propext (top_two c hst).symm

end BallsGumbel
