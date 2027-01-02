module

public import Review.BallsStripProof.Cross
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # A few lines of a random table -/

noncomputable section
namespace BallsStrip
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

abbrev Segments {n : ℕ} (I J : Finset (Fin n)) :=
  (I → {j // j ∉ J} → Bool) × ({i // i ∉ I} → J → Bool)

def corner {n : ℕ} (I J : Finset (Fin n)) (X : Table n) : I → J → Bool := fun i j => X i j

def segments {n : ℕ} (I J : Finset (Fin n)) (X : Table n) : Segments I J :=
  (fun i j => X i j, fun i j => X i j)

def fillings {n : ℕ} (d : ℕ) {I J : Finset (Fin n)} (z : I → J → Bool) : Finset (Segments I J) :=
  univ.filter fun s => (∀ i, #{j | z i j = true} + #{j | s.1 i j = true} = d) ∧
    ∀ j, #{i | z i j = true} + #{i | s.2 i j = true} = d

def independent {n : ℕ} (d : ℕ) {I J : Finset (Fin n)} (z : I → J → Bool) (A : Segments I J → Prop) : ℝ :=
  (#{s ∈ fillings d z | A s} : ℝ) / #(fillings d z)

def conditional {n : ℕ} (d : ℕ) {I J : Finset (Fin n)} (z : I → J → Bool) (A : Segments I J → Prop) : ℝ :=
  (#{X ∈ tables n d | corner I J X = z ∧ A (segments I J X)} : ℝ) / #{X ∈ tables n d | corner I J X = z}

/-! ## Gluing -/

section glue
variable {n d : ℕ} {I J : Finset (Fin n)}

def glue (z : I → J → Bool) (s : Segments I J) (Y : {i // i ∉ I} → {j // j ∉ J} → Bool) : Table n :=
  fun i j => if hi : i ∈ I then (if hj : j ∈ J then z ⟨i, hi⟩ ⟨j, hj⟩ else s.1 ⟨i, hi⟩ ⟨j, hj⟩)
    else (if hj : j ∈ J then s.2 ⟨i, hi⟩ ⟨j, hj⟩ else Y ⟨i, hi⟩ ⟨j, hj⟩)

def rest (I J : Finset (Fin n)) (X : Table n) : {i // i ∉ I} → {j // j ∉ J} → Bool := fun i j => X i j

lemma glue_eq (X : Table n) : glue (corner I J X) (segments I J X) (rest I J X) = X := by
  funext i j; unfold glue corner segments rest; split_ifs <;> rfl

lemma corner_glue (z : I → J → Bool) (s : Segments I J) (Y : {i // i ∉ I} → {j // j ∉ J} → Bool) :
    corner I J (glue z s Y) = z := by
  funext i j; simp [glue, corner]

lemma segments_glue (z : I → J → Bool) (s : Segments I J) (Y : {i // i ∉ I} → {j // j ∉ J} → Bool) :
    segments I J (glue z s Y) = s := by
  refine Prod.ext ?_ ?_
  · funext i j; simp [glue, segments, j.2]
  · funext i j; simp [glue, segments, i.2]

lemma rest_glue (z : I → J → Bool) (s : Segments I J) (Y : {i // i ∉ I} → {j // j ∉ J} → Bool) :
    rest I J (glue z s Y) = Y := by
  funext i j; simp [glue, rest, i.2, j.2]

lemma sum_split (J : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ j, f j = ∑ j : J, f j + ∑ j : {j // j ∉ J}, f j := by
  rw [Finset.sum_coe_sort J f, ← Finset.sum_add_sum_compl J f]
  congr 1
  exact Finset.sum_subtype _ (by simp) f

def turn (s : Segments I J) : ({j // j ∉ J} → I → Bool) × ({i // i ∉ I} → J → Bool) :=
  (fun j i => s.1 i j, s.2)

lemma mem_fillings {z : I → J → Bool} {s : Segments I J} : s ∈ fillings d z ↔
    (∀ i, ∑ j, (z i j).toNat + ∑ j, (s.1 i j).toNat = d) ∧
      ∀ j, ∑ i, (z i j).toNat + ∑ i, (s.2 i j).toNat = d := by
  simp only [fillings, mem_filter, mem_univ, true_and, ← ones_eq]

lemma regular_glue {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (hd : m ≤ d) {z : I → J → Bool}
    {s : Segments I J} {Y : {i // i ∉ I} → {j // j ∉ J} → Bool} :
    Regular (glue z s Y) d ↔ s ∈ fillings d z ∧ Y ∈ tab (left d (turn s).2) (left d (turn s).1) := by
  have cI : Fintype.card I ≤ m := by rw [Fintype.card_coe]; exact hI
  have cJ : Fintype.card J ≤ m := by rw [Fintype.card_coe]; exact hJ
  rw [mem_fillings, mem_tab]
  unfold Regular
  simp only [← ones_eq]
  have r1 : ∀ i : I, ∑ j, (glue z s Y i j).toNat = ∑ j, (z i j).toNat + ∑ j, (s.1 i j).toNat := by
    intro i; rw [sum_split J]
    congr 1
    · refine sum_congr rfl fun j _ => ?_; simp [glue]
    · refine sum_congr rfl fun j _ => ?_; simp [glue, j.2]
  have r2 : ∀ i : {i // i ∉ I}, ∑ j, (glue z s Y i j).toNat = ∑ j, (s.2 i j).toNat + ∑ j, (Y i j).toNat := by
    intro i; rw [sum_split J]
    congr 1
    · refine sum_congr rfl fun j _ => ?_; simp [glue, i.2]
    · refine sum_congr rfl fun j _ => ?_; simp [glue, i.2, j.2]
  have c1 : ∀ j : J, ∑ i, (glue z s Y i j).toNat = ∑ i, (z i j).toNat + ∑ i, (s.2 i j).toNat := by
    intro i; rw [sum_split I]
    congr 1
    · refine sum_congr rfl fun j _ => ?_; simp [glue]
    · refine sum_congr rfl fun j _ => ?_; simp [glue, j.2]
  have c2 : ∀ j : {j // j ∉ J}, ∑ i, (glue z s Y i j).toNat = ∑ i, (s.1 i j).toNat + ∑ i, (Y i j).toNat := by
    intro i; rw [sum_split I]
    congr 1
    · refine sum_congr rfl fun j _ => ?_; simp [glue, i.2]
    · refine sum_congr rfl fun j _ => ?_; simp [glue, i.2, j.2]
  have b1 : ∀ i : {i // i ∉ I}, ∑ j, (s.2 i j).toNat ≤ d := fun i => (sum_le _ cJ).trans hd
  have b2 : ∀ j : {j // j ∉ J}, ∑ i, (s.1 i j).toNat ≤ d := fun j => (sum_le (fun i => s.1 i j) cI).trans hd
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => (r1 i).symm.trans (h1 i), fun j => (c1 j).symm.trans (h2 j)⟩, fun i => ?_, fun j => ?_⟩
    · have := (r2 i).symm.trans (h1 i)
      simp only [left, turn]; omega
    · have := (c2 j).symm.trans (h2 j)
      simp only [left, turn]; omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor
    · intro i
      by_cases hi : i ∈ I
      · exact (r1 ⟨i, hi⟩).trans (h1 _)
      · have a := r2 ⟨i, hi⟩
        have b := h3 ⟨i, hi⟩
        have c := b1 ⟨i, hi⟩
        simp only [left, turn] at b
        rw [a, b]; omega
    · intro i
      by_cases hi : i ∈ J
      · exact (c1 ⟨i, hi⟩).trans (h2 _)
      · have a := c2 ⟨i, hi⟩
        have b := h4 ⟨i, hi⟩
        have c := b2 ⟨i, hi⟩
        simp only [left, turn] at b
        rw [a, b]; omega

lemma count {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (hd : m ≤ d) (z : I → J → Bool)
    (A : Segments I J → Prop) :
    #{X ∈ tables n d | corner I J X = z ∧ A (segments I J X)} =
      ∑ s ∈ fillings d z with A s, num d (turn s) := by
  rw [card_eq_sum_card_fiberwise (f := segments I J) (t := {s ∈ fillings d z | A s})]
  · refine sum_congr rfl fun s hs => ?_
    obtain ⟨hs, hA⟩ := mem_filter.1 hs
    unfold num
    refine card_nbij' (rest I J) (glue z s) ?_ ?_ ?_ ?_
    · intro X hX
      simp only [coe_filter, mem_filter, Set.mem_setOf_eq, tables, mem_univ, true_and] at hX
      obtain ⟨⟨h1, h2, -⟩, h4⟩ := hX
      rw [← glue_eq (I := I) (J := J) X, h2, h4] at h1
      exact mem_coe.2 ((regular_glue hI hJ hd).1 h1).2
    · intro Y hY
      simp only [coe_filter, mem_filter, Set.mem_setOf_eq, tables, mem_univ, true_and]
      rw [corner_glue, segments_glue]
      exact ⟨⟨(regular_glue hI hJ hd).2 ⟨hs, hY⟩, rfl, hA⟩, rfl⟩
    · intro X hX
      simp only [coe_filter, mem_filter, Set.mem_setOf_eq, tables, mem_univ, true_and] at hX
      obtain ⟨⟨h1, h2, -⟩, h4⟩ := hX
      rw [← h2, ← h4]; exact glue_eq X
    · intro Y _; exact rest_glue z s Y
  · intro X hX
    simp only [coe_filter, mem_filter, Set.mem_setOf_eq, tables, mem_univ, true_and] at hX ⊢
    obtain ⟨h1, h2, h3⟩ := hX
    rw [← glue_eq (I := I) (J := J) X, h2] at h1
    exact ⟨((regular_glue hI hJ hd).1 h1).1, h3⟩

lemma turn_mem {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (hd : m ≤ d) {z : I → J → Bool} {s : Segments I J} :
    turn s ∈ fill {i // i ∉ I} {j // j ∉ J} d z ↔ s ∈ fillings d z := by
  have cI : Fintype.card I ≤ m := by rw [Fintype.card_coe]; exact hI
  have cJ : Fintype.card J ≤ m := by rw [Fintype.card_coe]; exact hJ
  rw [mem_fillings]
  simp only [fill, mem_product, lined, mem_filter, mem_univ, true_and, turn]
  have b1 : ∀ i, ∑ j, (z i j).toNat ≤ d := fun i => (sum_le _ cJ).trans hd
  have b2 : ∀ j, ∑ i, (z i j).toNat ≤ d := fun j => (sum_le (fun i => z i j) cI).trans hd
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · have := b1 i; omega
  · have := b2 j; omega

lemma fillings_card {m : ℕ} (hI : #I ≤ m) (hJ : #J ≤ m) (hd : m ≤ d) (z : I → J → Bool)
    (P : ({j // j ∉ J} → I → Bool) × ({i // i ∉ I} → J → Bool) → Prop) :
    #{s ∈ fillings d z | P (turn s)} = #{t ∈ fill {i // i ∉ I} {j // j ∉ J} d z | P t} := by
  refine card_nbij' turn (fun t => (fun i j => t.1 j i, t.2)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hs)
    exact mem_coe.2 (mem_filter.2 ⟨(turn_mem hI hJ hd).2 h1, h2⟩)
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    exact mem_coe.2 (mem_filter.2 ⟨(turn_mem hI hJ hd).1 h1, h2⟩)
  · intro _ _; rfl
  · intro _ _; rfl

end glue

/-! ## The estimates -/

section estimates
variable {n d m : ℕ} {I J : Finset (Fin n)} {g : ℝ}

lemma dense (hI : #I ≤ m) (hJ : #J ≤ m) (g0 : 0 < g) (g1 : g ≤ 1) (h0 : 384 * ((m : ℝ) + 1) ≤ g ^ 2 * n)
    (d1 : g * n + m ≤ d) (d2 : g * n + m + d ≤ n) :
    Dense I J {i // i ∉ I} {j // j ∉ J} n d m g := by
  have h : ∀ I : Finset (Fin n), Fintype.card I + Fintype.card {i // i ∉ I} = n := by
    intro I
    have := Fintype.card_subtype_compl (fun i => i ∈ I)
    rw [this, Fintype.card_fin]
    have : Fintype.card {i // i ∈ I} ≤ n := by simpa using Fintype.card_subtype_le (fun i => i ∈ I)
    omega
  exact ⟨by rw [Fintype.card_coe]; exact hI, by rw [Fintype.card_coe]; exact hJ, h I, h J, g0, g1, h0, d1, d2⟩

lemma ratio_eq (H : Dense I J {i // i ∉ I} {j // j ∉ J} n d m g) (hI : #I ≤ m) (hJ : #J ≤ m)
    (z : I → J → Bool) (A : Segments I J → Prop) :
    conditional d z A = (∑ s ∈ fillings d z with A s, (num d (turn s) : ℝ)) /
      ∑ s ∈ fillings d z, (num d (turn s) : ℝ) := by
  unfold conditional
  rw [count hI hJ H.md]
  have := count (d := d) hI hJ H.md z (fun _ => True)
  simp only [and_true, filter_true] at this
  rw [this]; push_cast; rfl

lemma total_pos (H : Dense I J {i // i ∉ I} {j // j ∉ J} n d m g) (hI : #I ≤ m) (hJ : #J ≤ m)
    {z : I → J → Bool} (hz : ∃ X ∈ tables n d, corner I J X = z) :
    0 < ∑ s ∈ fillings d z, (num d (turn s) : ℝ) := by
  have := count (d := d) hI hJ H.md z (fun _ => True)
  simp only [and_true, filter_true] at this
  obtain ⟨X, h1, h2⟩ := hz
  have p : 0 < #{X ∈ tables n d | corner I J X = z} := card_pos.2 ⟨X, mem_filter.2 ⟨h1, h2⟩⟩
  rw [this] at p
  exact_mod_cast p

theorem wide (H : Dense I J {i // i ∉ I} {j // j ∉ J} n d m g) (hI : #I ≤ m) (hJ : #J ≤ m)
    {z : I → J → Bool} (hz : ∃ X ∈ tables n d, corner I J X = z) (A : Segments I J → Prop) :
    Real.exp (-(1536 * m ^ 2 / g ^ 2)) * independent d z A ≤ conditional d z A ∧
      Real.exp (-(1536 * m ^ 2 / g ^ 2)) * conditional d z A ≤ independent d z A := by
  rw [ratio_eq H hI hJ]
  exact law_bounds (fillings d z) (fun s => (num d (turn s) : ℝ)) A (fun s hs s' hs' =>
    H.all ((turn_mem hI hJ H.md).2 hs) ((turn_mem hI hJ H.md).2 hs')) (total_pos H hI hJ hz)

theorem close (H : Dense I J {i // i ∉ I} {j // j ∉ J} n d m g) (hI : #I ≤ m) (hJ : #J ≤ m)
    {z : I → J → Bool} (hz : ∃ X ∈ tables n d, corner I J X = z) (A : Segments I J → Prop)
    {l ε β : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ n)
    (he : ε = 4 * m * (m + 1) * l * (192 * ((m : ℝ) + 1) / (g ^ 2 * n))) (e1 : ε ≤ 1 / 2)
    (hb : β = 4 * (m + 1) * ((n : ℝ) + 1) ^ m * Real.exp (-(l ^ 2 / (4 * n)))) (b1 : β ≤ 1 / 2) :
    |conditional d z A - independent d z A| ≤
      2 * ε * independent d z A + (4 + 1 / Real.exp (-(1536 * m ^ 2 / g ^ 2))) * β := by
  rw [ratio_eq H hI hJ]
  obtain ⟨q1, q2, hq⟩ := H.bad z
  have bad := hq l l0 l1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have s0 := H.small0
  refine law_near (fillings d z) (fun s => (num d (turn s) : ℝ)) A (fun s => Nat.cast_nonneg _)
    (Real.exp_pos _) (by rw [he]; positivity) e1 (by rw [hb]; positivity) b1 (fun s hs s' hs' =>
    H.all ((turn_mem hI hJ H.md).2 hs) ((turn_mem hI hJ H.md).2 hs')) (total_pos H hI hJ hz)
    (fun s => ¬ Off q1 m l (turn s).1 ∧ ¬ Off q2 m l (turn s).2) ?_ ?_
  · intro s hs h s' hs' h'
    have on : ∀ {K L : Type} [Fintype K] [Fintype L] {q : ℕ → ℝ} {y : K → L → Bool}, ¬ Off q m l y →
        ∀ v ∈ range (m + 1), |(hist y v : ℝ) - q v| ≤ l := by
      intro K L _ _ q y h v hv
      by_contra hc
      exact h ⟨v, hv, not_le.1 hc⟩
    rw [he]
    exact H.near ((turn_mem hI hJ H.md).2 hs) ((turn_mem hI hJ H.md).2 hs') (on h.1) (on h'.1) (on h.2) (on h'.2)
  · have h1 := fillings_card hI hJ H.md z (fun t => ¬ (¬ Off q1 m l t.1 ∧ ¬ Off q2 m l t.2))
    have h2 := fillings_card hI hJ H.md z (fun _ => True)
    simp only [filter_true] at h2
    rw [hb, h2]
    refine le_trans (le_of_eq ?_) bad
    refine congrArg Nat.cast (Eq.trans ?_ (h1.trans ?_)) <;> congr

lemma unit_bounds (z : I → J → Bool) (A : Segments I J → Prop) :
    |conditional d z A - independent d z A| ≤ 1 := by
  have h1 : ∀ a b : ℕ, a ≤ b → 0 ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ 1 := fun a b h =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  have a1 := h1 #{s ∈ fillings d z | A s} #(fillings d z) (card_le_card (filter_subset _ _))
  have a2 := h1 #{X ∈ tables n d | corner I J X = z ∧ A (segments I J X)} #{X ∈ tables n d | corner I J X = z}
    (card_le_card fun X hX => by
      obtain ⟨h1, h2, _⟩ := mem_filter.1 hX; exact mem_filter.2 ⟨h1, h2⟩)
  unfold conditional independent
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma independent_nonneg (z : I → J → Bool) (A : Segments I J → Prop) : 0 ≤ independent d z A := by
  unfold independent; positivity

end estimates

/-- When the hypotheses of the estimates hold. -/
lemma cutoff {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n d m : ℕ, n₀ ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → m ≤ κ * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
      Dense I J {i // i ∉ I} {j // j ∉ J} n d m (η / 2) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3072 / η ^ 2)
  refine ⟨η ^ 2 / 3072, by positivity, N + 1, by omega, fun n d m hn h1 h2 hm I J hI hJ => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have e1 : η ≤ 1 := by
    by_contra hh
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have h3 : 3072 ≤ n * η ^ 2 := by
    have := hN.trans hNn
    rwa [div_le_iff₀ (by positivity)] at this
  have h4 : η ^ 2 * n ≤ η * n := by gcongr; nlinarith
  refine dense hI hJ (by positivity) (by linarith) ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · nlinarith

theorem many {η : ℝ} (hη : 0 < η) : ∃ C κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n d m : ℕ, n₀ ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → m ≤ κ * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
      ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
        Real.exp (-(C * m ^ 2)) * independent d z A ≤ conditional d z A ∧
          conditional d z A ≤ Real.exp (C * m ^ 2) * independent d z A := by
  obtain ⟨κ, k0, n₀, -, h⟩ := cutoff hη
  refine ⟨1536 / (η / 2) ^ 2, κ, k0, n₀, fun n d m hn h1 h2 hm I J hI hJ z hz A => ?_⟩
  have := wide (h n d m hn h1 h2 hm I J hI hJ) hI hJ hz A
  have e : 1536 * (m : ℝ) ^ 2 / (η / 2) ^ 2 = 1536 / (η / 2) ^ 2 * m ^ 2 := by ring
  rw [e] at this
  refine ⟨this.1, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left this.2 (Real.exp_pos (1536 / (η / 2) ^ 2 * m ^ 2)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3

theorem bounded {η : ℝ} (hη : 0 < η) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
      ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
        C⁻¹ * independent d z A ≤ conditional d z A ∧ conditional d z A ≤ C * independent d z A := by
  obtain ⟨C, κ, k0, n₀, h⟩ := many hη
  obtain ⟨N, hN⟩ := exists_nat_ge (m / κ)
  refine ⟨Real.exp (C * m ^ 2), Real.exp_pos _, max n₀ N, fun n d hn h1 h2 I J hI hJ z hz A => ?_⟩
  rw [← Real.exp_neg]
  refine h n d m (le_of_max_le_left hn) h1 h2 ?_ I J hI hJ z hz A
  have : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have := hN.trans this
  rwa [div_le_iff₀ k0, mul_comm] at this

lemma decay (m D : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ((n : ℝ) + 1) ^ m * Real.exp (-(Real.sqrt n / 4)) ≤ K / n ^ D := by
  set j := m + D with hj
  refine ⟨2 ^ m * ((2 * j).factorial * 16 ^ j), by positivity, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have h1 := Real.pow_div_factorial_le_exp (Real.sqrt n / 4) (by positivity) (2 * j)
  have h2 : (Real.sqrt n / 4) ^ (2 * j) = n ^ j / 16 ^ j := by
    rw [pow_mul, div_pow, Real.sq_sqrt n0.le, div_pow]; norm_num
  rw [h2] at h1
  have h3 : Real.exp (-(Real.sqrt n / 4)) ≤ (2 * j).factorial * 16 ^ j / n ^ j := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h1).trans (le_of_eq ?_)
    field_simp
  calc _ ≤ (2 * (n : ℝ)) ^ m * ((2 * j).factorial * 16 ^ j / n ^ j) := by
        gcongr; linarith
    _ = _ := by rw [hj, mul_pow, pow_add (n : ℝ)]; field_simp

theorem relative {η : ℝ} (hη : 0 < η) (m : ℕ) : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ D : ℕ, ∃ K : ℝ, ∀ n d : ℕ, 1 ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
      ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
        |conditional d z A - independent d z A| ≤ ε n * independent d z A + K / n ^ D := by
  obtain ⟨κ, k0, n₀, hn₀, h⟩ := cutoff hη
  obtain ⟨N, hN⟩ := exists_nat_ge (m / κ)
  set c : ℝ := 4 * m * (m + 1) * (192 * ((m : ℝ) + 1) / (η / 2) ^ 2) with hc
  have c0 : 0 ≤ c := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => c / Real.sqrt (Real.sqrt n)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)) c
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨K1, K10, hK1⟩ := decay m 1
  obtain ⟨N2, hN2⟩ := exists_nat_ge (8 * ((m : ℝ) + 1) * K1)
  set M := max (max n₀ N) (max N1 N2) with hM
  refine ⟨fun n => 2 * (c / Real.sqrt (Real.sqrt n)), by simpa using hlim.const_mul 2, fun D => ?_⟩
  obtain ⟨K2, K20, hK2⟩ := decay m D
  set q := Real.exp (-(1536 * (m : ℝ) ^ 2 / (η / 2) ^ 2))
  have q0 : 0 < q := Real.exp_pos _
  refine ⟨(M : ℝ) ^ D + (4 + 1 / q) * (4 * (m + 1) * K2), fun n d n1 h1 h2 I J hI hJ z hz A => ?_⟩
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  have Q0 := independent_nonneg (d := d) z A
  have K0 : 0 ≤ (4 + 1 / q) * (4 * (m + 1) * K2) := by positivity
  have M0 : (0 : ℝ) ≤ (M : ℝ) ^ D := by positivity
  by_cases hn : M ≤ n
  · have a1 : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have a2 : N ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have a3 : N1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have a4 : N2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hm : (m : ℝ) ≤ κ * n := by
      have : (N : ℝ) ≤ n := by exact_mod_cast a2
      have := hN.trans this
      rwa [div_le_iff₀ k0, mul_comm] at this
    have H := h n d m a1 h1 h2 hm I J hI hJ
    set r := Real.sqrt n with hr
    have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 n1'
    have rr : r * r = n := Real.mul_self_sqrt n0.le
    set t := Real.sqrt r with ht
    have t1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 r1
    have tt : t * t = r := Real.mul_self_sqrt (by linarith)
    have t0 : 0 < t := by linarith
    have r0 : 0 < r := by linarith
    have main := close H hI hJ hz A (l := r * t) (ε := c / t)
      (β := 4 * (m + 1) * ((n : ℝ) + 1) ^ m * Real.exp (-(r / 4))) (by positivity)
      (by rw [← rr]; nlinarith) (by rw [hc, ← rr, ← tt]; field_simp)
      (hN1 n a3).le (by
        have : (r * t) ^ 2 / (4 * n) = r / 4 := by rw [← rr, mul_pow, sq t, tt]; field_simp
        rw [this]) (by
        have h5 := hK1 n n1
        rw [pow_one] at h5
        have h6 : (N2 : ℝ) ≤ n := by exact_mod_cast a4
        have h7 : 4 * ((m : ℝ) + 1) * (K1 / n) ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ n0]; linarith [hN2.trans h6]
        refine le_trans ?_ h7
        rw [mul_assoc]; gcongr)
    refine main.trans ?_
    have h8 : 4 * ((m : ℝ) + 1) * ((n : ℝ) + 1) ^ m * Real.exp (-(r / 4)) ≤ 4 * (m + 1) * K2 / n ^ D := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hK2 n n1) (by positivity)
    have h9 : (4 + 1 / q) * (4 * ((m : ℝ) + 1) * ((n : ℝ) + 1) ^ m * Real.exp (-(r / 4))) ≤
        ((M : ℝ) ^ D + (4 + 1 / q) * (4 * (m + 1) * K2)) / n ^ D := by
      calc _ ≤ (4 + 1 / q) * (4 * (m + 1) * K2 / n ^ D) := by gcongr
        _ = (4 + 1 / q) * (4 * (m + 1) * K2) / n ^ D := by ring
        _ ≤ _ := by gcongr; linarith
    linarith
  · refine (unit_bounds z A).trans ?_
    have h5 : (n : ℝ) ≤ M := by exact_mod_cast (not_le.1 hn).le
    have h6 : 1 ≤ ((M : ℝ) ^ D + (4 + 1 / q) * (4 * (m + 1) * K2)) / n ^ D := by
      rw [one_le_div (by positivity)]
      have : (n : ℝ) ^ D ≤ M ^ D := by gcongr
      linarith
    have h7 : 0 ≤ 2 * (c / Real.sqrt (Real.sqrt n)) * independent d z A := by positivity
    linarith

end BallsStrip
