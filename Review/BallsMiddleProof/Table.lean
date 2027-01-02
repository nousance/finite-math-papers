module

public import Review.BallsMiddleProof.Heavy

@[expose] public section

/-! # Conflicts of a regular table with signed lists of lines -/

noncomputable section
namespace BallsMid
open Finset BallsMove BallsSw
open scoped Classical

/-- A greedy matching. -/
lemma greedy {γ : Type} (Ed : Finset (γ × γ)) {c : ℝ} (h1 : ∀ v, (#{m ∈ Ed | m.1 = v} : ℝ) ≤ c)
    (h2 : ∀ v, (#{m ∈ Ed | m.2 = v} : ℝ) ≤ c) : ∃ M ⊆ Ed, Set.InjOn Prod.fst (M : Set (γ × γ)) ∧
      Set.InjOn Prod.snd (M : Set (γ × γ)) ∧ (#Ed : ℝ) ≤ 2 * c * #M := by
  obtain ⟨M, hM, hmax⟩ := exists_max_image (Ed.powerset.filter fun M : Finset (γ × γ) =>
    Set.InjOn Prod.fst (M : Set (γ × γ)) ∧ Set.InjOn Prod.snd (M : Set (γ × γ))) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hM hmax
  refine ⟨M, hM.1, hM.2.1, hM.2.2, ?_⟩
  have cov : Ed ⊆ M.biUnion fun m => {m' ∈ Ed | m'.1 = m.1} ∪ {m' ∈ Ed | m'.2 = m.2} := by
    intro x hx
    simp only [mem_biUnion, mem_union, mem_filter, hx, true_and]
    by_contra hn
    push Not at hn
    have nx : x ∉ M := fun h => (hn x h).1 rfl
    have := hmax (insert x M) ⟨insert_subset hx hM.1, by
      rw [coe_insert, Set.injOn_insert (by exact_mod_cast nx)]
      refine ⟨hM.2.1, ?_⟩
      rintro ⟨m, hm, h⟩; exact (hn m hm).1 h.symm, by
      rw [coe_insert, Set.injOn_insert (by exact_mod_cast nx)]
      refine ⟨hM.2.2, ?_⟩
      rintro ⟨m, hm, h⟩; exact (hn m hm).2 h.symm⟩
    rw [card_insert_of_notMem nx] at this
    omega
  calc (#Ed : ℝ) ≤ ∑ m ∈ M, (#({m' ∈ Ed | m'.1 = m.1} ∪ {m' ∈ Ed | m'.2 = m.2}) : ℝ) := by
        exact_mod_cast (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ m ∈ M, 2 * c := sum_le_sum fun m _ => by
        have : (#({m' ∈ Ed | m'.1 = m.1} ∪ {m' ∈ Ed | m'.2 = m.2}) : ℝ) ≤
          #{m' ∈ Ed | m'.1 = m.1} + #{m' ∈ Ed | m'.2 = m.2} := by exact_mod_cast card_union_le _ _
        linarith [h1 m.1, h2 m.2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

variable {n : ℕ}

/-- Rows are (false, i), columns are (true, j). -/
abbrev V (n : ℕ) := Bool × Fin n

def entry (X : Board (Fin n)) (v w : V n) : Bool := if v.1 = false then X v.2 w.2 else X w.2 v.2

lemma entry_comm (X : Board (Fin n)) {v w : V n} (h : v.1 ≠ w.1) : entry X v w = entry X w v := by
  obtain ⟨_ | _, i⟩ := v <;> obtain ⟨_ | _, j⟩ := w <;> simp [entry] at h ⊢

/-- The table has the wrong bit for the two signs. -/
def Kf (X : Board (Fin n)) (σ : V n → Bool) (v w : V n) : Prop :=
  v.1 ≠ w.1 ∧ entry X v w ≠ xor (σ v) (σ w)

lemma Kf_comm {X : Board (Fin n)} {σ : V n → Bool} {v w : V n} : Kf X σ v w ↔ Kf X σ w v := by
  unfold Kf
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h.symm, ?_⟩ <;>
    rwa [entry_comm X h.symm, Bool.xor_comm]

def side (U : Finset (V n)) (p : Bool) : Finset (V n) := {v ∈ U | v.1 = p}

def B2 (σ : V n → Bool) (S : Finset (V n)) : Prop := ∀ p, Bal σ (side S p)

/-- W(U). -/
def Wf (σ : V n → Bool) (U : Finset (V n)) : ℕ := #(sb σ (side U false)) * #(sb σ (side U true))

/-- The class of side p and sign e. -/
def cl (σ : V n → Bool) (U : Finset (V n)) (p e : Bool) : Finset (V n) := {v ∈ side U p | σ v = e}

lemma side_le (U : Finset (V n)) (p : Bool) : #(side U p) ≤ n := by
  have : side U p ⊆ univ.image fun i : Fin n => (p, i) := by
    rintro ⟨q, i⟩ h; simp only [side, mem_filter] at h; simp [h.2]
  refine (card_le_card this).trans (card_image_le.trans ?_)
  simp

lemma side_card (U : Finset (V n)) : #(side U false) + #(side U true) = #U := by
  rw [← card_filter_add_card_filter_not (s := U) (fun v => v.1 = false)]
  congr 2; ext v; simp [side]

lemma side_insert (U : Finset (V n)) (v : V n) (p : Bool) :
    side (insert v U) p = if v.1 = p then insert v (side U p) else side U p := by
  unfold side; rw [filter_insert]

lemma side_mono {U U' : Finset (V n)} (h : U ⊆ U') (p : Bool) : side U p ⊆ side U' p :=
  filter_subset_filter _ h

lemma cl_mono {σ : V n → Bool} {U U' : Finset (V n)} (h : U ⊆ U') (p e : Bool) :
    cl σ U p e ⊆ cl σ U' p e := filter_subset_filter _ (side_mono h p)

lemma grow (σ : V n → Bool) {L : Finset (V n)} (h : ∀ p e, n ≤ 32 * #(cl σ L p e))
    (J : Finset (V n)) : Wf σ (L ∪ J) ≤ 32 ^ #J * Wf σ L := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert v J hv ih =>
    rw [union_insert, card_insert_of_notMem hv]
    have key : #(sb σ (insert v (side (L ∪ J) v.1))) ≤ 32 * #(sb σ (side (L ∪ J) v.1)) := by
      convert sb_insert σ (P := side (L ∪ J) v.1) (v := v) (fun hn => ?_)
      have a : #(side (insert v (L ∪ J)) v.1) ≤ n := side_le _ _
      rw [side_insert, if_pos rfl, card_insert_of_notMem hn] at a
      refine a.trans ((h v.1 (σ v)).trans (Nat.mul_le_mul_left _ ?_))
      exact card_le_card (cl_mono subset_union_left _ _)
    have : Wf σ (insert v (L ∪ J)) ≤ 32 * Wf σ (L ∪ J) := by
      unfold Wf
      rw [side_insert, side_insert]
      cases hv1 : v.1 <;> rw [hv1] at key <;> simp only [if_true, reduceCtorEq, if_false]
      · calc _ ≤ 32 * #(sb σ (side (L ∪ J) false)) * #(sb σ (side (L ∪ J) true)) :=
              Nat.mul_le_mul_right _ key
          _ = _ := by ring
      · calc _ ≤ #(sb σ (side (L ∪ J) false)) * (32 * #(sb σ (side (L ∪ J) true))) :=
              Nat.mul_le_mul_left _ key
          _ = _ := by ring
    calc _ ≤ 32 * Wf σ (L ∪ J) := this
      _ ≤ 32 * (32 ^ #J * Wf σ L) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma inj_count {F : Finset (Finset (V n))} {A : Finset (Finset (V n) × Finset (V n))}
    (h : ∀ S ∈ F, (side S false, side S true) ∈ A) : #F ≤ #A := by
  refine card_le_card_of_injOn (fun S => (side S false, side S true)) h ?_
  intro S _ T _ hST
  simp only [Prod.mk.injEq] at hST
  have e (S : Finset (V n)) : S = side S false ∪ side S true := by
    ext v; simp only [side, mem_union, mem_filter]; cases v.1 <;> simp
  rw [e S, e T, hST.1, hST.2]

lemma count_le {σ : V n → Bool} {F : Finset (Finset (V n))} {U : Finset (V n)}
    (h : ∀ S ∈ F, S ⊆ U ∧ B2 σ S) : #F ≤ Wf σ U := by
  rw [Wf, ← card_product]
  refine inj_count fun S hS => mem_product.mpr ⟨?_, ?_⟩
  · exact mem_sb.mpr ⟨side_mono (h S hS).1 _, (h S hS).2 _⟩
  · exact mem_sb.mpr ⟨side_mono (h S hS).1 _, (h S hS).2 _⟩

lemma share {σ : V n → Bool} {L U : Finset (V n)} (hLU : L ⊆ U) {p e : Bool}
    (h : n ≤ 32 * #(cl σ L p e)) : (1 / 32 : ℝ) * #(side U p) ≤ #{i ∈ side U p | σ i = e} := by
  have a : #(side U p) ≤ 32 * #{i ∈ side U p | σ i = e} :=
    (side_le U p).trans (h.trans (Nat.mul_le_mul_left _ (card_le_card (cl_mono hLU p e))))
  have : (#(side U p) : ℝ) ≤ 32 * #{i ∈ side U p | σ i = e} := by exact_mod_cast a
  linarith

/-- All conflicts of a matching are avoided. -/
lemma by_matching {X : Board (Fin n)} {σ : V n → Bool} {L U : Finset (V n)} (hLU : L ⊆ U)
    (hL : ∀ p e, n ≤ 32 * #(cl σ L p e)) {F : Finset (Finset (V n))}
    (hF : ∀ S ∈ F, S ⊆ U ∧ B2 σ S ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ Kf X σ v w) (e e' : Bool)
    {M : Finset (V n × V n)} (i1 : Set.InjOn Prod.fst (M : Set (V n × V n)))
    (i2 : Set.InjOn Prod.snd (M : Set (V n × V n)))
    (hM : ∀ m ∈ M, m.1 ∈ side U false ∧ m.2 ∈ side U true ∧ σ m.1 = e ∧ σ m.2 = e')
    (hK : ∀ m ∈ M, Kf X σ m.1 m.2) : (#F : ℝ) ≤ (1 - (1 / 32) ^ 2) ^ #M * Wf σ U := by
  have h := matching (α := 1 / 32) (by norm_num) (by norm_num) σ e e' i1 i2 hM
    (share hLU (hL false _)) (share hLU (hL true _))
  have : ((Wf σ U : ℕ) : ℝ) = #(sb σ (side U false)) * #(sb σ (side U true)) := by
    unfold Wf; push_cast; rfl
  rw [this]
  refine le_trans (Nat.cast_le.mpr (inj_count fun S hS => ?_)) h
  obtain ⟨a, b, c⟩ := hF S hS
  simp only [mem_filter, mem_product, mem_sb]
  exact ⟨⟨⟨side_mono a _, b _⟩, side_mono a _, b _⟩, fun m hm hh =>
    c _ (mem_filter.mp hh.1).1 _ (mem_filter.mp hh.2).1 (hK m hm)⟩

/-- Specified lines of one class are omitted. -/
lemma by_omission {σ : V n → Bool} {L U : Finset (V n)} (hLU : L ⊆ U)
    (hL : ∀ p e, n ≤ 32 * #(cl σ L p e)) {F : Finset (Finset (V n))}
    (hF : ∀ S ∈ F, S ⊆ U ∧ B2 σ S) (p e : Bool) {D : Finset (V n)} (hD : D ⊆ cl σ U p e)
    (hS : ∀ S ∈ F, Disjoint S D) : (#F : ℝ) ≤ (1 - 1 / 32) ^ #D * Wf σ U := by
  have h := omission (α := 1 / 32) (by norm_num) σ (P := side U p) (K := D)
    (hD.trans (filter_subset _ _)) e (fun i hi => (mem_filter.mp (hD hi)).2) (share hLU (hL p _))
  replace h : (#{R ∈ sb σ (side U p) | Disjoint R D} : ℝ) ≤ (1 - 1 / 32) ^ #D * #(sb σ (side U p)) := by
    convert h
  have dj (S) (hS' : S ∈ F) (q : Bool) : Disjoint (side S q) D :=
    (hS S hS').mono_left (filter_subset _ _)
  cases p
  · have : #F ≤ #{R ∈ sb σ (side U false) | Disjoint R D} * #(sb σ (side U true)) := by
      rw [← card_product]
      refine inj_count fun S hS => mem_product.mpr ⟨mem_filter.mpr ⟨?_, dj S hS _⟩, ?_⟩
      · exact mem_sb.mpr ⟨side_mono (hF S hS).1 _, (hF S hS).2 _⟩
      · exact mem_sb.mpr ⟨side_mono (hF S hS).1 _, (hF S hS).2 _⟩
    calc (#F : ℝ) ≤ #{R ∈ sb σ (side U false) | Disjoint R D} * #(sb σ (side U true)) := by
          exact_mod_cast this
      _ ≤ (1 - 1 / 32) ^ #D * #(sb σ (side U false)) * #(sb σ (side U true)) := by gcongr
      _ = _ := by unfold Wf; push_cast; ring
  · have : #F ≤ #(sb σ (side U false)) * #{R ∈ sb σ (side U true) | Disjoint R D} := by
      rw [← card_product]
      refine inj_count fun S hS => mem_product.mpr ⟨?_, mem_filter.mpr ⟨?_, dj S hS _⟩⟩
      · exact mem_sb.mpr ⟨side_mono (hF S hS).1 _, (hF S hS).2 _⟩
      · exact mem_sb.mpr ⟨side_mono (hF S hS).1 _, (hF S hS).2 _⟩
    calc (#F : ℝ) ≤ #(sb σ (side U false)) * #{R ∈ sb σ (side U true) | Disjoint R D} := by
          exact_mod_cast this
      _ ≤ #(sb σ (side U false)) * ((1 - 1 / 32) ^ #D * #(sb σ (side U true))) := by gcongr
      _ = _ := by unfold Wf; push_cast; ring

/-! ## Zeros outside the list -/

lemma line_zeros {X : Board (Fin n)} {d : ℕ} (hX : Regular X d) (hd : d ≤ n) (v : V n) :
    #{w : V n | v.1 ≠ w.1 ∧ entry X v w = false} = n - d := by
  have key (f : Fin n → Bool) (h : #{i | f i = true} = d) : #{i | f i = false} = n - d := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => f i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨_ | _, i⟩ := v
  · rw [← key (X i) (hX.1 i), ← card_image_of_injective (s := {j | X i j = false})
      (f := fun j => ((true, j) : V n)) (fun a b h => by simpa using h)]
    congr 1; ext ⟨_ | _, j⟩ <;> simp [entry]
  · rw [← key (fun j => X j i) (hX.2 i), ← card_image_of_injective (s := {j | X j i = false})
      (f := fun j => ((false, j) : V n)) (fun a b h => by simpa using h)]
    congr 1; ext ⟨_ | _, j⟩ <;> simp [entry]

lemma zeros_out {X : Board (Fin n)} {d : ℕ} (hX : Regular X d) (hd : 2 * d ≤ n) {σ : V n → Bool}
    {U H : Finset (V n)} (hH : H ⊆ U) (hU : ∀ p e, #(cl σ U p e) ≤ d) {v : V n} {c : ℝ} 
    (h1 : c < #{w ∈ U | Kf X σ v w}) (h2 : (#{w ∈ U \ H | Kf X σ v w} : ℝ) < c / 4) :
    c / 4 ≤ #{w : V n | v.1 ≠ w.1 ∧ w ∉ U \ H ∧ entry X v w = false} := by
  set Z := ({w : V n | v.1 ≠ w.1 ∧ w ∉ U \ H ∧ entry X v w = false} : Finset (V n))
  set Hs := {w ∈ H | Kf X σ v w ∧ σ w = σ v}
  set Ho := {w ∈ H | Kf X σ v w ∧ σ w ≠ σ v}
  set Ls := {w ∈ U \ H | v.1 ≠ w.1 ∧ σ w = σ v}
  have a1 : #{w ∈ U | Kf X σ v w} ≤ #{w ∈ U \ H | Kf X σ v w} + (#Hs + #Ho) := by
    refine le_trans (card_le_card ?_) ((card_union_le _ (Hs ∪ Ho)).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    intro w hw
    simp only [Hs, Ho, mem_union, mem_filter, mem_sdiff] at hw ⊢
    tauto
  have a2 : #Ho ≤ #Z := by
    refine card_le_card fun w hw => ?_
    obtain ⟨b1, b2, b3⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_univ _, b2.1, fun h => (mem_sdiff.mp h).2 b1, ?_⟩
    have := b2.2
    revert this b3
    cases entry X v w <;> cases σ v <;> cases σ w <;> simp
  have a3 : #Ls + #Hs ≤ d := by
    have dj : Disjoint Ls Hs := disjoint_left.mpr fun w hw hw' =>
      (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw').1
    rw [← card_union_of_disjoint dj]
    refine le_trans (card_le_card fun w hw => ?_) (hU (!v.1) (σ v))
    have ne {a b : Bool} (h : a ≠ b) : b = !a := by cases a <;> cases b <;> simp at h ⊢
    simp only [cl, side, mem_filter]
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨b1, b2, b3⟩ := mem_filter.mp hw
      exact ⟨⟨(mem_sdiff.mp b1).1, ne b2⟩, b3⟩
    · obtain ⟨b1, b2, b3⟩ := mem_filter.mp hw
      exact ⟨⟨hH b1, ne b2.1⟩, b3⟩
  have a4 : n - d ≤ #Z + (#Ls + #{w ∈ U \ H | Kf X σ v w}) := by
    rw [← line_zeros hX (by omega) v]
    refine le_trans (card_le_card ?_) ((card_union_le _ (Ls ∪ _)).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    intro w hw
    obtain ⟨-, b1, b2⟩ := mem_filter.mp hw
    by_cases c1 : w ∈ U \ H
    · refine mem_union_right _ ?_
      by_cases c2 : σ w = σ v
      · exact mem_union_left _ (mem_filter.mpr ⟨c1, b1, c2⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨c1, b1, ?_⟩)
        rw [b2]; revert c2; cases σ v <;> cases σ w <;> simp
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, b1, c1, b2⟩)
  have a1' : (#{w ∈ U | Kf X σ v w} : ℝ) ≤ #{w ∈ U \ H | Kf X σ v w} + (#Hs + #Ho) := by
    exact_mod_cast a1
  have a2' : (#Ho : ℝ) ≤ #Z := by exact_mod_cast a2
  have a5 : d + #Hs ≤ #Z + (d + #{w ∈ U \ H | Kf X σ v w}) := by omega
  have a5' : (d + #Hs : ℝ) ≤ #Z + (d + #{w ∈ U \ H | Kf X σ v w}) := by exact_mod_cast a5
  linarith

/-- The zeros outside L, as in (13). -/
def out (X : Board (Fin n)) (L : Finset (V n)) : ℕ :=
  #{c : Fin n × Fin n | (false, c.1) ∉ L ∧ (true, c.2) ∉ L ∧ X c.1 c.2 = false}

lemma out_large {X : Board (Fin n)} {L G : Finset (V n)} {c : ℝ} (hG : ∀ v ∈ G, v ∉ L)
    (h : ∀ v ∈ G, c ≤ #{w : V n | v.1 ≠ w.1 ∧ w ∉ L ∧ entry X v w = false}) :
    c * #G ≤ 2 * out X L := by
  have one (p : Bool) : c * #(side G p) ≤ out X L := by
    have a : c * #(side G p) ≤ ∑ v ∈ side G p,
        (#{w : V n | v.1 ≠ w.1 ∧ w ∉ L ∧ entry X v w = false} : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => h v (mem_filter.mp hv).1
    refine a.trans ?_
    have : ∑ v ∈ side G p, #{w : V n | v.1 ≠ w.1 ∧ w ∉ L ∧ entry X v w = false} ≤ out X L := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun q => if p = false then (q.1.2, q.2.2) else (q.2.2, q.1.2))
        ?_ ?_
      · rintro ⟨⟨s, i⟩, ⟨b, j⟩⟩ hq
        have hq := mem_sigma.mp hq
        obtain ⟨g1, g2⟩ := mem_filter.mp hq.1
        obtain ⟨-, g3, g4, g5⟩ := mem_filter.mp hq.2
        have g6 := hG _ g1
        simp only at g2 g3 g4 g5 g6
        subst g2
        cases s <;> cases b <;> simp [entry] at g3 g5 ⊢ <;> tauto
      · rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩ hq ⟨⟨a', i'⟩, ⟨b', j'⟩⟩ hq' he
        have hq := mem_sigma.mp hq
        have hq' := mem_sigma.mp hq'
        have g1 := (mem_filter.mp hq.1).2
        have g2 := (mem_filter.mp hq.2).2.1
        have g1' := (mem_filter.mp hq'.1).2
        have g2' := (mem_filter.mp hq'.2).2.1
        simp only at g1 g2 g1' g2'
        subst g1; subst g1'
        cases a' <;> cases b <;> cases b' <;> simp at g2 g2' he ⊢ <;> tauto
    exact_mod_cast this
  have := one false; have := one true
  have e : (#(side G false) : ℝ) + #(side G true) = #G := by exact_mod_cast side_card G
  rw [← e]; linarith

end BallsMid
