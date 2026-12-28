module

public import Review.ExpansionProof.Leaders
public import Review.ExpansionProof.LiftGainPairs
public import Review.ExpansionProof.LiftGainSigma

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.LeadingFamilies

open Module Finset
open scoped Classical

/-!
# Sign-spanned spaces at half the maximal sign count

A space V consists of the allowed real column vectors. Its codimension d
is the dimension of the relations. Each Boolean word specifies one sign
vector. The counts below are of distinct labelled spaces.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

def signs (x : Fin m → Bool) : Fin m → ℝ := fun i => if x i then 1 else -1

def words (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun x => signs x ∈ V

def HalfSection (d : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ (signs '' (words V : Set (Fin m → Bool))) = V ∧
    finrank ℝ V + d = m ∧ 2 * (words V).card = 2 ^ finrank ℝ V

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1 : ℝ) ∉ V

/-- Forcing the i-th sign to zero retains both choices of its original
bit, so the two counts have the same sample size. -/
def gain (V : Space m) : ℝ :=
  ∑ i ∈ active V, (((univ : Finset (Fin m → Bool)).filter fun x =>
    Function.update (signs x) i 0 ∈ V).card : ℝ) / (words V).card

/-- Conditional sign correlations with the original orientations. -/
def sigma (V : Space m) : ℝ :=
  4 * (∑ x ∈ words V, ∑ i ∈ active V, ∑ j ∈ active V with i < j,
    signs x i * signs x j) / (words V).card

/-- The fibres of B are blocks of signed copies of the real variables y.
Choose a positive reference label in each block. F specifies all further
restrictions on y. -/
def SignedLift (V : Space m) (B : Fin m → Fin k) (o : Fin m → Bool)
    (F : (Fin k → ℝ) → Prop) : Prop :=
  (∀ j, ∃ i, B i = j ∧ o i = true) ∧
    ∀ x, x ∈ V ↔ ∃ y, F y ∧ ∀ i, x i = signs o i * y (B i)

def size (B : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => B i = j).card

/-- Every block meeting the core is a singleton. All other blocks are
singletons or pairs, with precisely t pairs. -/
def Pairs (B : Fin m → Fin k) (A : Finset (Fin k)) (t : ℕ) : Prop :=
  (∀ j ∈ A, size B j = 1) ∧ (∀ j, size B j ≤ 2) ∧
    (univ.filter fun j => size B j = 2).card = t

def circuit (A : Finset (Fin k)) (i : Fin k) (ε : Fin k → Bool) (y : Fin k → ℝ) : Prop :=
  2 * signs ε i * y i = ∑ j ∈ A.erase i, signs ε j * y j

/-- Three classes of sizes 2, 2 and 4 in any order. -/
def Shape224 (A : Finset (Fin k)) (c : Fin k → Fin 3) : Prop :=
  let n := fun l => (A.filter fun j => c j = l).card
  (n 0 = 2 ∧ n 1 = 2 ∧ n 2 = 4) ∨ (n 0 = 2 ∧ n 1 = 4 ∧ n 2 = 2) ∨
    (n 0 = 4 ∧ n 1 = 2 ∧ n 2 = 2)

def equalSums (A : Finset (Fin k)) (c : Fin k → Fin 3)
    (ε : Fin k → Bool) (y : Fin k → ℝ) : Prop :=
  let t := fun l => ∑ j ∈ A with c j = l, signs ε j * y j
  t 0 = t 2 ∧ t 1 = t 2

open Expansion.Lift
open Expansion.Place (inflate)
open Expansion.Sixth.FourCube (equationSpace)

private theorem half_iff (d : ℕ) (V : Space m) :
    HalfSection d V ↔ V ∈ Expansion.Correction.spanned m d := by
  rw [Expansion.Correction.mem_spanned_half]
  rfl

private theorem gain_eq (V : Space m) : gain V = Expansion.gain V :=
  (Expansion.gain_eq_card V).symm

variable {s d r : ℕ} {A : Finset (Fin k)} {V : Space m}

/-! ## A choice of numbering for the labels in a core -/

private def idx (h : A.card = s) (i : Fin s) := Expansion.Place.labels h (.inl i)

private theorem idx_inj (h : A.card = s) : Function.Injective (idx h) :=
  fun _ _ he => Sum.inl.inj ((Expansion.Place.labels h).injective he)

private theorem idx_mem (h : A.card = s) (i : Fin s) : idx h i ∈ A :=
  Expansion.Place.labels_inl h i

private theorem idx_onto (h : A.card = s) {j : Fin k} (hj : j ∈ A) :
    ∃ i, idx h i = j := (Expansion.Place.mem_iff_inl h).mp hj

private theorem extend {α : Type} [Inhabited α] (h : A.card = s) (f : Fin s → α) :
    ∃ g : Fin k → α, g ∘ idx h = f := by
  refine ⟨Function.extend (idx h) f (fun _ => default),?_⟩
  funext i
  exact (idx_inj h).extend_apply _ _ _

private theorem circuit_inflate (h : A.card = 5) (i : Fin 5) (ε : Fin k → Bool)
    (y : Fin k → ℝ) :
    y ∈ inflate h (equationSpace i (ε ∘ idx h)) ↔ circuit A (idx h i) ε y := by
  have he : (∑ j ∈ univ.erase i, signs (ε ∘ idx h) j * y (idx h j)) =
      ∑ j ∈ A.erase (idx h i), signs ε j * y j := by
    apply sum_bij (fun j _ => idx h j)
    · intro j hj
      exact mem_erase.mpr ⟨(idx_inj h).ne (mem_erase.mp hj).1,idx_mem h j⟩
    · exact fun _ _ _ _ he => idx_inj h he
    · intro j hj
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      obtain ⟨l,rfl⟩ := idx_onto h hj
      exact ⟨l,mem_erase.mpr ⟨fun he => hn (congrArg (idx h) he),mem_univ _⟩,rfl⟩
    · exact fun _ _ => rfl
  rw [Expansion.Place.mem_inflate,circuit,← he]
  rfl

private theorem shape_inflate (h : A.card = 8) (c : Fin k → Fin 3) :
    Shape224 A c ↔ Classes.EighthRow
      (Classes.block (c ∘ idx h) 0).card (Classes.block (c ∘ idx h) 1).card
      (Classes.block (c ∘ idx h) 2).card := by
  have he (l : Fin 3) : (Classes.block (c ∘ idx h) l).card =
      (A.filter fun j => c j = l).card := by
    apply card_bij (fun i _ => idx h i)
    · exact fun i hi => mem_filter.mpr ⟨idx_mem h i,(Classes.mem_block (f := c ∘ idx h)).mp hi⟩
    · exact fun _ _ _ _ he => idx_inj h he
    · intro j hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      obtain ⟨i,rfl⟩ := idx_onto h hj
      exact ⟨i,Classes.mem_block.mpr hc,rfl⟩
  rw [he,he,he]
  rfl

private theorem sums_inflate (h : A.card = 8) (c : Fin k → Fin 3) (ε : Fin k → Bool)
    (y : Fin k → ℝ) :
    y ∈ inflate h (Classes.plane (c ∘ idx h) (ε ∘ idx h)) ↔ equalSums A c ε y := by
  have he (l : Fin 3) : Classes.total (c ∘ idx h) (ε ∘ idx h) l
      (Expansion.Place.projLeft (Expansion.Place.labels h) y) =
      ∑ j ∈ A with c j = l, signs ε j * y j := by
    apply sum_bij (fun i _ => idx h i)
    · exact fun i hi => mem_filter.mpr ⟨idx_mem h i,(Classes.mem_block (f := c ∘ idx h)).mp hi⟩
    · exact fun _ _ _ _ he => idx_inj h he
    · intro j hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      obtain ⟨i,rfl⟩ := idx_onto h hj
      exact ⟨i,Classes.mem_block.mpr hc,rfl⟩
    · exact fun _ _ => rfl
  rw [Expansion.Place.mem_inflate,Classes.mem_plane,he,he,he]
  rfl

/-! ## Signed blocks, with no ordering imposed on the blocks -/

private theorem signed_of_lift (C : Core.SignedCopy m k) {U : Space k}
    {F : (Fin k → ℝ) → Prop} (h : ∀ y, y ∈ U ↔ F y) :
    SignedLift (liftSpace C U) C.block C.orient F := by
  refine ⟨fun j => ⟨C.rep j,C.block_rep j,C.orient_rep j⟩,fun x => ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,(h y).mp hy,fun _ => rfl⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y,(h y).mpr hy,(funext he).symm⟩

private theorem lift_of_signed {B : Fin m → Fin k} {o : Fin m → Bool}
    {U : Space k} {F : (Fin k → ℝ) → Prop} (hv : SignedLift V B o F)
    (h : ∀ y, y ∈ U ↔ F y) :
    ∃ C : Core.SignedCopy m k, C.block = B ∧ liftSpace C U = V := by
  choose rep hr ho using hv.1
  let C : Core.SignedCopy m k := ⟨B,rep,o,hr,ho⟩
  exact ⟨C,rfl,Submodule.ext fun x => ((signed_of_lift C h).2 x).trans (hv.2 x).symm⟩

private theorem size_eq (C : Core.SignedCopy m k) (j : Fin k) :
    size C.block j = C.size j := (Fintype.card_subtype _).symm

private theorem pairs_iff (C : Core.SignedCopy m k) (A : Finset (Fin k))
    (hd : k+d = m+r) : Pairs C.block A (d-r) ↔
      Disjoint A (copied C) ∧ Set.InjOn C.block ↑(deleted C) := by
  have he (j : Fin k) : size C.block j = 1 ↔ j ∉ copied C := by
    rw [size_eq,size_eq_one_iff]
  have ht : (∀ j, size C.block j ≤ 2) ↔ Set.InjOn C.block ↑(deleted C) := by
    simpa only [size_eq] using sizes_le_two C
  constructor
  · rintro ⟨hs,hp,-⟩
    exact ⟨disjoint_left.mpr (fun j hj => (he j).mp (hs j hj)),ht.mp hp⟩
  · rintro ⟨hs,hp⟩
    refine ⟨fun j hj => (he j).mpr (disjoint_left.mp hs hj),ht.mpr hp,?_⟩
    have hf : (univ.filter fun j => size C.block j = 2) = copied C := by
      ext j
      rw [mem_filter,and_iff_right (mem_univ j)]
      have h := (ht.mpr hp) j
      have h' := he j
      have hl : 0 < size C.block j := by rw [size_eq,size_eq_deleted]; omega
      by_cases hj : j ∈ copied C <;> simp [hj] at h' ⊢ <;> omega
    rw [hf,copied,card_image_iff.mpr hp,card_deleted]
    omega

private theorem only_pair (C : Core.SignedCopy m k) (he : k+1 = m) (j : Fin k) :
    copied C = {j} ↔ size C.block j = 2 ∧ ∀ l, l ≠ j → size C.block l = 1 := by
  have hd := card_deleted C
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (deleted C).card = 1 by omega)
  constructor
  · intro hc
    have hij : C.block i = j := by simpa only [copied,hi,image_singleton,singleton_inj] using hc
    refine ⟨?_,fun l hl => ?_⟩
    · simp [size_eq,size_eq_deleted,hi,hij,filter_singleton]
    · rw [size_eq,size_eq_one_iff,hc,mem_singleton]
      exact hl
  · rintro ⟨hj,-⟩
    have h : j ∈ copied C := by
      by_contra h
      rw [size_eq,(size_eq_one_iff C j).mpr h] at hj
      contradiction
    rw [copied,hi,image_singleton] at h ⊢
    rw [mem_singleton] at h
    rw [h]

private theorem circuit_gain (C : Core.SignedCopy m k) (h : A.card = 5)
    (i : Fin 5) (σ : Fin 5 → Bool) (hi : idx h i ∉ copied C) :
    Expansion.gain (liftSpace C (inflate h (equationSpace i σ))) = 3/2 := by
  let T := equationSpace i σ
  let U := inflate h T
  have ht := equation_core i σ
  have ha : Expansion.active U = A :=
    (Expansion.Place.active_inflate h T).mpr ((mem_cores_iff T).mp ht).2
  obtain ⟨j,hj,-,hz⟩ := cores_five_forcedZero ht
  have hij : i = j := by
    by_contra hn
    exact (Expansion.Sixth.FourCube.forcedZero_equation i σ).ne_empty
      (hz i ((mem_cores.mp ht).1.1 i) hn)
  subst j
  have he : Expansion.gain U = 3/2 := (Expansion.Place.gain_inflate h T).trans (cores_five_gain ht)
  change Expansion.gain (liftSpace C U) = _
  rw [← he,gain_liftSpace,Expansion.gain_eq_card]
  apply sum_subset (sdiff_subset ..)
  intro a ha' hn
  rw [ha] at ha'
  obtain ⟨l,rfl⟩ := idx_onto h ha'
  have hl : l ≠ i := by
    rintro rfl
    exact hn (mem_sdiff.mpr ⟨ha.symm ▸ ha',hi⟩)
  have hz' : (Expansion.forcedZero U (idx h l)).card = 0 := by
    rw [show U = _ from rfl,idx,Expansion.Place.forcedZero_card_inflate]
    rw [show T = _ from rfl,hz l ((mem_cores.mp ht).1.1 l) hl,card_empty,zero_mul]
  rw [hz',Nat.cast_zero,zero_div]

private theorem support_pairs (C : Core.SignedCopy m k) (h : A.card = s)
    {T : Space s} (ht : T ∈ cores s r)
    (hp : Disjoint A (copied C) ∧ Set.InjOn C.block ↑(deleted C)) :
    (Expansion.active (liftSpace C (inflate h T))).card = s + 2*(m-k) := by
  have ha := (Expansion.Place.active_inflate h T).mpr ((mem_cores_iff _).mp ht).2
  have he := card_active_eq_iff C (inflate h T)
  rw [ha,h] at he
  exact he.mpr hp

/-- Bounds on every sign-spanned space at the cutoff, including the
stronger bound at positive gain and the defect-one exception. -/
theorem support_gain :
    ∀ (m d : ℕ) (V : Space m), HalfSection d V →
      d+4 ≤ (active V).card ∧ (active V).card ≤ 2*d+4 ∧
      (gain V = 0 ∨ (gain V = 3/2 ∧ (active V).card ≤ 2*d+3)) ∧
      (d = 1 → (active V).card = 5 ∧ gain V = 3/2) := by
  intro m d V h
  have hv := (half_iff d V).mp h
  obtain ⟨hl,hu,hg,-⟩ := support_profile hv
  rw [gain_eq]
  refine ⟨hl,hu,hg.imp_right (fun x => ⟨x.1,x.2.2⟩),?_⟩
  rintro rfl
  exact spanned_one hv

#print axioms support_gain

/-- Positive gain occurs precisely for the five-term circuit with no
copy at its doubled coefficient. Other blocks can have any size. -/
theorem positive_gain :
    ∀ (m d : ℕ) (V : Space m), HalfSection d V ∧ gain V = 3/2 ↔
      ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (i : Fin k) (ε : Fin k → Bool), k+d = m+1 ∧ A.card = 5 ∧ i ∈ A ∧
          size B i = 1 ∧ SignedLift V B o (circuit A i ε) := by
  intro m d V
  rw [half_iff,gain_eq]
  constructor
  · intro hv
    obtain ⟨k,q,A,i,σ,hd,hi,rfl⟩ := gain_positive_iff.mp hv
    let h := labels_card A
    obtain ⟨ε,he⟩ := extend h σ
    let C := system q
    refine ⟨k,C.block,C.orient,A.val,idx h i,ε,hd,h,idx_mem h i,?_,?_⟩
    · rw [size_eq,size_eq_one_iff]
      exact hi
    · rw [← he]
      exact signed_of_lift C (circuit_inflate h i ε)
  · rintro ⟨k,B,o,A,i,ε,hd,h,hi,hs,hv⟩
    obtain ⟨j,rfl⟩ := idx_onto h hi
    obtain ⟨C,rfl,rfl⟩ := lift_of_signed hv (circuit_inflate h j ε)
    have ht := equation_core j (ε ∘ idx h)
    rw [size_eq,size_eq_one_iff] at hs
    exact ⟨(spanned_liftSpace hd C _).mpr ((spanned_inflate h _).mpr
      (mem_filter.mp ht).1),circuit_gain C h j _ hs⟩

#print axioms positive_gain

/-- At defect one the equation is on five of the original labels. -/
theorem defect_one :
    ∀ (m : ℕ) (V : Space m), HalfSection 1 V ↔
      ∃ (A : Finset (Fin m)) (i : Fin m) (ε : Fin m → Bool),
        A.card = 5 ∧ i ∈ A ∧ ∀ x, x ∈ V ↔ circuit A i ε x := by
  intro m V
  rw [half_iff,spanned_one_iff]
  constructor
  · rintro ⟨A,i,σ,rfl⟩
    let h := labels_card A
    obtain ⟨ε,he⟩ := extend h σ
    refine ⟨A.val,idx h i,ε,h,idx_mem h i,?_⟩
    rw [← he]
    exact circuit_inflate h i ε
  · rintro ⟨A,i,ε,h,hi,hv⟩
    obtain ⟨j,rfl⟩ := idx_onto h hi
    refine ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩,j,ε ∘ idx h,?_⟩
    exact Submodule.ext fun y => (circuit_inflate h j ε y).trans (hv y).symm

#print axioms defect_one

/-- L consists of the three equal signed sums and d−2 disjoint pairs. -/
theorem largest_support :
    ∀ (m d : ℕ) (V : Space m), HalfSection d V ∧ (active V).card = 2*d+4 ↔
      2 ≤ d ∧ ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (c : Fin k → Fin 3) (ε : Fin k → Bool), k+d = m+2 ∧ A.card = 8 ∧
          Shape224 A c ∧ Pairs B A (d-2) ∧ SignedLift V B o (equalSums A c ε) := by
  intro m d V
  rw [half_iff]
  change (V ∈ Expansion.Correction.spanned m d ∧ (Expansion.active V).card = _) ↔ _
  rw [← Expansion.Leaders.mem_large]
  constructor
  · intro hv
    refine ⟨Expansion.Leaders.two_le_of_large hv,?_⟩
    obtain ⟨k,q,A,T,hd,⟨f,b,hf,rfl⟩,hp,rfl⟩ := large_iff.mp hv
    let C := system q
    let h := labels_card A
    obtain ⟨c,hc⟩ := extend h f
    obtain ⟨ε,he⟩ := extend h b
    refine ⟨k,C.block,C.orient,A.val,c,ε,hd,h,?_,(pairs_iff C _ hd).mpr hp,?_⟩
    · rw [shape_inflate h,hc]
      exact hf
    · rw [← hc,← he]
      exact signed_of_lift C (sums_inflate h c ε)
  · rintro ⟨-,k,B,o,A,c,ε,hd,h,hc,hp,hv⟩
    obtain ⟨C,rfl,rfl⟩ := lift_of_signed hv (sums_inflate h c ε)
    have ht := mem_cores_eight.mpr (show Classes.Equal224
        (Classes.plane (c ∘ idx h) (ε ∘ idx h)) from
      ⟨_,_,(shape_inflate h c).mp hc,rfl⟩)
    have hk := num_blocks_le C
    rw [Expansion.Leaders.mem_large,support_pairs C h ht ((pairs_iff C _ hd).mp hp)]
    exact ⟨(spanned_liftSpace hd C _).mpr ((spanned_inflate h _).mpr (mem_filter.mp ht).1),
      by omega⟩

#print axioms largest_support

/-- U consists of the five-term circuit and d−1 disjoint pairs. -/
theorem largest_positive :
    ∀ (m d : ℕ) (V : Space m),
      HalfSection d V ∧ (active V).card = 2*d+3 ∧ gain V = 3/2 ↔
      1 ≤ d ∧ ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (i : Fin k) (ε : Fin k → Bool), k+d = m+1 ∧ A.card = 5 ∧ i ∈ A ∧
          Pairs B A (d-1) ∧ SignedLift V B o (circuit A i ε) := by
  intro m d V
  rw [half_iff,gain_eq]
  change (V ∈ Expansion.Correction.spanned m d ∧ (Expansion.active V).card = _ ∧ _) ↔ _
  rw [← Expansion.Leaders.mem_middle]
  constructor
  · intro hv
    obtain ⟨k,q,A,i,σ,hd,hp,rfl⟩ := middle_iff.mp hv
    let C := system q
    let h := labels_card A
    have hk := num_blocks_le C
    obtain ⟨ε,he⟩ := extend h σ
    refine ⟨by omega,k,C.block,C.orient,A.val,idx h i,ε,hd,h,idx_mem h i,
      (pairs_iff C _ hd).mpr hp,?_⟩
    rw [← he]
    exact signed_of_lift C (circuit_inflate h i ε)
  · rintro ⟨-,k,B,o,A,i,ε,hd,h,hi,hp,hv⟩
    obtain ⟨j,rfl⟩ := idx_onto h hi
    obtain ⟨C,rfl,rfl⟩ := lift_of_signed hv (circuit_inflate h j ε)
    have ht := equation_core j (ε ∘ idx h)
    have hp' := (pairs_iff C _ hd).mp hp
    have hk := num_blocks_le C
    rw [Expansion.Leaders.mem_middle,support_pairs C h ht hp']
    exact ⟨(spanned_liftSpace hd C _).mpr ((spanned_inflate h _).mpr (mem_filter.mp ht).1),
      by omega,circuit_gain C h j _ (disjoint_left.mp hp'.1 hi)⟩

#print axioms largest_positive

/-- At defect two, the sharpness term attaches one copy to any of the
four ordinary coefficients of the five-term circuit. -/
theorem sharp_support :
    ∀ (m : ℕ) (V : Space m), HalfSection 2 V ∧ (active V).card = 6 ∧ gain V = 3/2 ↔
      ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (i j : Fin k) (ε : Fin k → Bool), k+1 = m ∧ A.card = 5 ∧ i ∈ A ∧ j ∈ A ∧
          j ≠ i ∧ size B j = 2 ∧ (∀ l, l ≠ j → size B l = 1) ∧
          SignedLift V B o (circuit A i ε) := by
  intro m V
  rw [half_iff,gain_eq]
  change (V ∈ Expansion.Correction.spanned m 2 ∧ (Expansion.active V).card = _ ∧ _) ↔ _
  rw [← Expansion.Leaders.mem_sharp]
  constructor
  · intro hv
    obtain ⟨k,q,A,i,σ,j,hd,hn,hc,rfl⟩ := sharp_iff.mp hv
    let C := system q
    let h := labels_card A
    obtain ⟨ε,he⟩ := extend h σ
    obtain ⟨h₂,h₁⟩ := (only_pair C hd (idx h j)).mp hc
    refine ⟨k,C.block,C.orient,A.val,idx h i,idx h j,ε,hd,h,idx_mem h i,idx_mem h j,
      (idx_inj h).ne hn,h₂,h₁,?_⟩
    rw [← he]
    exact signed_of_lift C (circuit_inflate h i ε)
  · rintro ⟨k,B,o,A,i,j,ε,hd,h,hi,hj,hn,h₂,h₁,hv⟩
    obtain ⟨l,rfl⟩ := idx_onto h hi
    obtain ⟨C,rfl,rfl⟩ := lift_of_signed hv (circuit_inflate h l ε)
    have ht := equation_core l (ε ∘ idx h)
    have hc := (only_pair C hd j).mpr ⟨h₂,h₁⟩
    have ha := (Expansion.Place.active_inflate h _).mpr ((mem_cores_iff _).mp ht).2
    rw [Expansion.Leaders.mem_sharp,card_active_liftSpace,ha,hc,
      union_eq_left.mpr (singleton_subset_iff.mpr hj),h]
    exact ⟨(spanned_liftSpace (r := 1) (by omega) C _).mpr
      ((spanned_inflate h _).mpr (mem_filter.mp ht).1),by omega,
      circuit_gain C h l _ (by rw [hc,mem_singleton]; exact hn.symm)⟩

#print axioms sharp_support

/-- The exact numbers of labelled spaces, including placements and all
orientations. The first family is empty for defect one. -/
theorem family_counts :
    ∀ m d : ℕ, 1 ≤ d → ∃ L U S : Finset (Space m),
      (∀ V, V ∈ L ↔ HalfSection d V ∧ (active V).card = 2*d+4) ∧
      (∀ V, V ∈ U ↔ HalfSection d V ∧ (active V).card = 2*d+3 ∧ gain V = 3/2) ∧
      (∀ V, V ∈ S ↔ HalfSection 2 V ∧ (active V).card = 6 ∧ gain V = 3/2) ∧
      (L.card : ℝ) = (m.choose (2*d+4) : ℝ) * (2*d+4).factorial *
        (if 2 ≤ d then 2 / (3 * ((d-2).factorial : ℝ)) else 0) ∧
      (U.card : ℝ) = (m.choose (2*d+3) : ℝ) * (2*d+3).factorial *
        (2 / (3 * ((d-1).factorial : ℝ))) ∧
      S.card = m.choose 6 * 1920 := by
  intro m d hd
  refine ⟨Expansion.Leaders.large m d,Expansion.Leaders.middle m d,Expansion.Leaders.sharp m,
    ?_,?_,?_,?_,?_,Expansion.Leaders.sharp_card m⟩
  · intro V
    rw [Expansion.Leaders.mem_large,half_iff]
    rfl
  · intro V
    rw [Expansion.Leaders.mem_middle,half_iff,gain_eq]
    rfl
  · intro V
    rw [Expansion.Leaders.mem_sharp,half_iff,gain_eq]
    rfl
  · change (_ : ℝ) = _ * _ * Expansion.Profile.L d
    rw [Expansion.Leaders.large_choose,← Expansion.Leaders.large_coeff,Nat.cast_mul]
    field_simp
  · change (_ : ℝ) = _ * _ * Expansion.Profile.U d
    rw [Expansion.Leaders.middle_choose,← Expansion.Leaders.middle_coeff hd,Nat.cast_mul]
    field_simp

#print axioms family_counts

/-! ## Changes of numbering inside a placement -/

private theorem double_pairs (S : Finset (Fin s)) (v : Fin s → ℝ) :
    2 * (∑ i ∈ S, ∑ j ∈ S with i < j, v i * v j) =
      ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then v i * v j else 0 := by
  simp only [sum_filter]
  rw [two_mul]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt,mul_comm]

private theorem permutation (e : Equiv.Perm (Fin s)) (T W : Space s)
    (h : ∀ x, x ∈ W ↔ (fun i => x (e i)) ∈ T) :
    gain W = gain T ∧ sigma W = sigma T := by
  let E : (Fin s → Bool) ≃ (Fin s → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
  have ha (i : Fin s) : i ∈ active T ↔ e i ∈ active W := by
    have he : (fun j => (Pi.single (e i) (1 : ℝ) : Fin s → ℝ) (e j)) =
        Pi.single i 1 := by ext; simp [Pi.single_apply]
    simp only [active,mem_filter,mem_univ,true_and,h,he]
  have hw (x : Fin s → Bool) : x ∈ words W ↔ E x ∈ words T := by
    simp only [words,mem_filter,mem_univ,true_and,h]
    rfl
  have hc : (words W).card = (words T).card := card_equiv E hw
  constructor
  · rw [gain,gain,hc]
    symm
    apply sum_equiv e ha
    intro i _
    have hz : (Expansion.forcedZero W (e i)).card = (Expansion.forcedZero T i).card := by
      apply card_equiv E
      intro x
      rw [Expansion.mem_forcedZero,Expansion.mem_forcedZero,h]
      have he : (fun j => Function.update (Core.signs x) (e i) 0 (e j)) =
          Function.update (Core.signs (E x)) i 0 := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · rw [Function.update_of_ne (e.injective.ne hj),Function.update_of_ne hj]
          rfl
      rw [he]
    exact congrArg (fun n : ℕ => (n : ℝ) / (words T).card) hz.symm
  · rw [sigma,sigma,hc]
    congr 2
    apply sum_equiv E hw
    intro x _
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    rw [double_pairs,double_pairs]
    symm
    apply sum_equiv e ha
    intro i _
    apply sum_equiv e ha
    intro j _
    simp only [ne_eq,e.injective.eq_iff]
    rfl

/-- Adding free labels and relabelling the others preserves gain and
conditional pair correlations for each fixed orientation. -/
theorem placement :
    ∀ (m s : ℕ) (p : Fin s ↪ Fin m) (T : Space s) (V : Space m),
      (∀ x, x ∈ V ↔ (fun j => x (p j)) ∈ T) →
        gain V = gain T ∧ sigma V = sigma T := by
  intro m s p T V h
  let A := univ.image p
  have ha : A.card = s := by rw [show A = _ from rfl,card_image_of_injective _ p.injective,card_fin]
  have hex (j : Fin s) : ∃ i, idx ha i = p j := idx_onto ha (mem_image_of_mem p (mem_univ j))
  choose f hf using hex
  have hinj : Function.Injective f := fun i j he => p.injective
    ((hf i).symm.trans ((congrArg (idx ha) he).trans (hf j)))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩)
  let W := T.comap (LinearMap.funLeft ℝ ℝ e)
  have he : ∀ x, x ∈ W ↔ (fun i => x (e i)) ∈ T := fun _ => Iff.rfl
  have hv : V = inflate ha W := by
    ext x
    rw [h,Expansion.Place.mem_inflate,he]
    have hp : (fun i => Expansion.Place.projLeft (Expansion.Place.labels ha) x (e i)) =
        fun i => x (p i) := funext fun i => congrArg x (hf i)
    rw [hp]
  obtain ⟨hg,hσ⟩ := permutation e T W he
  rw [hv,gain_eq,Expansion.Place.gain_inflate,← gain_eq,show sigma (inflate ha W) = sigma W from
    Expansion.Place.sigma_inflate ha W]
  exact ⟨hg,hσ⟩

#print axioms placement

/-- A system of signed copies alone cannot accept an active single zero. -/
theorem copies_gain :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (V : Space m),
      SignedLift V B o (fun _ => True) → gain V = 0 := by
  intro m k B o V hv
  obtain ⟨C,-,rfl⟩ := lift_of_signed (U := ⊤) hv (fun _ => iff_of_true Submodule.mem_top trivial)
  rw [gain_eq,liftSpace_top,gain_copy]

#print axioms copies_gain

end FiniteMath.Boundary.Verification.LeadingFamilies
end
