module

public import Review.CubeSectionExtraProof.QuasiPoly
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.Antichain
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
/-!
# Counting the slices of a semilinear set

The generating function of a finitely generated graded module, in the special
case of subsets of `ℕ^n`. One generator is removed at a time.
-/
noncomputable section
namespace CubeSections.Quasi
open Finset Filter Polynomial AddSubmonoid
open scoped Classical

variable {ι : Type}

abbrev Vec (ι : Type) := ι → ℕ

/-- The number of members of weight `k`. -/
def slice (w : Vec ι →+ ℕ) (Y : Set (Vec ι)) (k : ℕ) : Set (Vec ι) := {y ∈ Y | w y = k}

def Thin (w : Vec ι →+ ℕ) (Y : Set (Vec ι)) : Prop := ∀ k, (slice w Y k).Finite

def count (w : Vec ι →+ ℕ) (Y : Set (Vec ι)) (k : ℕ) : ℚ := ((slice w Y k).ncard : ℚ)

variable {w : Vec ι →+ ℕ} {Y Z : Set (Vec ι)}

lemma Thin.sub (h : Thin w Y) (s : Z ⊆ Y) : Thin w Z :=
  fun k => (h k).subset fun _ hy => ⟨s hy.1,hy.2⟩

/-- Finitely many minimal members bound every member of a set of `ℕ^n`. -/
lemma dickson {M : Type*} [PartialOrder M] [WellQuasiOrderedLE M] (N : Set M) :
    ∃ F : Finset M, (F : Set M) ⊆ N ∧ ∀ x ∈ N, ∃ y ∈ F, y ≤ x := by
  have h := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (· ∈ N))
  refine ⟨h.toFinset,fun x hx => ((Set.Finite.mem_toFinset h).mp hx).prop,fun x hx => ?_⟩
  obtain ⟨y,le,hy⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ N) x hx
  exact ⟨y,(Set.Finite.mem_toFinset h).mpr hy,le⟩

lemma closed_add {A : Set (Vec ι)} {T : Set (Vec ι)} (h : ∀ v ∈ T, ∀ y ∈ A, y+v ∈ A)
    {p : Vec ι} (hp : p ∈ closure T) : ∀ y ∈ A, y+p ∈ A := by
  induction hp using closure_induction with
  | mem v hv => exact h v hv
  | zero => intro y hy; simpa using hy
  | add p q _ _ hp hq => intro y hy; rw [← add_assoc]; exact hq _ (hp y hy)

lemma count_diff (hY : Thin w Y) (hZ : Z ⊆ Y) (k : ℕ) :
    count w Y k = count w (Y \ Z) k + count w Z k := by
  have e : slice w (Y \ Z) k = slice w Y k \ slice w Z k := by
    ext y
    simp only [slice,Set.mem_sdiff,Set.mem_ofPred_eq]
    tauto
  have s : slice w Z k ⊆ slice w Y k := fun y hy => ⟨hZ hy.1,hy.2⟩
  unfold count
  rw [e,← Set.ncard_sdiff_add_ncard_of_subset s (hY k)]
  push_cast
  rfl

lemma count_shift (v : Vec ι) {k : ℕ} (hk : w v ≤ k) :
    count w ((· + v) '' Y) k = count w Y (k - w v) := by
  have e : slice w ((· + v) '' Y) k = (· + v) '' slice w Y (k - w v) := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      refine ⟨x,⟨hx,?_⟩,rfl⟩
      simp only [map_add] at h
      omega
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      simp only [map_add]
      omega
  unfold count
  rw [e,Set.ncard_image_of_injective _ (add_left_injective v)]

/-- Hilbert's theorem for a quotient `A \ B` of sets closed under finitely many translations. -/
theorem serre (T : Finset (Vec ι)) : (∀ v ∈ T, 0 < w v) → ∀ A B : Set (Vec ι),
    (∀ v ∈ T, ∀ y ∈ A, y+v ∈ A) → (∀ v ∈ T, ∀ y ∈ B, y+v ∈ B) →
    (∃ C : Finset (Vec ι), (C : Set (Vec ι)) ⊆ A ∧
      ∀ y ∈ A \ B, ∃ c ∈ C, ∃ p ∈ closure (T : Set (Vec ι)), y = c+p) →
    Thin w (A \ B) → IsQuasi (count w (A \ B)) := by
  induction T using Finset.induction_on with
  | empty =>
    rintro - A B - - ⟨C,_,hC⟩ fin
    have sub : A \ B ⊆ C := by
      intro y hy
      obtain ⟨c,hc,p,hp,rfl⟩ := hC y hy
      rw [coe_empty,closure_empty,AddSubmonoid.mem_bot] at hp
      simpa [hp] using hc
    refine IsQuasi.zero.congr ?_
    filter_upwards [eventually_gt_atTop (C.sup w)] with k hk
    unfold count
    rw [Nat.cast_eq_zero,Set.ncard_eq_zero (fin k)]
    ext y
    simp only [slice,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
    intro hy e
    have := le_sup (f := w) (mem_coe.mp (sub hy))
    omega
  | insert v T hv ih =>
    rintro pos A B hA hB ⟨C,hCA,hC⟩ fin
    have clA (p) (hp : p ∈ closure ((insert v T : Finset (Vec ι)) : Set (Vec ι))) :=
      closed_add (A := A) (T := ((insert v T : Finset (Vec ι)) : Set (Vec ι))) hA hp
    have clB (p) (hp : p ∈ closure ((insert v T : Finset (Vec ι)) : Set (Vec ι))) :=
      closed_add (A := B) (T := ((insert v T : Finset (Vec ι)) : Set (Vec ι))) hB hp
    have hvT : v ∈ insert v T := mem_insert_self ..
    have sub : (closure (T : Set (Vec ι))) ≤ closure ((insert v T : Finset (Vec ι)) : Set (Vec ι)) :=
      closure_mono (by simp)
    have hTA := fun u hu => hA u (mem_insert_of_mem hu)
    have hTB := fun u hu => hB u (mem_insert_of_mem hu)
    have posT := fun u hu => pos u (mem_insert_of_mem hu)
    have split (y) (hy : y ∈ A \ B) : ∃ c ∈ C, ∃ n : ℕ, ∃ p ∈ closure (T : Set (Vec ι)),
        y = c + n • v + p := by
      obtain ⟨c,hc,p,hp,rfl⟩ := hC y hy
      rw [coe_insert,Set.insert_eq,closure_union,AddSubmonoid.mem_sup] at hp
      obtain ⟨a,ha,q,hq,rfl⟩ := hp
      obtain ⟨n,rfl⟩ := mem_closure_singleton.mp ha
      exact ⟨c,hc,n,q,hq,(add_assoc _ _ _).symm⟩
    -- the kernel of the translation by `v`
    let K := {y ∈ A | y+v ∈ B}
    let I := (· + v) '' A
    have hIA : I ⊆ A := by rintro _ ⟨y,hy,rfl⟩; exact hA v hvT y hy
    have hKA : K ⊆ A := fun y hy => hy.1
    have mul (n : ℕ) {p : Vec ι} (hp : p ∈ closure (T : Set (Vec ι))) :
        n • v + p ∈ closure ((insert v T : Finset (Vec ι)) : Set (Vec ι)) :=
      add_mem (nsmul_mem (subset_closure (by simp)) n) (sub hp)
    have h1 : IsQuasi (count w (A \ (B ∪ I))) := by
      apply ih posT A (B ∪ I) hTA
      · rintro u hu y (hy|⟨x,hx,rfl⟩)
        · exact .inl (hTB u hu y hy)
        · exact .inr ⟨x+u,hTA u hu x hx,add_right_comm ..⟩
      · refine ⟨C,hCA,fun y hy => ?_⟩
        obtain ⟨c,hc,n,p,hp,e⟩ := split y ⟨hy.1,fun h => hy.2 (.inl h)⟩
        cases n with
        | zero => exact ⟨c,hc,p,hp,by simpa using e⟩
        | succ n =>
          refine (hy.2 (.inr ⟨c+(n • v+p),clA _ (mul n hp) c (hCA hc),?_⟩)).elim
          rw [e,succ_nsmul]
          simp only
          abel
      · exact fin.sub fun y hy => ⟨hy.1,fun h => hy.2 (.inl h)⟩
    have h2 : IsQuasi (count w (K \ B)) := by
      apply ih posT K B
      · intro u hu y hy
        exact ⟨hTA u hu y hy.1,by rw [add_right_comm]; exact hTB u hu _ hy.2⟩
      · exact hTB
      · obtain ⟨m,g,hg⟩ := fg_iff_exists_fin_addMonoidHom.mp
          (show IsAddFG (closure (T : Set (Vec ι))) from isAddFG_iff.mpr ⟨T,rfl⟩)
        choose F hF hF' using fun c : Vec ι =>
          dickson {x : ℕ × (Fin m → ℕ) | c + x.1 • v + g x.2 ∈ K}
        refine ⟨C.biUnion fun c => (F c).image fun x => c + x.1 • v + g x.2,?_,?_⟩
        · intro y hy
          obtain ⟨c,_,hy⟩ := mem_biUnion.mp (mem_coe.mp hy)
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          exact hF c hx
        · intro y hy
          obtain ⟨c,hc,n,p,hp,e⟩ := split y ⟨hy.1.1,hy.2⟩
          rw [← hg] at hp
          obtain ⟨x,rfl⟩ := hp
          obtain ⟨⟨n₀,x₀⟩,hz,le⟩ := hF' c (n,x) (show c + n • v + g x ∈ K from e ▸ hy.1)
          obtain ⟨le1,le2⟩ := Prod.mk_le_mk.mp le
          obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le1
          obtain ⟨b,rfl⟩ := exists_add_of_le le2
          have hb : g b ∈ closure (T : Set (Vec ι)) := hg ▸ ⟨b,rfl⟩
          refine ⟨_,mem_biUnion.mpr ⟨c,hc,mem_image_of_mem _ hz⟩,g b,hb,?_⟩
          cases a with
          | zero => rw [e,map_add]; simp only [add_zero]; abel
          | succ a =>
            refine (hy.2 ?_).elim
            have := clB _ (mul a hb) _ (hF c hz).2
            rw [e]
            convert this using 1
            simp only [map_add,add_nsmul,one_nsmul]
            abel
      · exact fin.sub fun y hy => ⟨hy.1.1,hy.2⟩
    have a0 : 0 < w v := pos v hvT
    refine IsQuasi.sum a0 (h1.sub (h2.shift (w v))) ?_
    filter_upwards [eventually_ge_atTop (w v)] with k hk
    have e1 := count_diff fin (show I \ B ⊆ A \ B from fun y hy => ⟨hIA hy.1,hy.2⟩) k
    have e2 := count_diff fin (show A \ K ⊆ A \ B from fun y hy =>
      ⟨hy.1,fun h => hy.2 ⟨hy.1,hB v hvT y h⟩⟩) (k-w v)
    have s1 : (A \ B) \ (I \ B) = A \ (B ∪ I) := by ext y; simp only [Set.mem_sdiff,Set.mem_union]; tauto
    have s2 : (A \ B) \ (A \ K) = K \ B := by
      ext y
      have := @hKA y
      simp only [Set.mem_sdiff]
      tauto
    have s3 : I \ B = (· + v) '' (A \ K) := by
      ext y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,h⟩
        exact ⟨x,⟨hx,fun k => h k.2⟩,rfl⟩
      · rintro ⟨x,⟨hx,h⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,fun k => h ⟨hx,k⟩⟩
    rw [s1,s3,count_shift v hk] at e1
    rw [s2] at e2
    linarith

/-- A finite union of translates of one finitely generated monoid. -/
def Module (Z : Set (Vec ι)) : Prop := ∃ P : AddSubmonoid (Vec ι), IsAddFG P ∧
  ∃ C : Finset (Vec ι), Z = {y | ∃ c ∈ C, ∃ p ∈ P, y = c+p}

theorem Module.quasi (h : Module Z) (fin : Thin w Z) : IsQuasi (count w Z) := by
  obtain ⟨P,hP,C,rfl⟩ := h
  rcases C.eq_empty_or_nonempty with rfl|⟨c₀,hc₀⟩
  · refine IsQuasi.zero.congr (.of_forall fun k => ?_)
    simp [count,slice]
  obtain ⟨T,hT⟩ := isAddFG_iff.mp hP
  let T' := T.erase 0
  have hT' : closure (T' : Set (Vec ι)) = P := by
    rw [← hT]
    apply le_antisymm
    · exact closure_mono fun x hx => mem_of_mem_erase hx
    · rw [closure_le]
      intro x hx
      by_cases h : x = 0
      · rw [h]; exact zero_mem _
      · exact subset_closure (mem_coe.mpr (mem_erase.mpr ⟨h,hx⟩))
  have mem {v} (hv : v ∈ T') : v ∈ P := hT' ▸ subset_closure hv
  have pos : ∀ v ∈ T', 0 < w v := by
    intro v hv
    by_contra! h0
    have h0 := Nat.le_zero.mp h0
    apply (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => c₀ + n • v) _ _) (fin (w c₀))
    · intro n n' h
      have h := add_left_cancel h
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! z
        exact (mem_erase.mp hv).1 (funext z)
      have := congrFun h i
      simp only [Pi.smul_apply,smul_eq_mul] at this
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) this
    · intro n
      exact ⟨⟨c₀,hc₀,n • v,nsmul_mem (mem hv) n,rfl⟩,by rw [map_add,map_nsmul,h0,smul_zero,add_zero]⟩
  have := serre (w := w) T' pos {y | ∃ c ∈ C, ∃ p ∈ P, y = c+p} ∅ (by
      rintro v hv _ ⟨c,hc,p,hp,rfl⟩
      exact ⟨c,hc,p+v,add_mem hp (mem hv),add_assoc ..⟩) (by simp)
    ⟨C,fun c hc => ⟨c,hc,0,zero_mem _,(add_zero c).symm⟩,by
      rintro y ⟨⟨c,hc,p,hp,rfl⟩,-⟩
      exact ⟨c,hc,p,hT' ▸ hp,rfl⟩⟩ (by simpa using fin)
  simpa using this

lemma Module.inter (hY : Module Y) (hZ : Module Z) : Module (Y ∩ Z) := by
  obtain ⟨P,hP,C,rfl⟩ := hY
  obtain ⟨Q,hQ,D,rfl⟩ := hZ
  obtain ⟨m,f,hf⟩ := fg_iff_exists_fin_addMonoidHom.mp hP
  obtain ⟨n,g,hg⟩ := fg_iff_exists_fin_addMonoidHom.mp hQ
  refine ⟨P ⊓ Q,?_,?_⟩
  · let E : AddSubmonoid ((Fin m → ℕ) × (Fin n → ℕ)) :=
      { carrier := {x | f x.1 = g x.2}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,map_add] at *
          rw [hx,hy] }
    have hE : IsAddFG E := fg_of_subtractive fun x hx y hy => by
      change f (x.1+y.1) = g (x.2+y.2) at hy
      change f x.1 = g x.2 at hx
      rw [map_add,map_add,hx] at hy
      exact add_left_cancel hy
    obtain ⟨l,h,hh⟩ := fg_iff_exists_fin_addMonoidHom.mp hE
    refine fg_iff_exists_fin_addMonoidHom.mpr ⟨l,(f.comp (AddMonoidHom.fst _ _)).comp h,?_⟩
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      have hx : h x ∈ E := hh ▸ ⟨x,rfl⟩
      refine ⟨hf ▸ ⟨(h x).1,rfl⟩,hg ▸ ⟨(h x).2,?_⟩⟩
      exact (show f (h x).1 = g (h x).2 from hx).symm
    · rintro ⟨h1,h2⟩
      rw [SetLike.mem_coe,← hf] at h1
      rw [SetLike.mem_coe,← hg] at h2
      obtain ⟨a,rfl⟩ := h1
      obtain ⟨b,hb⟩ := h2
      have hx : (a,b) ∈ E := hb.symm
      rw [← hh] at hx
      obtain ⟨x,hx⟩ := hx
      exact ⟨x,by simp [hx]⟩
  · choose F hF hF' using fun c : Vec ι × Vec ι =>
      dickson {x : (Fin m → ℕ) × (Fin n → ℕ) | c.1 + f x.1 = c.2 + g x.2}
    refine ⟨(C ×ˢ D).biUnion fun c => (F c).image fun x => c.1 + f x.1,?_⟩
    ext y
    constructor
    · rintro ⟨⟨c,hc,p,hp,rfl⟩,⟨d,hd,q,hq,e⟩⟩
      rw [← hf] at hp
      rw [← hg] at hq
      obtain ⟨a,rfl⟩ := hp
      obtain ⟨b,rfl⟩ := hq
      obtain ⟨⟨a₀,b₀⟩,hz,le⟩ := hF' (c,d) (a,b) e
      obtain ⟨le1,le2⟩ := Prod.mk_le_mk.mp le
      obtain ⟨a,rfl⟩ := exists_add_of_le le1
      obtain ⟨b,rfl⟩ := exists_add_of_le le2
      refine ⟨_,mem_biUnion.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,mem_image_of_mem _ hz⟩,f a,
        ⟨hf ▸ ⟨a,rfl⟩,hg ▸ ⟨b,?_⟩⟩,by simp only [map_add,add_assoc]⟩
      have h0 : c + f a₀ = d + g b₀ := hF (c,d) hz
      rw [map_add,map_add,← add_assoc,← add_assoc,h0] at e
      exact (add_left_cancel e).symm
    · rintro ⟨z,hz,p,⟨hp,hq⟩,rfl⟩
      obtain ⟨⟨c,d⟩,hcd,hz⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      have h0 : c + f x.1 = d + g x.2 := hF (c,d) hx
      refine ⟨⟨c,hc,f x.1+p,add_mem (hf ▸ ⟨x.1,rfl⟩) hp,add_assoc ..⟩,
        ⟨d,hd,g x.2+p,add_mem (hg ▸ ⟨x.2,rfl⟩) hq,?_⟩⟩
      simp only
      rw [h0,add_assoc]

/-- Inclusion and exclusion over a finite list of modules. -/
theorem union_quasi (n : ℕ) : ∀ Z : Fin n → Set (Vec ι), (∀ i, Module (Z i)) →
    (∀ i, Thin w (Z i)) → IsQuasi (count w (⋃ i, Z i)) := by
  induction n with
  | zero =>
    intro Z _ _
    refine IsQuasi.zero.congr (.of_forall fun k => ?_)
    simp [count,slice]
  | succ n ih =>
    intro Z hZ hT
    let A := ⋃ i : Fin n, Z i.castSucc
    let B := Z (Fin.last n)
    have hA : IsQuasi (count w A) := ih _ (fun i => hZ _) (fun i => hT _)
    have hI : IsQuasi (count w (A ∩ B)) := by
      rw [show A ∩ B = ⋃ i : Fin n, Z i.castSucc ∩ B from Set.iUnion_inter ..]
      exact ih _ (fun i => (hZ _).inter (hZ _)) (fun i => (hT _).sub Set.inter_subset_left)
    have e : (⋃ i, Z i) = A ∪ B := by
      ext y
      simp only [Set.mem_iUnion,Set.mem_union,A,B]
      constructor
      · rintro ⟨i,hi⟩
        induction i using Fin.lastCases with
        | last => exact .inr hi
        | cast i => exact .inl ⟨i,hi⟩
      · rintro (⟨i,hi⟩|hi)
        · exact ⟨_,hi⟩
        · exact ⟨_,hi⟩
    have thA : Thin w A := fun k => by
      have : slice w A k = ⋃ i : Fin n, slice w (Z i.castSucc) k := by
        ext y; simp [slice,A]
      rw [this]
      exact Set.finite_iUnion fun i => hT _ k
    refine ((hA.add ((hZ _).quasi (hT (Fin.last n)))).sub hI).congr (.of_forall fun k => ?_)
    have s1 : slice w (A ∪ B) k = slice w A k ∪ slice w B k := by
      ext y; simp only [slice,Set.mem_union,Set.mem_ofPred_eq]; tauto
    have s2 : slice w (A ∩ B) k = slice w A k ∩ slice w B k := by
      ext y; simp only [slice,Set.mem_inter_iff,Set.mem_ofPred_eq]; tauto
    have := Set.ncard_union_add_ncard_inter (slice w A k) (slice w B k) (thA k) (hT _ k)
    rw [e]
    unfold count
    rw [s1,s2]
    have : ((slice w A k ∪ slice w B k).ncard : ℚ) + (slice w A k ∩ slice w B k).ncard =
      (slice w A k).ncard + (slice w B k).ncard := by exact_mod_cast this
    linarith

/-- The slices of a semilinear set, if finite, are counted by a quasi-polynomial. -/
theorem semilinear_quasi (h : IsSemilinearSet Y) (fin : Thin w Y) : IsQuasi (count w Y) := by
  obtain ⟨S,hS,hL,rfl⟩ := h
  obtain ⟨n,Z,_,rfl⟩ := Set.Finite.fin_param hS
  have : ⋃₀ Set.range Z = ⋃ i, Z i := Set.sUnion_range Z
  rw [this] at fin ⊢
  refine union_quasi n Z (fun i => ?_) fun i => fin.sub (Set.subset_iUnion Z i)
  obtain ⟨a,P,hP,e⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp (hL _ (Set.mem_range_self i))
  refine ⟨P,hP,{a},?_⟩
  rw [e]
  ext y
  simp [Set.mem_vadd_set,eq_comm]

end CubeSections.Quasi
