module

public import Review.CliqueMoreProof.StepsCore

@[expose] public section
/-!
# One block: addresses, the cliques through a selector, and one data bit
-/
noncomputable section
namespace FiniteMath.Verification.CliqueSteps
open Finset
open scoped Classical

variable {C D X Y : Type} {a b g m t ℓ : ℕ}

/-! ## Addresses -/

lemma address_same (ℓ g r : ℕ) : address ℓ g r = CliqueCounts.Addresses.address ℓ g r := by
  ext (i|⟨j,b⟩) <;> simp [address,CliqueCounts.Addresses.address,zeros,CliqueCounts.Addresses.zeros]

lemma weight_same (x : Names ℓ g) : weight x = CliqueCounts.Addresses.weigh x := by
  rcases x with i|p <;> rfl

theorem apart_addresses (room : ℓ + 1 ≤ 2^g) (r r' : Fin (2^ℓ))
    (h : address ℓ g r ⊆ address ℓ g r') : r = r' := by
  rw [address_same,address_same] at h
  exact CliqueCounts.Addresses.incomparable room r r' h

lemma weight_compl (S : Finset (Names ℓ g)) :
    ∑ x ∈ Sᶜ, weight x = ∑ x, if x ∈ S then 0 else weight x := by
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S) (fun x => if x ∈ S then 0 else weight x)]
  have z : (∑ x with x ∈ S, if x ∈ S then 0 else weight x) = 0 :=
    sum_eq_zero fun x hx => ite_eq_left (mem_filter.mp hx).2
  rw [z,zero_add]
  refine sum_congr (by ext; simp) fun x hx => ?_
  simp [(mem_filter.mp hx).2]

theorem missing (r : Fin (2^ℓ)) : ∑ x ∈ (address ℓ g r)ᶜ, weight x = r.val + g := by
  rw [weight_compl,← CliqueCounts.Addresses.missing_count ℓ g r]
  refine sum_congr rfl fun x _ => ?_
  rw [address_same,weight_same]

lemma address_eq {r : ℕ} {T : Finset (Names 2 2)}
    (h : ∀ x : Names 2 2, x ∈ T ↔ match x with
      | .inl i => r.testBit i.val = false
      | .inr (j, b) => (#(zeros 2 r)).testBit j = b) : address 2 2 r = T := by
  ext x
  rw [h]
  rcases x with i|⟨j,b⟩ <;> simp [address,zeros]

theorem table :
    (address 2 2 0 = {.inl 0, .inl 1, .inr (1, true), .inr (0, false)} ∧
      ∑ x ∈ (address 2 2 0)ᶜ, weight x = 0 + 2) ∧
    (address 2 2 1 = {.inl 1, .inr (1, false), .inr (0, true)} ∧
      ∑ x ∈ (address 2 2 1)ᶜ, weight x = 1 + 2) ∧
    (address 2 2 2 = {.inl 0, .inr (1, false), .inr (0, true)} ∧
      ∑ x ∈ (address 2 2 2)ᶜ, weight x = 2 + 2) ∧
    (address 2 2 3 = {.inr (1, false), .inr (0, false)} ∧
      ∑ x ∈ (address 2 2 3)ᶜ, weight x = 3 + 2) := by
  have z0 : #(zeros 2 0) = 2 := by decide
  have z1 : #(zeros 2 1) = 1 := by decide
  have z2 : #(zeros 2 2) = 1 := by decide
  have z3 : #(zeros 2 3) = 0 := by decide
  refine ⟨⟨address_eq ?_,missing (0 : Fin (2^2))⟩,⟨address_eq ?_,missing (1 : Fin (2^2))⟩,
    ⟨address_eq ?_,missing (2 : Fin (2^2))⟩,address_eq ?_,missing (3 : Fin (2^2))⟩
  · rw [z0]
    rintro (i|⟨j,b⟩)
    · fin_cases i <;> decide
    · fin_cases j <;> cases b <;> decide
  · rw [z1]
    rintro (i|⟨j,b⟩)
    · fin_cases i <;> decide
    · fin_cases j <;> cases b <;> decide
  · rw [z2]
    rintro (i|⟨j,b⟩)
    · fin_cases i <;> decide
    · fin_cases j <;> cases b <;> decide
  · rw [z3]
    rintro (i|⟨j,b⟩)
    · fin_cases i <;> decide
    · fin_cases j <;> cases b <;> decide

/-! ## Sizes and places -/

theorem sizes (low : g ≤ a) (ht : 1 ≤ t) :
    Fintype.card (Group a ℓ t g) = a + (t+1) * 2^ℓ + g - 1 ∧
    (Nonempty (Group a ℓ t g ↪ Fin m) ↔ a + (t+1) * 2^ℓ + g - 1 ≤ m) ∧
    Fintype.card (Block ℓ t g) = ℓ + 2*g + t := by
  have size : Fintype.card (Group a ℓ t g) = a + (t+1) * 2^ℓ + g - 1 := by
    have total := CliqueCounts.Addresses.total_weight ℓ g
    have w : ∑ x : Names ℓ g, weight x = ∑ x, CliqueCounts.Addresses.weigh x :=
      sum_congr rfl fun x _ => weight_same x
    simp only [Group,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    rw [w,Nat.sub_mul,one_mul,add_mul,one_mul]
    have h := Nat.le_mul_of_pos_left (2^ℓ) ht
    omega
  refine ⟨size,?_,?_⟩
  · rw [Function.Embedding.nonempty_iff_card_le,size,Fintype.card_fin]
  · simp [Block,Names]
    omega

theorem fill (a ℓ t : ℕ) :
    (∀ (i j : Fin t) (r s : Fin (2^ℓ)), place a i r = place a j s → i = j ∧ r = s) ∧
    ∀ p, (∃ (i : Fin t) (r : Fin (2^ℓ)), place a i r = p) ↔ a ≤ p ∧ p < a + t * 2^ℓ := by
  constructor
  · intro i j r s h
    refine CliqueCounts.Addresses.position_eq.mp ?_
    unfold place at h
    unfold CliqueCounts.Addresses.position
    omega
  · intro p
    constructor
    · rintro ⟨i,r,rfl⟩
      have h := Nat.mul_le_mul_right (2^ℓ) (show i.val+1 ≤ t by omega)
      rw [add_mul] at h
      unfold place
      omega
    · rintro ⟨h,h'⟩
      refine ⟨⟨(p-a)/2^ℓ,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)⟩,
        ⟨(p-a)%2^ℓ,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,?_⟩
      have := Nat.div_add_mod' (p-a) (2^ℓ)
      simp only [place]
      omega

/-! ## Cliques and selectors -/

theorem one_selector (f : Group a ℓ t g ↪ C) (c c' : Fin t → Fin (2^ℓ) → Bool)
    (S : Set (C ⊕ Block ℓ t g)) :
    ((withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S →
      ∀ i j, Sum.inr (.inl i) ∈ S → Sum.inr (.inl j) ∈ S → i = j) ∧
    ((∀ i, Sum.inr (.inl i) ∉ S) →
      ((withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S ↔
        (withCore (blockEdges ℓ t g) (blockSees f c')).IsClique S)) := by
  constructor
  · intro h i j hi hj
    by_contra ne
    exact h hi hj (fun e => ne (Sum.inl.inj (Sum.inr.inj e)))
  · intro none
    have half (c c' : Fin t → Fin (2^ℓ) → Bool)
        (h : (withCore (blockEdges ℓ t g) (blockSees f c)).IsClique S) :
        (withCore (blockEdges ℓ t g) (blockSees f c')).IsClique S := by
      have name (v x) (hs : blockSees f c v (.inr x)) : blockSees f c' v (.inr x) := by
        obtain ⟨d,e,hd⟩ := hs
        refine ⟨d,e,?_⟩
        rcases d with d|d|d <;> exact hd
      rintro (v|i|x) hx (w|j|y) hy ne
      · exact h hx hy ne
      · exact (none j hy).elim
      · exact name v y (h hx hy ne)
      · exact (none i hx).elim
      · exact (none i hx).elim
      · exact (none i hx).elim
      · exact name w x (h hx hy ne)
      · exact (none j hy).elim
      · exact h hx hy ne
    exact ⟨half c c',half c' c⟩

lemma cut {n k : ℕ} (h : k ≤ n) : (∑ d : Fin n, if d.val < k then 1 else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0),← card_filter]
  have he : (range n).filter (· < k) = range k := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun hi => hi.trans_le h
  rw [he,card_range]

/-- Group vertices that see selector `i` and all of `S`. -/
lemma groups_count (c : Fin t → Fin (2^ℓ) → Bool) (i : Fin t) (S : Finset (Names ℓ g)) :
    #(univ.filter fun d : Group a ℓ t g => groupSees c d (.inl i) ∧ ∀ x ∈ S, groupSees c d (.inr x)) =
      missed a i S + #(univ.filter fun r : Fin (2^ℓ) => S ⊆ address ℓ g r ∧ c i r = true) := by
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,missed,weight_compl,add_assoc]
  refine congrArg₂ (·+·) ?_ (congrArg₂ (·+·) ?_ ?_)
  · rw [← cut (n := a-g+(t-1)*2^ℓ) (Nat.add_le_add_left
      (Nat.mul_le_mul_right (2^ℓ) (show i.val ≤ t-1 by omega)) (a-g))]
    refine sum_congr rfl fun d _ => ?_
    simp [groupSees]
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [groupSees,hx]
  · rw [card_filter]
    refine sum_congr rfl fun r _ => ?_
    simp [groupSees,subset_iff,and_comm]

theorem through_selector [Fintype C] (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool)
    (i : Fin t) (S : Finset (Names ℓ g)) :
    #(univ.filter fun T : Finset (C ⊕ Block ℓ t g) =>
      (withCore (blockEdges ℓ t g) (blockSees f c)).IsClique (T : Set (C ⊕ Block ℓ t g)) ∧
        Sum.inr (.inl i) ∈ T ∧ ∀ x, Sum.inr (.inr x) ∈ T ↔ x ∈ S) =
      2^(missed a i S + #(univ.filter fun r : Fin (2^ℓ) => S ⊆ address ℓ g r ∧ c i r = true)) := by
  let A : Finset (Block ℓ t g) := ({i} : Finset (Fin t)).disjSum S
  have clique : (blockEdges ℓ t g).IsClique (A : Set (Block ℓ t g)) := by
    rintro (j|x) hx (k|y) hy ne
    · have hx := mem_singleton.mp (inl_mem_disjSum.mp hx)
      have hy := mem_singleton.mp (inl_mem_disjSum.mp hy)
      exact ne (by rw [hx,hy])
    · trivial
    · trivial
    · exact fun e => ne (congrArg _ e)
  have h := fibre (blockEdges ℓ t g) (blockSees f c) A clique
  rw [← groups_count,← card_map f]
  refine Eq.trans (card_congr fun T => and_congr_right fun hT => ?_) (h.trans (congrArg (2^·) ?_))
  · constructor
    · rintro ⟨hi,hS⟩ (j|x)
      · rw [inl_mem_disjSum,mem_singleton]
        exact ⟨fun hj => (one_selector f c c _).1 hT _ _ hj hi,fun e => e ▸ hi⟩
      · rw [inr_mem_disjSum]; exact hS x
    · intro hA
      exact ⟨(hA (.inl i)).mpr (inl_mem_disjSum.mpr (mem_singleton_self i)),
        fun x => (hA (.inr x)).trans inr_mem_disjSum⟩
  · congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hv
      obtain ⟨d,e,hd⟩ := hv (.inl i) (inl_mem_disjSum.mpr (mem_singleton_self i))
      refine ⟨d,⟨hd,fun x hx => ?_⟩,e⟩
      obtain ⟨d',e',hd'⟩ := hv (.inr x) (inr_mem_disjSum.mpr hx)
      rwa [f.injective (e'.trans e.symm)] at hd'
    · rintro ⟨d,⟨hi,hS⟩,e⟩ (j|x) hx
      · rw [mem_singleton.mp (inl_mem_disjSum.mp hx)]
        exact ⟨d,e,hi⟩
      · exact ⟨d,e,hS x (inr_mem_disjSum.mp hx)⟩

/-! ## One data bit -/

/-- The set of local places with bit one. -/
def bits (c : Fin t → Fin (2^ℓ) → Bool) : Finset ℕ :=
  (univ.filter fun p : Fin t × Fin (2^ℓ) => c p.1 p.2 = true).image
    fun p => CliqueCounts.Addresses.position p.1 p.2

lemma mem_bits (c : Fin t → Fin (2^ℓ) → Bool) (i : Fin t) (r : Fin (2^ℓ)) :
    CliqueCounts.Addresses.position i r ∈ bits c ↔ c i r = true := by
  unfold bits
  rw [mem_image]
  constructor
  · rintro ⟨⟨j,s⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := CliqueCounts.Addresses.position_eq.mp e
    simpa using h
  · exact fun h => ⟨(i,r),by simpa using h,rfl⟩

lemma bits_on (c : Fin t → Fin (2^ℓ) → Bool) (i : Fin t) (r : Fin (2^ℓ)) :
    bits (turnOn c i r) = insert (CliqueCounts.Addresses.position i r) (bits c) := by
  ext p
  rw [mem_insert]
  constructor
  · intro h
    obtain ⟨⟨j,s⟩,k,rfl⟩ := mem_image.mp h
    have h : turnOn c i r j s = true := by simpa using k
    unfold turnOn at h
    split at h
    next e => left; rw [e.1,e.2]
    next => right; exact (mem_bits c j s).mpr h
  · rintro (rfl|h)
    · rw [mem_bits]; simp [turnOn]
    · obtain ⟨⟨j,s⟩,k,rfl⟩ := mem_image.mp h
      rw [mem_bits]
      have h : c j s = true := by simpa using k
      simp [turnOn,h]

/-- The groups in the form of the library. -/
def regroup (room : ℓ < 2^g) :
    Group a ℓ t g ≃ (CliqueCounts.Addresses.binary ℓ g room).Local a t :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr
    (Equiv.sigmaCongrRight fun x => finCongr (weight_same x)) (Equiv.refl _))

lemma link_same (room : ℓ < 2^g) (c : Fin t → Fin (2^ℓ) → Bool) (d : Group a ℓ t g)
    (x : Block ℓ t g) : groupSees c d x ↔
      ((CliqueCounts.Addresses.binary ℓ g room).block a t (bits c)).link (regroup room d) x := by
  rcases d with d|d|r <;> rcases x with i|x
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact (mem_bits c i r).symm
  · change x ∈ address ℓ g r ↔ x ∈ CliqueCounts.Addresses.address ℓ g r
    rw [address_same]

lemma block_count (room : ℓ < 2^g) [Fintype C] (f : Group a ℓ t g ↪ C)
    (c : Fin t → Fin (2^ℓ) → Bool) :
    meeting (blockEdges ℓ t g) (blockSees f c) + 2^Fintype.card (Group a ℓ t g) =
      #(CliqueCounts.cliques (CliqueCounts.partGraph
        ((CliqueCounts.Addresses.binary ℓ g room).block a t (bits c)))) := by
  let P := (CliqueCounts.Addresses.binary ℓ g room).block a t (bits c)
  have e : meeting (blockEdges ℓ t g) (blockSees f c) = meeting P.edges P.link := by
    rw [← enlarge_core ((regroup room).symm.toEmbedding.trans f) P.edges P.link]
    refine congrArg₂ meeting ?_ ?_
    · ext (i|x) (j|y) <;> rfl
    · funext v x
      apply propext
      constructor
      · rintro ⟨d,rfl,h⟩
        exact ⟨regroup room d,by simp,(link_same room c d x).mp h⟩
      · rintro ⟨d,rfl,h⟩
        exact ⟨(regroup room).symm d,rfl,(link_same room c _ x).mpr (by simpa using h)⟩
  have k := (count_part P.edges P.link).symm.trans (count_core P.edges P.link)
  rw [e,Fintype.card_congr (regroup (a := a) (t := t) room),add_comm]
  exact k.symm

theorem toggle_block (room : ℓ + 1 ≤ 2^g) (low : g ≤ a) [Fintype C] (f : Group a ℓ t g ↪ C)
    (c : Fin t → Fin (2^ℓ) → Bool) (i : Fin t) (r : Fin (2^ℓ)) (off : c i r = false) :
    meeting (blockEdges ℓ t g) (blockSees f (turnOn c i r)) ≡
      meeting (blockEdges ℓ t g) (blockSees f c) + 2^place a i r [MOD 2^(place a i r + 1)] := by
  have h := ((CliqueCounts.Addresses.binary ℓ g room).edge low i r (bits c)
    (by rw [mem_bits,off]; simp)).toggle
  rw [← bits_on,← block_count room f,← block_count room f] at h
  rw [show a + CliqueCounts.Addresses.position i r = place a i r by
    unfold place CliqueCounts.Addresses.position; omega,add_right_comm] at h
  exact Nat.ModEq.add_right_cancel' _ h

theorem one_edge (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool) (i : Fin t)
    (r : Fin (2^ℓ)) (off : c i r = false) :
    (∀ v x, blockSees f (turnOn c i r) v x ↔
      blockSees f c v x ∨ (v = f (.inr (.inr r)) ∧ x = .inl i)) ∧
    ¬blockSees f c (f (.inr (.inr r))) (.inl i) := by
  constructor
  · intro v x
    constructor
    · rintro ⟨d,rfl,h⟩
      rcases d with d|d|s
      · exact .inl ⟨_,rfl,by rcases x with j|x <;> exact h⟩
      · exact .inl ⟨_,rfl,by rcases x with j|x <;> exact h⟩
      rcases x with j|x
      · have h : turnOn c i r j s = true := h
        unfold turnOn at h
        split at h
        next e => right; rw [e.1,e.2]; exact ⟨rfl,rfl⟩
        next => exact .inl ⟨_,rfl,h⟩
      · exact .inl ⟨_,rfl,h⟩
    · rintro (⟨d,rfl,h⟩|⟨rfl,rfl⟩)
      · refine ⟨d,rfl,?_⟩
        rcases d with d|d|s <;> rcases x with j|x <;> try exact h
        have h : c j s = true := h
        change turnOn c i r j s = true
        simp [turnOn,h]
      · exact ⟨_,rfl,by change turnOn c i r i r = true; simp [turnOn]⟩
  · rintro ⟨d,e,h⟩
    rw [f.injective e] at h
    have h : c i r = true := h
    rw [off] at h
    cases h

theorem toggle_whole [Fintype C] [Fintype Y] (room : ℓ + 1 ≤ 2^g) (low : g ≤ a)
    (f : Group a ℓ t g ↪ C) (c : Fin t → Fin (2^ℓ) → Bool) (F : SimpleGraph Y)
    (other : C → Y → Prop) (i : Fin t) (r : Fin (2^ℓ)) (off : c i r = false) :
    cliqueCount (withCore (blockEdges ℓ t g ⊕g F)
        fun v => Sum.elim (blockSees f (turnOn c i r) v) (other v)) ≡
      cliqueCount (withCore (blockEdges ℓ t g ⊕g F)
        fun v => Sum.elim (blockSees f c v) (other v)) + 2^place a i r
      [MOD 2^(place a i r + 1)] := by
  rw [count_core,count_core,add_blocks,add_blocks,add_assoc,
    add_right_comm (meeting _ (blockSees f c))]
  exact ((toggle_block room low f c i r off).add_right _).add_left _

/-! ## Residues -/

lemma below_all (w : Finset (Fin b)) : below w b = w := by
  ext p; simp [below]

/-- Bits at places `p` and above add multiples of `2^p`. -/
lemma upper_bits {N : Finset (Fin b) → ℕ} (h : Toggles N) (p : ℕ) (w u : Finset (Fin b))
    (hu : ∀ q ∈ u, p ≤ q.val) (apart : ∀ q ∈ u, q ∉ w) : N (w ∪ u) ≡ N w [MOD 2^p] := by
  induction u using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert q u hq ih =>
    have le := hu q (mem_insert_self q u)
    have k := h (w ∪ u) q (by simp [hq,apart q (mem_insert_self q u)])
    rw [union_insert]
    refine (k.of_dvd (pow_dvd_pow 2 (by omega))).trans ?_
    have zero : 2^q.val ≡ 0 [MOD 2^p] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 le)
    simpa using (ih (fun x hx => hu x (mem_insert_of_mem hx))
      (fun x hx => apart x (mem_insert_of_mem hx))).add zero

lemma lower {N : Finset (Fin b) → ℕ} (h : Toggles N) (p : ℕ) (w : Finset (Fin b)) :
    N w ≡ N (below w p) [MOD 2^p] := by
  have e : below w p ∪ w.filter (fun q => ¬q.val < p) = w := filter_union_filter_not_eq _ _
  have k := upper_bits h p (below w p) (w.filter fun q => ¬q.val < p)
    (fun q hq => not_lt.mp (mem_filter.mp hq).2)
    (fun q hq hq' => (mem_filter.mp hq).2 (mem_filter.mp hq').2)
  rwa [e] at k

lemma below_succ (w : Finset (Fin b)) (p : Fin b) :
    below w (p.val+1) = if p ∈ w then insert p (below w p) else below w p := by
  ext q
  split
  next hp =>
    simp only [below,mem_filter,mem_insert,Fin.ext_iff]
    constructor
    · rintro ⟨hq,l⟩
      by_cases e : q.val = p.val
      · exact .inl e
      · exact .inr ⟨hq,by omega⟩
    · rintro (e|⟨hq,l⟩)
      · obtain rfl := Fin.ext e
        exact ⟨hp,by omega⟩
      · exact ⟨hq,by omega⟩
  next hp =>
    simp only [below,mem_filter]
    refine and_congr_right fun hq => ?_
    have : q.val ≠ p.val := fun e => hp (Fin.ext e ▸ hq)
    omega

lemma not_both {p x y : ℕ} (h : x ≡ y [MOD 2^(p+1)]) (k : x + 2^p ≡ y [MOD 2^(p+1)]) : False := by
  have e : 2^p ≡ 0 [MOD 2^(p+1)] := Nat.ModEq.add_left_cancel' x (k.trans h.symm)
  have := Nat.le_of_dvd (Nat.two_pow_pos p) (Nat.modEq_zero_iff_dvd.mp e)
  have := Nat.two_pow_pos p
  rw [pow_succ] at *
  omega

theorem greedy {N : Finset (Fin b) → ℕ} (h : Toggles N) (y : ℕ) (w : Finset (Fin b)) :
    N w ≡ y [MOD 2^b] ↔ ∀ p : Fin b, p ∈ w ↔ ¬N (below w p) ≡ y [MOD 2^(p.val+1)] := by
  have outside (p : Fin b) : p ∉ below w p := by simp [below]
  constructor
  · intro hw p
    have k := (lower h (p.val+1) w).symm.trans (hw.of_dvd (pow_dvd_pow 2 p.isLt))
    rw [below_succ] at k
    split at k
    next hp => exact ⟨fun _ e => not_both e ((h _ p (outside p)).symm.trans k),fun _ => hp⟩
    next hp => exact ⟨fun a => (hp a).elim,fun a => (a k).elim⟩
  · intro hw
    have k : ∀ n ≤ b, N (below w n) ≡ y [MOD 2^n] := by
      intro n
      induction n with
      | zero => intro _; simp [Nat.ModEq,Nat.mod_one]
      | succ n ih =>
        intro hn
        have ih := ih (by omega)
        let p : Fin b := ⟨n,hn⟩
        have step := below_succ w p
        change below w (n+1) = _ at step
        rw [step]
        split
        next hp =>
          rcases CliqueCounts.next_bit (Nat.two_pow_pos _) ih with e|e
          · exact (((hw p).mp hp) (by rwa [← pow_succ] at e)).elim
          · exact (h _ p (outside p)).trans (by rwa [← pow_succ] at e)
        next hp =>
          by_contra e
          exact hp ((hw p).mpr e)
    simpa [below_all] using k b le_rfl

theorem all_residues {N : Finset (Fin b) → ℕ} (h : Toggles N) (y : ℕ) :
    ∃! w, N w ≡ y [MOD 2^b] := by
  have ex : ∀ n ≤ b, ∃ w : Finset (Fin b), (∀ q ∈ w, q.val < n) ∧ N w ≡ y [MOD 2^n] := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅,by simp,by simp [Nat.ModEq,Nat.mod_one]⟩
    | succ n ih =>
      intro hn
      obtain ⟨w,hw,e⟩ := ih (by omega)
      rcases CliqueCounts.next_bit (Nat.two_pow_pos _) e with e|e
      · exact ⟨w,fun q hq => (hw q hq).trans (by omega),by rwa [← pow_succ] at e⟩
      · refine ⟨insert ⟨n,hn⟩ w,fun q hq => ?_,?_⟩
        · rcases mem_insert.mp hq with rfl|hq
          · exact Nat.lt_succ_self n
          · exact (hw q hq).trans (by omega)
        · rw [← pow_succ] at e
          exact (h w ⟨n,hn⟩ fun hm => absurd (hw _ hm) (lt_irrefl _)).trans e
  obtain ⟨w,_,hw⟩ := ex b le_rfl
  refine ⟨w,hw,fun w' hw' => ?_⟩
  have a := (greedy h y w).mp hw
  have a' := (greedy h y w').mp hw'
  have same : ∀ n, ∀ p : Fin b, p.val = n → (p ∈ w' ↔ p ∈ w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro p rfl
      have e : below w' p = below w p := by
        ext q
        simp only [below,mem_filter]
        exact and_congr_left fun l => ih q.val l q rfl
      rw [a,a',e]
  ext p
  exact same _ p rfl

theorem agree {N : Finset (Fin b) → ℕ} (h : Toggles N) (p : ℕ) (w w' : Finset (Fin b))
    (e : below w p = below w' p) : N w ≡ N w' [MOD 2^p] :=
  (lower h p w).trans (by rw [e]; exact (lower h p w').symm)

end FiniteMath.Verification.CliqueSteps
end
