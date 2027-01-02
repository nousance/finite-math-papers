module

public import Review.CorankFiniteProof.Field

@[expose] public section

/-! # The lower bound -/

noncomputable section
namespace CorankFinite

open Finset Matrix
open scoped Classical

variable {M N j n : ℕ}

def tp (x : Tab M N) : Tab N M := fun k i => x i k

theorem re_tp (x : Tab M N) : re (tp x) = (re x).transpose := rfl

theorem tp_inj : Function.Injective (tp : Tab M N → Tab N M) := fun _ _ h =>
  funext fun i => funext fun k => congrFun (congrFun h k) i

theorem LIs_closed : ∀ V ∈ LIs n j, ∀ σ : Equiv.Perm (Fin j), V ∘ σ ∈ LIs n j := fun _ hV σ =>
  mem_LIs.2 ((mem_LIs.1 hV).comp σ σ.injective)

theorem LIs_inj : ∀ V ∈ LIs n j, Function.Injective V := fun _ hV => (mem_LIs.1 hV).injective

theorem LIs_nz : ∀ V ∈ LIs n j, ∀ c, V c ≠ 0 := fun _ hV c => (mem_LIs.1 hV).ne_zero c

/-- Tables whose nonzero rows form `j` classes, independent modulo two. -/
def Rw (M N j : ℕ) : Finset (Tab M N) := fam M (LIs N j)

/-- The same for the columns. -/
def Cl (M N j : ℕ) : Finset (Tab M N) := univ.filter fun x => tp x ∈ Rw N M j

theorem Rw_card (M N j : ℕ) :
    #(Rw M N j) = Nat.stirlingSecond (M+1) (j+1) * ∏ i ∈ range j, (2^N - 2^i) := by
  rw [Rw, fam_card LIs_closed LIs_inj LIs_nz, LIs_card]

theorem tp_card (Q : Finset (Tab N M)) : #(univ.filter fun x : Tab M N => tp x ∈ Q) = #Q := by
  refine card_bij (fun x _ => tp x) (fun x hx => (mem_filter.1 hx).2) (fun _ _ _ _ h => tp_inj h)
    fun y hy => ⟨tp y, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩

theorem Cl_card (M N j : ℕ) :
    #(Cl M N j) = Nat.stirlingSecond (N+1) (j+1) * ∏ i ∈ range j, (2^M - 2^i) := by
  rw [Cl, tp_card, Rw_card]

theorem Rw_rank {x : Tab M N} (hx : x ∈ Rw M N j) : (re x).rank = j := by
  obtain ⟨f, hf, V, hV, rfl⟩ := mem_fam.1 hx
  have cf := (mem_filter.1 hf).2
  have li := real_li (mem_LIs.1 hV)
  have c := finrank_span_eq_card li
  rw [Fintype.card_fin] at c
  rw [← Matrix.finrank_span_range_row]
  have q : Submodule.span ℝ (Set.range (re (fill f V)).row) = Submodule.span ℝ (Set.range (re V)) := ?_
  · rw [q]; exact c
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨i, rfl⟩
    cases h : f i with
    | none =>
      have : (re (fill f V)).row i = 0 := by
        funext k
        change ((fill f V i k).val : ℝ) = 0
        rw [fill_none h, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
      rw [this]; exact zero_mem _
    | some a =>
      refine Submodule.subset_span ⟨a, ?_⟩
      funext k
      change ((V a k).val : ℝ) = ((fill f V i k).val : ℝ)
      rw [fill_some h]
  · rintro _ ⟨a, rfl⟩
    obtain ⟨i, hi⟩ := cf a
    refine ⟨i, funext fun k => ?_⟩
    change ((fill f V i k).val : ℝ) = ((V a k).val : ℝ)
    rw [fill_some hi]

theorem Cl_rank {x : Tab M N} (hx : x ∈ Cl M N j) : (re x).rank = j := by
  have := Rw_rank (mem_filter.1 hx).2
  rwa [re_tp, Matrix.rank_transpose] at this

theorem li_iff {V : Tab j n} : LinearIndependent (ZMod 2) V ↔
    ∀ l : Fin j → ZMod 2, (∀ k, ∑ a, l a * V a k = 0) → ∀ a, l a = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun l => imp_congr ?_ Iff.rfl
  constructor
  · intro h k
    have := congrFun h k
    rw [Finset.sum_apply] at this
    exact this
  · intro h
    funext k
    rw [Finset.sum_apply]
    exact h k

/-- The lists on which both descriptions agree. -/
def Q2 (N j : ℕ) : Finset (Tab j N) := univ.filter fun V => tp V ∈ fam N (LIs j j)

theorem Q2_li : ∀ V ∈ Q2 N j, V ∈ LIs N j := by
  intro V hV
  obtain ⟨g, hg, W, hW, e⟩ := mem_fam.1 (mem_filter.1 hV).2
  have cg := (mem_filter.1 hg).2
  refine mem_LIs.2 (li_iff.2 fun l h => ?_)
  have hW := mem_LIs.1 hW
  have hc : ∀ c, ∑ a, W c a * l a = 0 := fun c => by
    obtain ⟨k, hk⟩ := cg c
    rw [← h k]
    refine sum_congr rfl fun a _ => ?_
    have : V a k = W c a := by
      have := congrFun (congrFun e k) a
      rw [fill_some hk] at this
      exact this
    rw [this, mul_comm]
  have u : IsUnit (Matrix.of W) := Matrix.linearIndependent_row_iff_isUnit.1 hW
  have z : Matrix.of W *ᵥ l = Matrix.of W *ᵥ 0 := by
    rw [mulVec_zero]; exact funext hc
  exact congrFun (Matrix.mulVec_injective_of_isUnit u z)

theorem inter (M N j : ℕ) : Rw M N j ∩ Cl M N j = fam M (Q2 N j) := by
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨f, hf, V, hV, ex⟩ := mem_fam.1 h1
    obtain ⟨g, hg, W, hW, ey⟩ := mem_fam.1 (mem_filter.1 h2).2
    have cf := (mem_filter.1 hf).2
    have cg := (mem_filter.1 hg).2
    choose p hp using cf
    choose q hq using cg
    refine mem_fam.2 ⟨f, hf, V, mem_filter.2 ⟨mem_univ _, mem_fam.2 ⟨g, hg, fun c a => W c (p a),
      mem_LIs.2 (li_iff.2 fun l h => li_iff.1 (mem_LIs.1 hW) l fun i => ?_), ?_⟩⟩, ex⟩
    · have col (c) : W c i = x i (q c) := by
        have := congrFun (congrFun ey (q c)) i
        rw [fill_some (hq c)] at this
        exact this.symm
      have colp (c a) : W c (p a) = V a (q c) := by
        have h1 := congrFun (congrFun ey (q c)) (p a)
        rw [fill_some (hq c)] at h1
        have h2 := congrFun (congrFun ex (p a)) (q c)
        rw [fill_some (hp a)] at h2
        exact h1.symm.trans h2
      cases hi : f i with
      | none =>
        refine sum_eq_zero fun c _ => ?_
        rw [col, ex, fill_none hi, Pi.zero_apply, mul_zero]
      | some a =>
        rw [← h a]
        refine sum_congr rfl fun c _ => ?_
        rw [col, ex, fill_some hi, colp]
    · funext k a
      have h2 := congrFun (congrFun ex (p a)) k
      rw [fill_some (hp a)] at h2
      change V a k = _
      rw [← h2]
      have h1 := congrFun (congrFun ey k) (p a)
      change x (p a) k = _ at h1
      rw [h1]
      cases hk : g k with
      | none => rw [fill_none hk, fill_none hk]; rfl
      | some c => rw [fill_some hk, fill_some hk]
  · intro h
    obtain ⟨f, hf, V, hV, ex⟩ := mem_fam.1 h
    refine ⟨mem_fam.2 ⟨f, hf, V, Q2_li V hV, ex⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    obtain ⟨g, hg, W, hW, e⟩ := mem_fam.1 (mem_filter.1 hV).2
    have cf := (mem_filter.1 hf).2
    choose p hp using cf
    refine mem_fam.2 ⟨g, hg, fun c i => (f i).elim 0 (W c), mem_LIs.2 (li_iff.2 fun l h =>
      li_iff.1 (mem_LIs.1 hW) l fun a => ?_), ?_⟩
    · rw [← h (p a)]
      refine sum_congr rfl fun c _ => ?_
      rw [hp a]; rfl
    · funext k i
      change x i k = _
      rw [ex]
      cases hi : f i with
      | none =>
        rw [fill_none hi]
        cases hk : g k with
        | none => rw [fill_none hk]; rfl
        | some c => rw [fill_some hk]; simp [hi]
      | some a =>
        rw [fill_some hi]
        have := congrFun (congrFun e k) a
        change V a k = _ at this
        rw [this]
        cases hk : g k with
        | none => rw [fill_none hk, fill_none hk]; rfl
        | some c => rw [fill_some hk, fill_some hk]; simp [hi]

theorem Q2_closed : ∀ V ∈ Q2 N j, ∀ σ : Equiv.Perm (Fin j), V ∘ σ ∈ Q2 N j := by
  intro V hV σ
  obtain ⟨g, hg, W, hW, e⟩ := mem_fam.1 (mem_filter.1 hV).2
  refine mem_filter.2 ⟨mem_univ _, mem_fam.2 ⟨g, hg, fun c a => W c (σ a), mem_LIs.2
    (li_iff.2 fun l h => li_iff.1 (mem_LIs.1 hW) l fun a => ?_), ?_⟩⟩
  · have := h (σ.symm a)
    simpa using this
  · funext k a
    have := congrFun (congrFun e k) (σ a)
    change V (σ a) k = _ at this
    change V (σ a) k = _
    rw [this]
    cases hk : g k with
    | none => rw [fill_none hk, fill_none hk]; rfl
    | some c => rw [fill_some hk, fill_some hk]

theorem inter_card (M N j : ℕ) : #(Rw M N j ∩ Cl M N j) = Nat.stirlingSecond (M+1) (j+1) *
    (Nat.stirlingSecond (N+1) (j+1) * ∏ i ∈ range j, (2^j - 2^i)) := by
  rw [inter, fam_card Q2_closed (fun V hV => LIs_inj V (Q2_li V hV)) (fun V hV => LIs_nz V (Q2_li V hV)),
    Q2, tp_card, fam_card LIs_closed LIs_inj LIs_nz, LIs_card]

theorem union_card (M N j : ℕ) : (#(Rw M N j ∪ Cl M N j) : ℤ) =
    #(Rw M N j) + #(Cl M N j) - #(Rw M N j ∩ Cl M N j) := by
  have := card_union_add_card_inter (Rw M N j) (Cl M N j)
  omega

theorem union_sub (M N j : ℕ) :
    Rw M N j ∪ Cl M N j ⊆ univ.filter fun x : Tab M N => (re x).rank = j := by
  intro x hx
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases mem_union.1 hx with h | h
  · exact Rw_rank h
  · exact Cl_rank h

/-! ## Rank at most two -/

theorem crit {x : Tab M N} {V : Tab j N} (li : LinearIndependent (ZMod 2) V)
    (rows : ∀ i, x i = 0 ∨ ∃ c, x i = V c) (occ : ∀ c, ∃ i, x i = V c) : x ∈ Rw M N j := by
  have hV := mem_LIs.2 li
  let f : Fin M → Option (Fin j) := fun i => if h : ∃ c, x i = V c then some h.choose else none
  have ff (i) (h : ∃ c, x i = V c) : f i = some h.choose := dite_eq_left h
  refine mem_fam.2 ⟨f, mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, V, hV, funext fun i => ?_⟩
  · obtain ⟨i, hi⟩ := occ c
    have h : ∃ c, x i = V c := ⟨c, hi⟩
    refine ⟨i, (ff i h).trans (congrArg some ?_)⟩
    exact LIs_inj V hV (h.choose_spec.symm.trans hi)
  · by_cases h : ∃ c, x i = V c
    · rw [fill_some (ff i h)]; exact h.choose_spec
    · rw [fill_none (dite_eq_right h)]
      exact (rows i).resolve_right h

theorem add_eq_zero' : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem pair_li {u v : Fin n → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) (uv : u ≠ v) :
    LinearIndependent (ZMod 2) ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rcases val_or s with rfl | rfl <;> rcases val_or t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [zero_smul, one_smul, zero_add] at h; exact absurd h hv
  · rw [zero_smul, one_smul, add_zero] at h; exact absurd h hu
  · refine absurd (funext fun k => ?_) uv
    have := congrFun h k
    simp only [one_smul, Pi.add_apply, Pi.zero_apply] at this
    exact add_eq_zero' _ _ this

theorem zero_case {x : Tab M N} (h : (re x).rank = 0) : x ∈ Rw M N 0 := by
  refine crit (V := Fin.elim0) linearIndependent_empty_type (fun i => Or.inl ?_) fun c => c.elim0
  rw [← Matrix.finrank_span_range_row, Submodule.finrank_eq_zero] at h
  have m : (re x).row i ∈ (⊥ : Submodule ℝ (Fin N → ℝ)) := h ▸ Submodule.subset_span ⟨i, rfl⟩
  have z := (Submodule.mem_bot ℝ).1 m
  funext k
  have := congrFun z k
  change ((x i k).val : ℝ) = 0 at this
  exact (ZMod.val_eq_zero _).1 (by exact_mod_cast this)

/-- The value of a bit as a real number. -/
def br (a : ZMod 2) : ℝ := (a.val : ℝ)

theorem br_zero : br 0 = 0 := by simp [br]
theorem br_one : br 1 = 1 := by rw [br, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one]
theorem br_inj : Function.Injective br := fun _ _ h => ZMod.val_injective 2 (Nat.cast_injective h)

theorem basis_rows {x : Tab M N} (h : (re x).rank = j) :
    ∃ p : Fin j → Fin M, LinearIndependent ℝ (fun a => (re x).row (p a)) ∧
      ∀ i, ∃ l : Fin j → ℝ, ∀ k, br (x i k) = ∑ a, l a * br (x (p a) k) := by
  subst h
  rw [← Matrix.finrank_span_range_row]
  obtain ⟨f, mem, sp, li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range (re x).row)
  choose p hp using mem
  refine ⟨p, by simpa only [hp] using li, fun i => ?_⟩
  have m : (re x).row i ∈ Submodule.span ℝ (Set.range f) := by
    rw [sp]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 m
  refine ⟨l, fun k => ?_⟩
  have := congrFun hl k
  rw [Finset.sum_apply] at this
  change (re x).row i k = _
  rw [← this]
  refine sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← hp]
  rfl

theorem one_case {x : Tab M N} (h : (re x).rank = 1) : x ∈ Rw M N 1 := by
  obtain ⟨p, li, comb⟩ := basis_rows h
  have nz : x (p 0) ≠ 0 := fun e => li.ne_zero 0 (by
    funext k
    change br (x (p 0) k) = 0
    rw [e, Pi.zero_apply, br_zero])
  obtain ⟨k0, hk0⟩ := Function.ne_iff.1 nz
  have one : x (p 0) k0 = 1 := (val_or _).resolve_left hk0
  refine crit (V := fun _ => x (p 0)) ?_ (fun i => ?_) fun c => ⟨p 0, rfl⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fin.sum_univ_one] at hg
    have := (smul_eq_zero.1 hg).resolve_right nz
    rw [Subsingleton.elim a 0]; exact this
  · obtain ⟨l, hl⟩ := comb i
    simp only [Fin.sum_univ_one] at hl
    have a := hl k0
    rw [one, br_one, mul_one] at a
    rcases val_or (x i k0) with z | z
    · left; funext k
      apply br_inj
      rw [hl, ← a, z, br_zero, zero_mul, Pi.zero_apply, br_zero]
    · right; refine ⟨0, funext fun k => br_inj ?_⟩
      rw [hl, ← a, z, br_one, one_mul]

theorem two_case {x : Tab M N} (h : (re x).rank = 2) : x ∈ Rw M N 2 ∪ Cl M N 2 := by
  obtain ⟨p, li, comb⟩ := basis_rows h
  set u := x (p 0) with hu
  set v := x (p 1) with hv
  have zero_row {i : Fin M} (e : x i = 0) : (re x).row i = 0 := by
    funext k
    change br (x i k) = 0
    rw [e, Pi.zero_apply, br_zero]
  have u0 : u ≠ 0 := fun e => li.ne_zero 0 (zero_row e)
  have v0 : v ≠ 0 := fun e => li.ne_zero 1 (zero_row e)
  have uv : u ≠ v := fun e => by
    have : (fun a => (re x).row (p a)) 0 = (fun a => (re x).row (p a)) 1 := by
      funext k
      change br (u k) = br (v k)
      rw [e]
    exact absurd (li.injective this) (by decide)
  have comb' (i) : ∃ s t : ℝ, ∀ k, br (x i k) = s * br (u k) + t * br (v k) := by
    obtain ⟨l, hl⟩ := comb i
    exact ⟨l 0, l 1, fun k => by rw [hl, Fin.sum_univ_two]⟩
  by_cases all : (∃ k, u k = 1 ∧ v k = 0) ∧ (∃ k, u k = 0 ∧ v k = 1) ∧ (∃ k, u k = 1 ∧ v k = 1)
  · obtain ⟨⟨k1, a1, b1⟩, ⟨k2, a2, b2⟩, ⟨k3, a3, b3⟩⟩ := all
    refine mem_union_left _ (crit (V := ![u, v]) (pair_li u0 v0 uv) (fun i => ?_) fun c => ?_)
    · obtain ⟨s, t, st⟩ := comb' i
      have e1 := st k1
      have e2 := st k2
      have e3 := st k3
      rw [a1, b1, br_one, br_zero, mul_one, mul_zero, add_zero] at e1
      rw [a2, b2, br_one, br_zero, mul_one, mul_zero, zero_add] at e2
      rw [a3, b3, br_one, mul_one, mul_one, ← e1, ← e2] at e3
      rcases val_or (x i k1) with z1 | z1 <;> rcases val_or (x i k2) with z2 | z2 <;>
        rw [z1] at e1 e3 <;> rw [z2] at e2 e3
      · left; funext k; apply br_inj
        rw [st, ← e1, ← e2, br_zero, Pi.zero_apply, br_zero]; ring
      · right; refine ⟨1, funext fun k => br_inj ?_⟩
        rw [st, ← e1, ← e2, br_zero, br_one, zero_mul, one_mul, zero_add]; rfl
      · right; refine ⟨0, funext fun k => br_inj ?_⟩
        rw [st, ← e1, ← e2, br_zero, br_one, zero_mul, one_mul, add_zero]; rfl
      · exfalso
        rw [br_one] at e3
        rcases val_or (x i k3) with z | z <;> rw [z] at e3
        · rw [br_zero] at e3; norm_num at e3
        · rw [br_one] at e3; norm_num at e3
    · fin_cases c
      · exact ⟨p 0, rfl⟩
      · exact ⟨p 1, rfl⟩
  · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    -- columns are determined by the two basis rows
    have det {k l : Fin N} (e1 : u k = u l) (e2 : v k = v l) : tp x k = tp x l := funext fun i => by
      obtain ⟨s, t, st⟩ := comb' i
      apply br_inj
      change br (x i k) = br (x i l)
      rw [st, st, e1, e2]
    have detz {k : Fin N} (e1 : u k = 0) (e2 : v k = 0) : tp x k = 0 := funext fun i => by
      obtain ⟨s, t, st⟩ := comb' i
      apply br_inj
      change br (x i k) = br 0
      rw [st, e1, e2, br_zero]; ring
    -- two columns of different nonzero types, and no third type
    have fin {k l : Fin N} (hk : ¬(u k = 0 ∧ v k = 0)) (hl : ¬(u l = 0 ∧ v l = 0))
        (kl : ¬(u k = u l ∧ v k = v l))
        (rest : ∀ q, (u q = 0 ∧ v q = 0) ∨ (u q = u k ∧ v q = v k) ∨ (u q = u l ∧ v q = v l)) :
        tp x ∈ Rw N M 2 := by
      have cz {q : Fin N} (hq : ¬(u q = 0 ∧ v q = 0)) : tp x q ≠ 0 := fun e =>
        hq ⟨congrFun e (p 0), congrFun e (p 1)⟩
      refine crit (V := ![tp x k, tp x l]) (pair_li (cz hk) (cz hl) fun e =>
        kl ⟨congrFun e (p 0), congrFun e (p 1)⟩) (fun q => ?_) fun c => ?_
      · rcases rest q with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl (detz a b)
        · exact Or.inr ⟨0, det a b⟩
        · exact Or.inr ⟨1, det a b⟩
      · fin_cases c
        · exact ⟨k, rfl⟩
        · exact ⟨l, rfl⟩
    obtain ⟨k0, hk0⟩ := Function.ne_iff.1 u0
    obtain ⟨k1, hk1⟩ := Function.ne_iff.1 v0
    obtain ⟨k2, hk2⟩ := Function.ne_iff.1 uv
    have hk0 : u k0 = 1 := (val_or _).resolve_left hk0
    have hk1 : v k1 = 1 := (val_or _).resolve_left hk1
    have types (q) : (u q = 0 ∧ v q = 0) ∨ (u q = 1 ∧ v q = 0) ∨ (u q = 0 ∧ v q = 1) ∨
        (u q = 1 ∧ v q = 1) := by
      rcases val_or (u q) with a | a <;> rcases val_or (v q) with b | b <;> simp [a, b]
    have o : (1 : ZMod 2) ≠ 0 := one_ne_zero
    by_cases A : ∃ k, u k = 1 ∧ v k = 0
    · obtain ⟨a, a1, a2⟩ := A
      by_cases B : ∃ k, u k = 0 ∧ v k = 1
      · obtain ⟨b, b1, b2⟩ := B
        have Cn : ¬ ∃ k, u k = 1 ∧ v k = 1 := fun C => all ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩, C⟩
        refine fin (k := a) (l := b) (by simp [a1]) (by simp [b2]) (by simp [a1, b1]) fun q => ?_
        rw [a1, a2, b1, b2]
        rcases types q with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd ⟨q, h⟩ Cn
      · have c1 : u k1 = 1 := (val_or _).resolve_left fun h => B ⟨k1, h, hk1⟩
        refine fin (k := a) (l := k1) (by simp [a1]) (by simp [hk1]) (by simp [a2, hk1]) fun q => ?_
        rw [a1, a2, c1, hk1]
        rcases types q with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd ⟨q, h⟩ B
        · exact Or.inr (Or.inr h)
    · have c0 : v k0 = 1 := (val_or _).resolve_left fun h => A ⟨k0, hk0, h⟩
      have c2 : u k2 = 0 ∧ v k2 = 1 := by
        rcases types k2 with h | h | h | h
        · exact absurd (h.1.trans h.2.symm) hk2
        · exact absurd ⟨k2, h⟩ A
        · exact h
        · exact absurd (h.1.trans h.2.symm) hk2
      refine fin (k := k0) (l := k2) (by simp [hk0]) (by simp [c2.2]) (by simp [hk0, c2.1]) fun q => ?_
      rw [hk0, c0, c2.1, c2.2]
      rcases types q with h | h | h | h
      · exact Or.inl h
      · exact absurd ⟨q, h⟩ A
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)

theorem exact_small (hj : j ≤ 2) :
    (univ.filter fun x : Tab M N => (re x).rank = j) = Rw M N j ∪ Cl M N j := by
  refine Subset.antisymm (fun x hx => ?_) (union_sub M N j)
  have h := (mem_filter.1 hx).2
  interval_cases j
  · exact mem_union_left _ (zero_case h)
  · exact mem_union_left _ (one_case h)
  · exact two_case h

end CorankFinite
