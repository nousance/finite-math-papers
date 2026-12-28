module

public import Review.CliqueMoreProof.StepsBlock

@[expose] public section
/-!
# The schedule, with one edge for each place

The induction is that of `CliqueSchedule`. Here the data edges are kept, so that all graphs of the
family are visible.
-/
noncomputable section
namespace FiniteMath.Verification.CliqueSteps
open Finset
open scoped Classical

variable {C X Y : Type} {a b d g k l m t ℓ E F : ℕ}

/-- The places from `a` to `b - 1`. -/
abbrev Range (a b : ℕ) := {p : ℕ // a ≤ p ∧ p < b}

/-- The data edges of the places in `w`. -/
def turned (sees : C → X → Prop) (data : Range a b → C × X) (w : Finset ℕ) (c : C) (x : X) : Prop :=
  sees c x ∨ ∃ p : Range a b, p.val ∈ w ∧ data p = (c,x)

/-- A family of graphs on a core of `m` vertices and `k` further ones, with one data edge for each
place from `a` to `b - 1` and at most `E` cliques that meet the further vertices. -/
def Family (m a b k E : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X) (sees : Fin m → X → Prop)
    (data : Range a b → Fin m × X), Fintype.card X = k ∧ Function.Injective data ∧
    (∀ p, ¬sees (data p).1 (data p).2) ∧
    ∀ w : Finset ℕ, meeting G (turned sees data w) ≤ E ∧
      ∀ p, a ≤ p → p < b → p ∉ w → meeting G (turned sees data (insert p w)) ≡
        meeting G (turned sees data w) + 2^p [MOD 2^(p+1)]

namespace Family

theorem weaken (h : Family m a b k E) (le : E ≤ F) : Family m a b k F := by
  obtain ⟨X,i,G,sees,data,card,inj,off,h⟩ := h
  exact ⟨X,i,G,sees,data,card,inj,off,fun w => ⟨(h w).1.trans le,(h w).2⟩⟩

theorem zero (m a : ℕ) : Family m a a 0 0 := by
  have none (p : Range a a) : False := by have := p.2; omega
  refine ⟨Empty,inferInstance,⊥,fun _ _ => False,fun p => (none p).elim,by simp,
    fun p => (none p).elim,fun p => (none p).elim,fun w => ⟨?_,fun p h h' => by omega⟩⟩
  rw [lone]
  simp

/-- A place outside the range changes nothing. -/
lemma turned_out {sees : C → X → Prop} {data : Range a b → C × X} {w : Finset ℕ} {p : ℕ}
    (h : ¬(a ≤ p ∧ p < b)) : turned sees data (insert p w) = turned sees data w := by
  funext c x
  apply propext
  refine or_congr_right (exists_congr fun q => and_congr_left fun _ => ?_)
  rw [mem_insert]
  exact ⟨fun e => e.resolve_left fun e => h (e ▸ q.2),.inr⟩

theorem add (h : Family m a b k E) (h' : Family m b d l F) (hab : a ≤ b) (hbd : b ≤ d) :
    Family m a d (k+l) (E+F) := by
  obtain ⟨X,_,G,sees,data,card,inj,off,h⟩ := h
  obtain ⟨Y,_,H,sees',data',card',inj',off',h'⟩ := h'
  let both : Range a d → Fin m × (X ⊕ Y) := fun p =>
    if e : p.val < b then ((data ⟨p.val,p.2.1,e⟩).1,.inl (data ⟨p.val,p.2.1,e⟩).2)
    else ((data' ⟨p.val,not_lt.mp e,p.2.2⟩).1,.inr (data' ⟨p.val,not_lt.mp e,p.2.2⟩).2)
  have low (p : Range a d) (e : p.val < b) :
      both p = ((data ⟨p.val,p.2.1,e⟩).1,.inl (data ⟨p.val,p.2.1,e⟩).2) := dite_eq_left e
  have high (p : Range a d) (e : ¬p.val < b) :
      both p = ((data' ⟨p.val,not_lt.mp e,p.2.2⟩).1,.inr (data' ⟨p.val,not_lt.mp e,p.2.2⟩).2) :=
    dite_eq_right e
  let see : Fin m → X ⊕ Y → Prop := fun c => Sum.elim (sees c) (sees' c)
  have same (w : Finset ℕ) : turned see both w =
      fun c => Sum.elim (turned sees data w c) (turned sees' data' w c) := by
    funext c x
    apply propext
    rcases x with x|y
    · refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,e⟩
        by_cases e' : p.val < b
        · rw [low p e'] at e
          have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          exact ⟨⟨p.val,p.2.1,e'⟩,hp,Prod.ext e1 (Sum.inl.inj e2)⟩
        · rw [high p e'] at e
          cases congrArg Prod.snd e
      · rintro ⟨p,hp,e⟩
        refine ⟨⟨p.val,p.2.1,p.2.2.trans_le hbd⟩,hp,?_⟩
        rw [low _ p.2.2]
        change ((data p).1,Sum.inl (data p).2) = _
        rw [e]
    · refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,e⟩
        by_cases e' : p.val < b
        · rw [low p e'] at e
          cases congrArg Prod.snd e
        · rw [high p e'] at e
          have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          exact ⟨⟨p.val,not_lt.mp e',p.2.2⟩,hp,Prod.ext e1 (Sum.inr.inj e2)⟩
      · rintro ⟨p,hp,e⟩
        refine ⟨⟨p.val,hab.trans p.2.1,p.2.2⟩,hp,?_⟩
        rw [high _ (not_lt.mpr p.2.1)]
        change ((data' p).1,Sum.inr (data' p).2) = _
        rw [e]
  refine ⟨X ⊕ Y,inferInstance,G ⊕g H,see,both,by simp [card,card'],?_,?_,?_⟩
  · intro p q e
    by_cases hp : p.val < b <;> by_cases hq : q.val < b
    · rw [low p hp,low q hq] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have := @inj ⟨p.val,p.2.1,hp⟩ ⟨q.val,q.2.1,hq⟩ (Prod.ext e1 (Sum.inl.inj e2))
      exact Subtype.ext (congrArg (fun r : Range a b => r.val) this)
    · rw [low p hp,high q hq] at e
      cases congrArg Prod.snd e
    · rw [high p hp,low q hq] at e
      cases congrArg Prod.snd e
    · rw [high p hp,high q hq] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have := @inj' ⟨p.val,not_lt.mp hp,p.2.2⟩ ⟨q.val,not_lt.mp hq,q.2.2⟩
        (Prod.ext e1 (Sum.inr.inj e2))
      exact Subtype.ext (congrArg (fun r : Range b d => r.val) this)
  · intro p
    by_cases hp : p.val < b
    · rw [low p hp]; exact off _
    · rw [high p hp]; exact off' _
  · intro w
    refine ⟨?_,fun p hp hd hw => ?_⟩
    · rw [same,add_blocks]
      exact Nat.add_le_add (h w).1 (h' w).1
    · rw [same,same,add_blocks,add_blocks]
      by_cases e : p < b
      · rw [turned_out (data := data') (by omega),add_right_comm]
        exact ((h w).2 p hp e hw).add_right _
      · rw [turned_out (data := data) (by omega),add_assoc]
        exact ((h' w).2 p (not_lt.mp e) hd hw).add_left _

/-- One vertex that sees `a` or `a + 1` core vertices. -/
theorem single (h : a < m) : Family m a (a+1) 1 (2^(m+1)) := by
  let data : Range a (a+1) → Fin m × Unit := fun _ => (⟨a,h⟩,())
  let sees : Fin m → Unit → Prop := fun c _ => c.val < a
  have value (w : Finset ℕ) : meeting (⊥ : SimpleGraph Unit) (turned sees data w) =
      if a ∈ w then 2^(a+1) else 2^a := by
    rw [lone,Fintype.sum_unique]
    have see (c : Fin m) : turned sees data w c default ↔ if a ∈ w then c.val < a+1 else c.val < a := by
      unfold turned
      split
      next hw =>
        constructor
        · rintro (hc|⟨p,hp,e⟩)
          · exact Nat.lt_succ_of_lt hc
          · have e1 : (⟨a,h⟩ : Fin m) = c := congrArg Prod.fst e
            rw [← e1]; exact Nat.lt_succ_self a
        · intro hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc|hc
          · exact .inl hc
          · exact .inr ⟨⟨a,le_rfl,Nat.lt_succ_self a⟩,hw,Prod.ext (Fin.ext hc.symm) rfl⟩
      next hw =>
        refine ⟨fun e => e.resolve_right ?_,.inl⟩
        rintro ⟨p,hp,_⟩
        exact hw ((show p.val = a by have := p.2; omega) ▸ hp)
    rw [card_filter]
    simp_rw [see]
    split
    · rw [cut h]
    · rw [cut h.le]
  refine ⟨Unit,inferInstance,⊥,sees,data,by simp,?_,fun p => lt_irrefl a,fun w => ⟨?_,?_⟩⟩
  · intro p q _
    exact Subtype.ext (by have := p.2; have := q.2; omega)
  · exact (meeting_le _ _).trans (by simp)
  · intro p hp hp' hw
    obtain rfl : p = a := by omega
    rw [value,value,ite_eq_left (mem_insert_self p w),ite_eq_right hw,pow_succ,mul_two]

theorem low_places (h : a ≤ m) : Family m 0 a a (a*2^(m+1)) := by
  induction a with
  | zero => simpa using zero m 0
  | succ a ih =>
    simpa [Nat.succ_mul] using (ih (by omega)).add (single (show a < m from h)) (Nat.zero_le _)
      (Nat.le_succ a)

theorem block (room : ℓ + 1 ≤ 2^g) (low : g ≤ a) (ht : 1 ≤ t)
    (fit : a + (t+1)*2^ℓ + g - 1 ≤ m) :
    Family m a (a+t*2^ℓ) (ℓ+2*g+t) (2^(m+(ℓ+2*g+t))) := by
  obtain ⟨_,fits,card⟩ := sizes (a := a) (ℓ := ℓ) (g := g) (m := m) low ht
  obtain ⟨f⟩ := fits.mpr fit
  have at_ (p : Range a (a+t*2^ℓ)) : ∃ x : Fin t × Fin (2^ℓ), place a x.1 x.2 = p.val := by
    obtain ⟨i,r,e⟩ := ((fill a ℓ t).2 p.val).mpr p.2
    exact ⟨(i,r),e⟩
  choose who hwho using at_
  let c (w : Finset ℕ) : Fin t → Fin (2^ℓ) → Bool := fun i r => decide (place a i r ∈ w)
  let data : Range a (a+t*2^ℓ) → Fin m × Block ℓ t g := fun p =>
    (f (.inr (.inr (who p).2)),.inl (who p).1)
  let sees : Fin m → Block ℓ t g → Prop := blockSees f fun _ _ => false
  have same (w : Finset ℕ) : turned sees data w = blockSees f (c w) := by
    funext v x
    apply propext
    constructor
    · rintro (⟨d,rfl,h⟩|⟨p,hp,e⟩)
      · refine ⟨d,rfl,?_⟩
        rcases d with d|d|r <;> rcases x with i|x <;> try exact h
        exact absurd (show false = true from h) (by decide)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        refine ⟨_,rfl,?_⟩
        change c w (who p).1 (who p).2 = true
        simpa [c,hwho p] using hp
    · rintro ⟨d,rfl,h⟩
      rcases d with d|d|r
      · exact .inl ⟨_,rfl,by rcases x with i|x <;> exact h⟩
      · exact .inl ⟨_,rfl,by rcases x with i|x <;> exact h⟩
      rcases x with i|x
      · right
        have h : place a i r ∈ w := of_decide_eq_true h
        let p : Range a (a+t*2^ℓ) := ⟨place a i r,((fill a ℓ t).2 _).mp ⟨i,r,rfl⟩⟩
        obtain ⟨e,e'⟩ := (fill a ℓ t).1 _ _ _ _ (hwho p)
        exact ⟨p,h,by simp only [data,e,e']⟩
      · exact .inl ⟨_,rfl,h⟩
  refine ⟨Block ℓ t g,inferInstance,blockEdges ℓ t g,sees,data,card,?_,?_,fun w => ⟨?_,?_⟩⟩
  · intro p q e
    obtain ⟨e,e'⟩ := Prod.mk.inj e
    have e : (who p).2 = (who q).2 := Sum.inr.inj (Sum.inr.inj (f.injective e))
    have e' : (who p).1 = (who q).1 := Sum.inl.inj e'
    apply Subtype.ext
    rw [← hwho p,← hwho q,e,e']
  · intro p
    exact (one_edge f (fun _ _ => false) (who p).1 (who p).2 rfl).2
  · refine (meeting_le _ _).trans ?_
    rw [card,Fintype.card_fin]
  · intro p hp hp' hw
    obtain ⟨i,r,rfl⟩ := ((fill a ℓ t).2 p).mpr ⟨hp,hp'⟩
    rw [same,same]
    have on : c (insert (place a i r) w) = turnOn (c w) i r := by
      funext j s
      unfold turnOn
      split
      next e => simp [c,e.1,e.2]
      next e =>
        have ne : place a j s ≠ place a i r := fun h => e ((fill a ℓ t).1 _ _ _ _ h)
        simp [c,ne]
    rw [on]
    exact toggle_block room low f (c w) i r (by simpa [c] using hw)

end Family

/-! ## The sizes of the blocks -/

theorem step {i s N r : ℕ} (hg : 1 ≤ g) (le : i ≤ N) (room : N < 2^g) (up : r ≤ 2^i)
    (more : 4 * 2^s * g < r) :
    s + 2 ≤ i ∧ g < 2^(i-s-2) ∧ 4 * 2^(i-s-2) = 2^(i-s) ∧
    ∀ q t, q = 2^(i-s-2) → t = r / q - 2 → 4*q < r →
      2 ≤ t ∧ t ≤ 4 * 2^s ∧ (i-s-2) + 1 ≤ 2^g ∧ (t+1)*q + g - 1 < r ∧
      2*q ≤ r - t*q ∧ r - t*q < 3*q ∧ (i-s-2) + 2*g + t ≤ i + (2*g + 4 * 2^s) := by
  have hi : s + 2 ≤ i := by
    by_contra! hc
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hc.le
    rw [pow_add] at h
    have := Nat.le_mul_of_pos_right (4*2^s) hg
    omega
  have split : 2^i = 4*2^s*2^(i-s-2) := by
    rw [show 4 = (2:ℕ)^2 from rfl,← pow_add,← pow_add]
    congr 1; omega
  have next : 4 * 2^(i-s-2) = 2^(i-s) := by
    rw [show 4 = (2:ℕ)^2 from rfl,← pow_add]
    congr 1; omega
  have hq : g < 2^(i-s-2) := by
    rw [split] at up
    exact lt_of_mul_lt_mul_left (more.trans_le up) (Nat.zero_le _)
  refine ⟨hi,hq,next,?_⟩
  rintro q t rfl rfl big
  have hp := Nat.two_pow_pos (i-s-2)
  have high : 4 ≤ r / 2^(i-s-2) := (Nat.le_div_iff_mul_le hp).mpr big.le
  have low : r / 2^(i-s-2) ≤ 4*2^s := (Nat.div_le_iff_le_mul hp).mpr (by rw [← split]; omega)
  have hm := Nat.mod_lt r hp
  have he := Nat.div_add_mod' r (2^(i-s-2))
  obtain ⟨u,hu⟩ : ∃ u, r / 2^(i-s-2) = u+2 := ⟨_,(Nat.sub_add_cancel (by omega)).symm⟩
  rw [hu] at he high low ⊢
  rw [Nat.add_mul] at he
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_mul,one_mul]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

private lemma price {N s k l e : ℕ} (hs : s ≤ N) (hk : k ≤ N+e)
    (hl : 2*s*l ≤ (N-s)*(N-s+s+2*e)) : 2*s*(k+l) ≤ N*(N+s+2*e) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left] at hl
  nlinarith [Nat.mul_le_mul_left (2*s) hk]

theorem blocks {N s : ℕ} (ha : a ≤ m) (low : g ≤ a) (hm : m-a ≤ 2^N) (room : N < 2^g)
    (hs : 0 < s) (hg : 0 < g) :
    ∃ b k, a ≤ b ∧ b ≤ m ∧ m-b ≤ 4*2^s*g ∧ 2*s*k ≤ N*(N+s+2*(2*g+4*2^s)) ∧
      Family m a b k (k*2^(m+N+(2*g+4*2^s))) := by
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases hr : m-a ≤ 4*2^s*g
    · exact ⟨a,0,le_rfl,ha,hr,by simp,by simpa using Family.zero m a⟩
    obtain ⟨hN,hq,next,sizes⟩ := step hg le_rfl room hm (not_le.mp hr)
    -- one block or none
    obtain ⟨a',k,ha',ham,rem,hk,code⟩ : ∃ a' k, a ≤ a' ∧ a' ≤ m ∧ m-a' ≤ 2^(N-s) ∧
        k ≤ N+(2*g+4*2^s) ∧ Family m a a' k (k*2^(m+N+(2*g+4*2^s))) := by
      by_cases small : m-a ≤ 4*2^(N-s-2)
      · exact ⟨a,0,le_rfl,ha,small.trans next.le,Nat.zero_le _,by simpa using Family.zero m a⟩
      obtain ⟨t2,_,names,fit,lo,hi,cost⟩ := sizes _ _ rfl rfl (not_le.mp small)
      set q := 2^(N-s-2) with hqq
      set t := (m-a)/q-2
      have pos : 0 < q := by omega
      have fit' : a + t*q ≤ m := by
        rw [add_mul,one_mul] at fit
        omega
      refine ⟨a+t*q,N-s-2+2*g+t,Nat.le_add_right _ _,fit',by omega,cost,?_⟩
      apply (Family.block names low (by omega) (by rw [← hqq]; omega)).weaken
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show m+(N-s-2+2*g+t) ≤ m+N+(2*g+4*2^s) by omega)).trans
          (Nat.le_mul_of_pos_left _ (by omega))
    have hlt : N-s < N := by omega
    obtain ⟨b,l,hb,hbm,hrem,hl,rest⟩ := ih _ hlt ham (low.trans ha') rem (hlt.trans room)
    refine ⟨b,k+l,ha'.trans hb,hbm,hrem,price (by omega) hk hl,?_⟩
    apply (code.add rest ha' hb).weaken
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

theorem family {N s : ℕ} (hs : 0 < s) (hg : 0 < g) (room : N < 2^g) (low : g ≤ m) (high : m ≤ 2^N) :
    ∃ b k, b ≤ m ∧ m-b ≤ 4*2^s*g ∧ k ≤ g+N*(N+s+2*(2*g+4*2^s))/(2*s) ∧
      Family m 0 b k (k*2^(m+N+(2*g+4*2^s))) := by
  obtain ⟨b,k,hgb,hb,hr,hk,h⟩ := blocks low le_rfl ((Nat.sub_le m g).trans high) room hs hg
  refine ⟨b,g+k,hb,hr,Nat.add_le_add_left ?_ _,?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega),mul_comm]; exact hk
  apply ((Family.low_places low).add h (Nat.zero_le _) hgb).weaken
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

theorem planned {s N : ℕ} (hs : 0 < s) (hg : 0 < g) (room : N < 2^g) (low : g ≤ m) (high : m ≤ 2^N) :
    ∃ (b k : ℕ) (X : Type) (_ : Fintype X) (E : SimpleGraph X) (sees : Fin m → X → Prop)
      (data : Fin b → Fin m × X),
      b ≤ m ∧ m - b ≤ 4 * 2^s * g ∧ Fintype.card X = k ∧
      k ≤ g + N * (N + s + 2*(2*g + 4 * 2^s)) / (2*s) ∧
      Function.Injective data ∧ (∀ p, ¬sees (data p).1 (data p).2) ∧
      Toggles (fun w => cliqueCount (withCore E (withData sees data w))) ∧
      ∀ w, meeting E (withData sees data w) ≤ k * 2^(m + N + (2*g + 4 * 2^s)) := by
  obtain ⟨b,k,hb,hr,hk,X,_,G,sees,data,card,inj,off,h⟩ := family hs hg room low high
  let data' : Fin b → Fin m × X := fun p => data ⟨p.val,Nat.zero_le _,p.isLt⟩
  have same (w : Finset (Fin b)) : withData sees data' w = turned sees data (w.map Fin.valEmbedding) := by
    funext c x
    apply propext
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨p,hp,e⟩
      exact ⟨⟨p.val,Nat.zero_le _,p.isLt⟩,mem_map_of_mem Fin.valEmbedding hp,e⟩
    · rintro ⟨p,hp,e⟩
      obtain ⟨q,hq,e'⟩ := mem_map.mp hp
      refine ⟨q,hq,?_⟩
      rw [← e]
      exact congrArg data (Subtype.ext e')
  refine ⟨b,k,X,inferInstance,G,sees,data',hb,hr,card,hk,?_,fun p => off _,?_,fun w => ?_⟩
  · intro p q e
    exact Fin.ext (congrArg (fun r : Range 0 b => r.val) (inj e))
  · intro w p hp
    have k := (h (w.map Fin.valEmbedding)).2 p.val (Nat.zero_le _) p.isLt (by
      intro hm
      obtain ⟨q,hq,e⟩ := mem_map.mp hm
      exact hp (Fin.ext e ▸ hq))
    change cliqueCount _ ≡ cliqueCount _ + _ [MOD _]
    rw [count_core,count_core,same,same,map_insert,add_assoc]
    exact k.add_left _
  · rw [same]
    exact (h _).1

end FiniteMath.Verification.CliqueSteps
end
