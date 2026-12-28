module

public import Review.CliqueCountProof.CliqueObjective

@[expose] public section
/-!
# Rank the active vertices by their numbers of missed neighbours
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

variable {V : Type*}

lemma position (X : Finset V) (d : V → ℕ) :
    ∃ r : V → ℕ, Set.InjOn r X ∧ ∀ v ∈ X, r v < #{u ∈ X | d v ≤ d u} := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain he|hne := eq_empty_or_nonempty X
    · exact ⟨fun _ => 0, by simp [he]⟩
    obtain ⟨v,hv,hm⟩ := exists_max_image X d hne
    obtain ⟨r,hi,hr⟩ := ih (X.erase v) (erase_ssubset hv)
    let p := fun u => if u = v then 0 else r u + 1
    refine ⟨p,?_,?_⟩
    · intro x hx y hy h
      change x ∈ X at hx
      change y ∈ X at hy
      dsimp [p] at h
      by_cases e : x = v
      · subst x
        by_contra hne
        simp [Ne.symm hne] at h
      by_cases f : y = v
      · simp [e,f] at h
      exact hi (mem_erase.mpr ⟨e,hx⟩) (mem_erase.mpr ⟨f,hy⟩) (by simpa [e,f] using h)
    intro x hx
    have he : v ∈ X.filter (fun u => d x ≤ d u) := mem_filter.mpr ⟨hv,hm x hx⟩
    by_cases e : x = v
    · simpa [p,e] using card_pos.mpr ⟨v,he⟩
    have h := hr x (mem_erase.mpr ⟨e,hx⟩)
    rw [filter_erase,card_erase_of_mem he] at h
    simp only [p,ite_eq_right e]
    omega

def charge (m K i : ℕ) := if i < m then 0 else (i-m)/K+1

lemma charge_le {m K i : ℕ} : charge m K i ≤ i+1 := by
  unfold charge
  split
  · omega
  have := Nat.div_le_self (i-m) K
  omega

lemma charged {m K i t : ℕ} (hK : 0 < K) (h : charge m K i = t+1) :
    m+K*t ≤ i ∧ i < m+K*t+K := by
  unfold charge at h
  split at h
  · omega
  next hn =>
    have e := Nat.add_right_cancel h
    have l := (Nat.le_div_iff_mul_le hK).mp e.ge
    have u := (Nat.div_lt_iff_lt_mul hK).mp (show (i-m)/K < t+1 by omega)
    rw [add_mul,one_mul,mul_comm t] at u
    rw [mul_comm t] at l
    omega

def Bounded (X : Finset V) (p : V → ℕ) (m K : ℕ) : Prop :=
  (∀ v ∈ X, p v ≤ #X) ∧ #{v ∈ X | p v = 0} ≤ m ∧
    ∀ t : ℕ, #{v ∈ X | p v = t+1} ≤ K

lemma bounds {X : Finset V} {p r : V → ℕ} {m K : ℕ}
    (hK : 0 < K) (hi : Set.InjOn r X) (hr : ∀ v ∈ X, r v < #X)
    (he : ∀ v ∈ X, p v = charge m K (r v)) : Bounded X p m K := by
  refine ⟨fun v hv => by rw [he v hv]; exact charge_le.trans (hr v hv),?_,?_⟩
  · rw [←card_range m]
    refine card_le_card_of_injOn r ?_ (hi.mono (filter_subset _ _))
    intro v hv
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    rw [he v hv,charge] at ev
    apply mem_range.mpr
    split at ev
    · assumption
    · exact False.elim (Nat.succ_ne_zero _ ev)
  intro t
  let Y := X.filter fun v => p v = t+1
  have hy (v) (hv : v ∈ Y) : m+K*t ≤ r v ∧ r v < m+K*t+K :=
    charged hK ((he v (mem_filter.mp hv).1).symm.trans (mem_filter.mp hv).2)
  apply le_trans _ (card_range K).le
  refine card_le_card_of_injOn (fun v => r v - (m+K*t)) ?_ ?_
  · intro v hv
    have := hy v hv
    exact mem_range.mpr (by dsimp; omega)
  intro v hv w hw e
  have := hy v hv
  have := hy w hw
  exact hi (mem_filter.mp hv).1 (mem_filter.mp hw).1 (by dsimp at e; omega)

variable [Fintype V]

theorem schedule {G : SimpleGraph V} {C : Finset V} {a m B K : ℕ}
    (hK : 0 < K) (hd : Near G C a m B K) :
    let X := active G C (2^(a+m))
    ∃ p : V → ℕ, Bounded X p m K ∧ (∀ v ∉ X, p v = 0) ∧
      ∀ t, ∀ v ∈ X, p v = t+1 → #(missed G C v) ≤ 2^(a+(m-(B+t))) := by
  intro X
  obtain ⟨r,hi,hr⟩ := position X (fun v => #(missed G C v))
  let p := fun v => if v ∈ X then charge m K (r v) else 0
  have he (v) (hv : v ∈ X) : p v = charge m K (r v) := by simp [p,hv]
  have hs := bounds hK hi (fun v hv => (hr v hv).trans_le (card_le_card (filter_subset _ _))) he
  refine ⟨p,hs,fun v hv => by simp [p,hv],?_⟩
  intro t v hv ht
  have hge := (charged hK ((he v hv).symm.trans ht)).1
  by_contra! h
  have hle : #{u ∈ X | #(missed G C v) ≤ #(missed G C u)} ≤ m+K*t := by
    apply le_trans _ (hd t)
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,h.trans_le (mem_filter.mp hu).2⟩
  exact (not_lt_of_ge hge) ((hr v hv).trans_le hle)

end CliqueCounts.Window
