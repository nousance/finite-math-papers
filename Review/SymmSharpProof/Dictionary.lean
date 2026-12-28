module

public import Review.SymmSharpProof.Excess

@[expose] public section

/-! # The support-restricted dictionary

The same dictionary will serve both ends. At the upper end it will
suffice to test small projections in the original coordinates. This keeps
all equation coefficients bounded by s.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Module FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s B k A m : ℕ}

def index (I : Finset (Fin s)) (j : Fin I.card) : Fin s := (I.equivFin.symm j).1

def extendWord (I : Finset (Fin s)) (w : Fin I.card → ℤ) (i : Fin s) : ℤ :=
  if h : i ∈ I then w (I.equivFin ⟨i,h⟩) else 0

def shortWords (s B k : ℕ) : Finset (Fin s → ℤ) :=
  (univ.filter fun I : Finset (Fin s) => I.card ≤ k).biUnion fun I =>
    (words I.card B).image (extendWord I)

theorem shortWords_ne (hB : 1 ≤ B) : (shortWords s B k).Nonempty := by
  have h : (words (∅ : Finset (Fin s)).card B).Nonempty :=
    card_pos.1 (by rw [card_words B hB]; simp)
  obtain ⟨w,hw⟩ := h
  exact ⟨_, mem_biUnion.2 ⟨∅, by simp, mem_image_of_mem _ hw⟩⟩

theorem shortWords_card (hB : 1 ≤ B) : (shortWords s B k).card ≤ 2^s*(2*B)^k := by
  unfold shortWords
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _I ∈ univ.filter (fun I : Finset (Fin s) => I.card ≤ k), (2*B)^k := by
          refine sum_le_sum fun I hI => card_image_le.trans ?_
          rw [card_words B hB]
          exact (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
            (Nat.pow_le_pow_right (by omega) (mem_filter.1 hI).2)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      simpa using card_filter_le (univ : Finset (Finset (Fin s))) (fun I => I.card ≤ k)

theorem shortWords_sub (hB : 1 ≤ B) : shortWords s B k ⊆ words s B := by
  intro w hw
  obtain ⟨I,-,hi⟩ := mem_biUnion.1 hw
  obtain ⟨v,hv,rfl⟩ := mem_image.1 hi
  refine mem_words.2 fun i => ?_
  unfold extendWord
  split
  · exact mem_words.1 hv _
  · rw [abs_zero]; omega

theorem extend_dot (I : Finset (Fin s)) (w : Fin I.card → ℤ) (v : Fin s → ℚ) :
    toQ (extendWord I w) ⬝ᵥ v = toQ w ⬝ᵥ project (index I) v := by
  unfold dotProduct
  rw [← sum_subset (subset_univ I) (by
    intro i _ hi
    simp [toQ,extendWord,hi])]
  rw [sum_subtype I (p := (· ∈ I)) (fun _ => Iff.rfl)]
  refine Fintype.sum_equiv I.equivFin _ _ fun i => ?_
  simp [toQ,extendWord,project,index,LinearMap.funLeft]

/-- The kernel if every true short equation is recovered. -/
def hull (B k : ℕ) (X : Finset (Cube s)) : Space s :=
  kernelOf ((shortWords s B k).filter fun w => ∀ v ∈ diffs X, toQ w ⬝ᵥ v = 0)

theorem le_hull (X : Finset (Cube s)) : diffs X ≤ hull B k X := by
  intro v hv
  refine (mem_kernelOf _ _).2 fun w hw => (mem_filter.1 hw).2 v hv

theorem project_rank (I : Finset (Fin s)) (V : Space s) :
    finrank ℚ (V.map (project (index I))) = lrank V I := by
  let g := (project (index I)).comp V.subtype
  have range : LinearMap.range g = V.map (project (index I)) := by
    rw [show g = (project (index I)).comp V.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  have ker : LinearMap.ker g = LinearMap.ker (restrict V I) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hv
      exact funext fun i => by
        have e := congrFun hv (I.equivFin i)
        simpa [g, project, index, FiniteMath.SymmCount.restrict, LinearMap.funLeft] using e
    · intro hv
      exact funext fun j => congrFun hv (I.equivFin.symm j)
  rw [← range, lrank_eq]
  have r := LinearMap.finrank_range_add_finrank_ker g
  rw [ker] at r
  exact Nat.add_right_cancel (r.trans (LinearMap.finrank_range_add_finrank_ker _).symm)

theorem no_short {I : Finset (Fin s)} (ik : I.card ≤ k) (X : Finset (Cube s))
    (full : lrank (hull B k X) I = I.card) :
    shortSpan B (toRat ((X.image intPt).image (LinearMap.funLeft ℤ ℤ (index I)))) = ⊥ := by
  let V := hull B k X
  have sur : V.map (project (index I)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [project_rank, Module.finrank_fin_fun]
    exact full
  have eq := project_diffs (index I) X
  unfold shortSpan
  rw [← eq]
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro u ⟨dict,orth⟩
  choose w hw using dict
  have e : u = toQ w := funext fun i => (hw i).1
  have mem : w ∈ words I.card B := mem_words.2 fun i => (hw i).2
  have true_eq : ∀ v ∈ diffs X, toQ (extendWord I w) ⬝ᵥ v = 0 := by
    intro v hv
    rw [extend_dot, ← e]
    exact orth _ ⟨v,hv,rfl⟩
  have short : extendWord I w ∈ shortWords s B k :=
    mem_biUnion.2 ⟨I, mem_filter.2 ⟨mem_univ _,ik⟩, mem_image_of_mem _ mem⟩
  have hu : u ∈ V.map (project (index I)) := by rw [sur]; trivial
  obtain ⟨v,hv,ev⟩ := hu
  have h : toQ (extendWord I w) ⬝ᵥ v = 0 :=
    (mem_kernelOf _ _).1 hv _ (mem_filter.2 ⟨short,true_eq⟩)
  rw [extend_dot,ev,← e] at h
  exact dotProduct_self_eq_zero.mp h

/-- No independent coordinate set of size ≤ A m in the recovered
kernel can lose more than m/1200 dimensions in the true span. -/
def Local (D V : Space s) (A m : ℕ) : Prop :=
  ∀ I : Finset (Fin s), I.card ≤ A*m → lrank V I = I.card →
    (I.card:ℝ) ≤ lrank D I + m/1200

theorem hull_local {p : ℕ} [Fact p.Prime] (c : ℕ) (hFR : FreimanRuzsa p c)
    {α : ℝ} (ha : 0 < α) (A : ℕ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ m : ℕ, (s:ℝ)/scaleT s ≤ m →
      ∀ X : Finset (Cube s), Spread p X →
      Local (diffs X) (hull ⌈(s:ℝ)^α⌉₊ (A*m) X) A m := by
  obtain ⟨s₀,h⟩ := projected_excess c hFR ha A
  refine ⟨s₀,fun s hs m hm X sp I hi full => ?_⟩
  have is : I.card ≤ s := by simpa using card_le_univ I
  have e := h s hs m I.card hm hi is X sp (index I)
  unfold excess at e
  rw [no_short hi X full, finrank_bot, Nat.sub_zero, ← project_diffs, project_rank] at e
  have t : I.card ≤ I.card - lrank (diffs X) I + lrank (diffs X) I := by omega
  have u := Nat.cast_le (α := ℝ) |>.mpr t
  rw [Nat.cast_add] at u
  linarith

end FiniteMath.SymmWeight.Sharp
