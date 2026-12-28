module

public import Review.CubeSectionExtraProof.Frames

@[expose] public section
/-!
# The sizes with a dense plane of codimension two
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module
open scoped Classical

variable {n : ℕ}

/-- Possible coefficients of a coset, in the free and in the balanced case. -/
def coeffs (b : Bool) : Finset ℕ := if b then {1,2,3,4,6} else {1}

/-- One coset: empty, or a power of two with a coefficient. -/
def Term (b : Bool) (M x : ℕ) : Prop := x = 0 ∨ ∃ R ∈ coeffs b, ∃ f ≤ M, x = R*2^f

/-- At most two cosets. -/
def Few (b : Bool) (M s : ℕ) : Prop := ∃ x y, Term b M x ∧ Term b M y ∧ s = x+y

/-- Three cosets, with the triangle inequality for the numbers of forced sets. -/
def Three (b : Bool) (M s : ℕ) : Prop := ∃ F G H R S T, R ∈ coeffs b ∧ S ∈ coeffs b ∧ T ∈ coeffs b ∧
  F ≤ M ∧ G ≤ M ∧ H ≤ M ∧ F ≤ G+H ∧ G ≤ F+H ∧ H ≤ F+G ∧
  s = R*2^(M-F) + S*2^(M-G) + T*2^(M-H)

/-- Four cosets, where the last two numbers of forced sets are the sum of the first two. -/
def Four (b : Bool) (M s : ℕ) : Prop := ∃ F G R S T V, R ∈ coeffs b ∧ S ∈ coeffs b ∧ T ∈ coeffs b ∧
  V ∈ coeffs b ∧ F ≤ M ∧ G ≤ M ∧ s = R*2^(M-F) + S*2^(M-G) + T*2^(M-(F+G)) + V*2^(M-(F+G))

private lemma plane {U : Submodule ℝ (Fin n → ℝ)} {L M : (Fin n → ℝ) →ₗ[ℝ] ℝ}
    {u v w : Fin n → ℝ} {p q : ℝ}
    (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (h1 : L u = p*L v + q*L w) (h2 : M u = p*M v + q*M w) :
    u - (p • v + q • w) ∈ U ⊓ LinearMap.ker (L.prod M) := by
  refine ⟨U.sub_mem hu (U.add_mem (U.smul_mem _ hv) (U.smul_mem _ hw)),?_⟩
  change (L.prod M) _ = 0
  refine Prod.ext ?_ ?_
  · change L _ = 0
    rw [map_sub,map_add,map_smul,map_smul,h1,smul_eq_mul,smul_eq_mul,sub_self]
  · change M _ = 0
    rw [map_sub,map_add,map_smul,map_smul,h2,smul_eq_mul,smul_eq_mul,sub_self]

/-- The sum of the four cosets in two directions. -/
private theorem sums {U : Submodule ℝ (Fin n → ℝ)} {L M : (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (c : Chart (U ⊓ LinearMap.ker (L.prod M))) {S : Finset c.I} (hS : c.Framed S) {b : Bool}
    (hb : S = ∅ ∨ b = true) :
    let N := finrank ℝ (U ⊓ LinearMap.ker (L.prod M) : Submodule ℝ (Fin n → ℝ)) - #S
    let s := (slice U (L.prod M) (2,0)).ncard + (slice U (L.prod M) (0,2)).ncard +
        (slice U (L.prod M) (2,2)).ncard + (slice U (L.prod M) (2,-2)).ncard
    Few b N s ∨ Three b N s ∨ Four b N s := by
  intro N s
  have side (d : ℝ × ℝ) : (slice U (L.prod M) d).ncard = 0 ∨ ∃ v R, (∀ i, Sign (v i)) ∧ v ∈ U ∧
      L v = d.1 ∧ M v = d.2 ∧ R ∈ coeffs b ∧
      (slice U (L.prod M) d).ncard = R*2^(N - #(c.Fo S v)) := by
    rcases (slice U (L.prod M) d).eq_empty_or_nonempty with z|⟨v,hv⟩
    · left; rw [z]; simp
    right
    obtain ⟨R,hR,h1,e⟩ := coset c hS hv.1.2
    refine ⟨v,R,hv.1.2,by simpa using hv.1.1,congrArg Prod.fst hv.2,congrArg Prod.snd hv.2,?_,
      by rw [slice_eq hv,e]⟩
    rcases hb with hb|hb
    · rw [h1 hb]; unfold coeffs; split <;> simp
    · rw [hb]; simpa [coeffs] using hR
  have term (d : ℝ × ℝ) : Term b N (slice U (L.prod M) d).ncard := by
    rcases side d with h|⟨v,R,_,_,_,_,hR,h⟩
    · exact .inl h
    · exact .inr ⟨R,hR,_,Nat.sub_le _ _,h⟩
  have bd (v) : #(c.Fo S v) ≤ N := c.Fo_le S v
  have tri {u v w : Fin n → ℝ} (p q : ℝ) (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
      (h1 : L u = p*L v + q*L w) (h2 : M u = p*M v + q*M w) :
      #(c.Fo S u) ≤ #(c.Fo S v) + #(c.Fo S w) := Chart.Fo_triangle p q (plane hu hv hw h1 h2)
  rcases side (2,0) with a|⟨v₁,R₁,s₁,u₁,l₁,m₁,r₁,a⟩
  all_goals rcases side (0,2) with d|⟨v₂,R₂,s₂,u₂,l₂,m₂,r₂,d⟩
  all_goals rcases side (2,2) with e|⟨v₃,R₃,s₃,u₃,l₃,m₃,r₃,e⟩
  all_goals rcases side (2,-2) with f|⟨v₄,R₄,s₄,u₄,l₄,m₄,r₄,f⟩
  all_goals try simp only at *
  all_goals try first
    | exact .inl ⟨_,_,term (2,0),term (0,2),by unfold s; omega⟩
    | exact .inl ⟨_,_,term (2,0),term (2,2),by unfold s; omega⟩
    | exact .inl ⟨_,_,term (2,0),term (2,-2),by unfold s; omega⟩
    | exact .inl ⟨_,_,term (0,2),term (2,2),by unfold s; omega⟩
    | exact .inl ⟨_,_,term (0,2),term (2,-2),by unfold s; omega⟩
    | exact .inl ⟨_,_,term (2,2),term (2,-2),by unfold s; omega⟩
  · -- the first coset is empty
    right; left
    refine ⟨_,_,_,R₂,R₃,R₄,r₂,r₃,r₄,bd v₂,bd v₃,bd v₄,?_,?_,?_,by unfold s; omega⟩
    · exact tri (1/2) (-1/2) u₂ u₃ u₄ (by rw [l₂,l₃,l₄]; norm_num) (by rw [m₂,m₃,m₄]; norm_num)
    · exact tri 2 1 u₃ u₂ u₄ (by rw [l₂,l₃,l₄]; norm_num) (by rw [m₂,m₃,m₄]; norm_num)
    · exact tri (-2) 1 u₄ u₂ u₃ (by rw [l₂,l₃,l₄]; norm_num) (by rw [m₂,m₃,m₄]; norm_num)
  · right; left
    refine ⟨_,_,_,R₁,R₃,R₄,r₁,r₃,r₄,bd v₁,bd v₃,bd v₄,?_,?_,?_,by unfold s; omega⟩
    · exact tri (1/2) (1/2) u₁ u₃ u₄ (by rw [l₁,l₃,l₄]; norm_num) (by rw [m₁,m₃,m₄]; norm_num)
    · exact tri 2 (-1) u₃ u₁ u₄ (by rw [l₁,l₃,l₄]; norm_num) (by rw [m₁,m₃,m₄]; norm_num)
    · exact tri 2 (-1) u₄ u₁ u₃ (by rw [l₁,l₃,l₄]; norm_num) (by rw [m₁,m₃,m₄]; norm_num)
  · right; left
    refine ⟨_,_,_,R₁,R₂,R₄,r₁,r₂,r₄,bd v₁,bd v₂,bd v₄,?_,?_,?_,by unfold s; omega⟩
    · exact tri 1 1 u₁ u₂ u₄ (by rw [l₁,l₂,l₄]; norm_num) (by rw [m₁,m₂,m₄]; norm_num)
    · exact tri 1 (-1) u₂ u₁ u₄ (by rw [l₁,l₂,l₄]; norm_num) (by rw [m₁,m₂,m₄]; norm_num)
    · exact tri 1 (-1) u₄ u₁ u₂ (by rw [l₁,l₂,l₄]; norm_num) (by rw [m₁,m₂,m₄]; norm_num)
  · right; left
    refine ⟨_,_,_,R₁,R₂,R₃,r₁,r₂,r₃,bd v₁,bd v₂,bd v₃,?_,?_,?_,by unfold s; omega⟩
    · exact tri (-1) 1 u₁ u₂ u₃ (by rw [l₁,l₂,l₃]; norm_num) (by rw [m₁,m₂,m₃]; norm_num)
    · exact tri (-1) 1 u₂ u₁ u₃ (by rw [l₁,l₂,l₃]; norm_num) (by rw [m₁,m₂,m₃]; norm_num)
    · exact tri 1 1 u₃ u₁ u₂ (by rw [l₁,l₂,l₃]; norm_num) (by rw [m₁,m₂,m₃]; norm_num)
  · right; right
    have h := plane (p := 1) (q := 1) u₃ u₁ u₂ (L := L) (M := M) (by rw [l₁,l₂,l₃]; norm_num)
      (by rw [m₁,m₂,m₃]; norm_num)
    have k := plane (p := 1) (q := -1) u₄ u₁ u₂ (L := L) (M := M) (by rw [l₁,l₂,l₄]; norm_num)
      (by rw [m₁,m₂,m₄]; norm_num)
    rw [one_smul,one_smul] at h
    rw [one_smul,neg_one_smul,← sub_eq_add_neg] at k
    obtain ⟨p,q⟩ := Chart.Fo_four (S := S) s₁ s₂ s₃ s₄ h k
    rw [p] at e
    rw [q] at f
    exact ⟨_,_,R₁,R₂,R₃,R₄,r₁,r₂,r₃,r₄,bd v₁,bd v₂,by unfold s; omega⟩

/-- The size in the free case (`b = false`) and in the balanced case. -/
theorem cubic_shape {U : Submodule ℝ (Fin n → ℝ)} {m q : ℕ}
    (hq : (points U 0).ncard = 2*q) {i j i' j' : Fin n} {e e' : ℝ} (he : Sign e) (he' : Sign e')
    (hr : finrank ℝ (U ⊓ LinearMap.ker ((tie i j e).prod (tie i' j' e')) :
      Submodule ℝ (Fin n → ℝ)) = m)
    (h : 5*2^m < 8*(points (U ⊓ LinearMap.ker ((tie i j e).prod (tie i' j' e'))) 0).ncard) :
    (∃ s, 2*q = 2^m + 2*s ∧ (Few false m s ∨ Three false m s ∨ Four false m s)) ∨
    (4*(points (U ⊓ LinearMap.ker ((tie i j e).prod (tie i' j' e'))) 0).ncard = 3*2^m ∧ 3 ≤ m ∧
      ∃ s, 8*q = 3*2^m + 8*s ∧ (Few true (m-3) s ∨ Three true (m-3) s ∨ Four true (m-3) s)) := by
  obtain ⟨c⟩ := exists_chart (U ⊓ LinearMap.ker ((tie i j e).prod (tie i' j' e')))
  have cut := two_cuts U (tie i j e) (tie i' j' e')
    (fun u hu => tie_values he hu.2) (fun u hu => tie_values he' hu.2)
  rw [hq] at cut
  set s := (slice U ((tie i j e).prod (tie i' j' e')) (2,0)).ncard +
    (slice U ((tie i j e).prod (tie i' j' e')) (0,2)).ncard +
    (slice U ((tie i j e).prod (tie i' j' e')) (2,2)).ncard +
    (slice U ((tie i j e).prod (tie i' j' e')) (2,-2)).ncard with hs
  rcases frame c (by rwa [hr]) with ⟨hc,hw⟩|⟨S,hc,h3,hm,hw⟩
  · left
    rw [hr] at hw
    refine ⟨s,by omega,?_⟩
    have := sums c hc (b := false) (.inl rfl)
    simpa only [hr,card_empty,Nat.sub_zero] using this
  · right
    rw [hr] at hw hm
    refine ⟨hw,hm,s,by omega,?_⟩
    have := sums c hc (b := true) (.inr rfl)
    simpa only [hr,h3] using this

end CubeSections.Signs
