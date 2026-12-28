module

public import Review.CubeSectionExtraProof.Triangles
public import Review.CubeSectionExtraProof.Cuts

@[expose] public section
/-!
# The lists of sizes above 5/16 and above 5/32, up to exceptions
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module
open scoped Classical

private lemma gain {β γ R Q q N c : ℝ} (hQ : 0 < Q) (hR : 0 < R) (h1 : β*Q ≤ 2*q)
    (h2 : R*(2*q) ≤ R*N + c*Q) (h3 : c < R*(β-γ)) : γ*Q < N := by
  have a := mul_le_mul_of_nonneg_left h1 hR.le
  have b := mul_lt_mul_of_pos_right h3 hQ
  have : R*(γ*Q) < R*N := by linarith
  exact lt_of_mul_lt_mul_left this hR.le

private lemma power {c g : ℝ} (hg : 0 < g) : ∃ r : ℕ, 8 < 2^r ∧ ∀ g' ≥ g, c < 2^r*g' := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (c/g) (by norm_num : (1:ℝ) < 2)
  refine ⟨r+4,by rw [pow_add]; have := Nat.two_pow_pos r; omega,fun g' h => ?_⟩
  rw [div_lt_iff₀ hg] at hr
  have p : (0:ℝ) < 2^r := by positivity
  have := mul_le_mul_of_nonneg_left h p.le
  rw [pow_add]
  nlinarith

/-- One free exponent. -/
def lines (w N : ℕ) : Finset ℕ := (range (N+1)).image fun e => w*2^e

private lemma mem_lines {w N e : ℕ} (h : e ≤ N) : w*2^e ∈ lines w N :=
  mem_image.mpr ⟨e,mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩

private lemma half_book {K H d q : ℕ} (h : Description K H d (2*q)) :
    q ∈ (Description.book K H d).image (·/2) :=
  mem_image.mpr ⟨2*q,Description.mem_book h,by omega⟩

private lemma one_dense' {r : ℕ} (hr : 8 < 2^r) : ∃ H, ∀ {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)},
    2^finrank ℝ U ≤ 8*(points U 0).ncard → Description (finrank ℝ U) H 0 (points U 0).ncard ∨
    ∃ a b e, Sign e ∧ finrank ℝ (U ⊓ LinearMap.ker (tie a b e) : Submodule ℝ (Fin n → ℝ)) + 1 =
      finrank ℝ U ∧ 2^r*(points U 0).ncard ≤
        2^r*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard + 2^finrank ℝ U :=
  ⟨headroom 8 r,fun h => one_dense h hr⟩

private lemma two_dense' {r : ℕ} (hr : 8 < 2^r) : ∃ H, ∀ {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)},
    2^finrank ℝ U ≤ 8*(points U 0).ncard → Description (finrank ℝ U) H 1 (points U 0).ncard ∨
    ∃ a b e a' b' e', Sign e ∧ Sign e' ∧
      finrank ℝ (U ⊓ LinearMap.ker ((tie a b e).prod (tie a' b' e')) :
        Submodule ℝ (Fin n → ℝ)) + 2 = finrank ℝ U ∧
      2^r*(points U 0).ncard ≤ 2^r*(points (U ⊓ LinearMap.ker
        ((tie a b e).prod (tie a' b' e'))) 0).ncard + 2^finrank ℝ U :=
  ⟨headroom 8 r,fun h => two_dense h hr⟩

/-- Above five sixteenths. -/
theorem linear_list {α : ℝ} (h : 5/16 < α) : ∃ C, ∀ k ≥ 3, ∃ E : Finset ℕ, #E ≤ C ∧
    ∀ q ∈ upperTail k α, q ∈ E ∨ (∃ e ≤ k, q = 2^(k-1) + 2^e) ∨
      (α ≤ 3/8 ∧ ∃ e ≤ k, q = 3*2^(k-3) + 2^e ∨ q = 3*2^(k-3) + 3*2^e) := by
  let g := if α ≤ 3/8 then 2*α-5/8 else 2*α-3/4
  have hg : 0 < g := by unfold g; split <;> linarith
  obtain ⟨r,hr,gap⟩ := power (c := 2) hg
  obtain ⟨H,dense⟩ := one_dense' hr
  refine ⟨Description.constant H 0 + 2,fun k hk => ?_⟩
  refine ⟨insert (2^(k-1)) (insert (3*2^(k-3)) ((Description.book (k+1) H 0).image (·/2))),
    ?_,?_⟩
  · have a := (card_insert_le (3*2^(k-3)) ((Description.book (k+1) H 0).image (·/2)))
    have b := (card_insert_le (2^(k-1)) (insert (3*2^(k-3))
      ((Description.book (k+1) H 0).image (·/2))))
    have c := (card_image_le (s := Description.book (k+1) H 0) (f := (·/2))).trans
      (Description.book_bound ..)
    simp only [pow_zero,Nat.sub_self,mul_one] at c
    omega
  rintro q ⟨hq,hd⟩
  obtain ⟨n,U,hU,hN⟩ := homogenize hq
  have big : 2^finrank ℝ U ≤ 8*(points U 0).ncard := by
    rw [hU,hN,pow_succ]
    have : (2:ℝ)^k ≤ 8*q := by
      have : (0:ℝ) < 2^k := by positivity
      nlinarith
    have : 2^k ≤ 8*q := by exact_mod_cast this
    omega
  rcases dense big with d|⟨a,b,e,he,hr',hW⟩
  · rw [hU,hN] at d
    exact .inl (mem_insert_of_mem (mem_insert_of_mem (half_book d)))
  have pk : (0:ℝ) < 2^k := by positivity
  have pr : (0:ℝ) < 2^r := by positivity
  have hW' : (2:ℝ)^r*(2*q) ≤ 2^r*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard + 2*2^k := by
    rw [hU,hN,pow_succ] at hW
    have : 2^r*(2*q) ≤ 2^r*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard + 2*2^k := by omega
    exact_mod_cast this
  have dens (γ : ℝ) (hγ : g ≤ 2*α-γ) := gain (β := 2*α) (γ := γ) pk pr (by linarith) hW' (gap _ hγ)
  have h58 := dens (5/8) (by unfold g; split <;> linarith)
  have five : 5*2^k < 8*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard := by
    have : (5:ℝ)*2^k < 8*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard := by linarith
    exact_mod_cast this
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m+3-1 = m+2 by omega,Nat.add_sub_cancel]
  rcases linear_shape hU hN he hr' five with s|⟨_,hw,s⟩
  · rcases s with s|⟨f,hf,s⟩
    · left
      rw [show m+3 = m+2+1 by omega,pow_succ] at s
      exact mem_insert.mpr (.inl (by omega))
    · right; left
      rw [show m+3 = m+2+1 by omega,pow_succ] at s
      exact ⟨f,hf,by omega⟩
  have hα : α ≤ 3/8 := by
    by_contra n
    have := dens (3/4) (by unfold g; rw [ite_eq_right n])
    have e : (4:ℝ)*(points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard = 3*2^(m+3) := by exact_mod_cast hw
    linarith
  rw [pow_add] at s
  rcases s with s|⟨f,R,hf,hR,s⟩
  · left
    exact mem_insert_of_mem (mem_insert.mpr (.inl (by omega)))
  right; right
  refine ⟨hα,?_⟩
  rcases hR with rfl|rfl|rfl|rfl|rfl
  · exact ⟨f,by omega,.inl (by omega)⟩
  · exact ⟨f+1,by omega,.inl (by rw [pow_succ]; omega)⟩
  · exact ⟨f,by omega,.inr (by omega)⟩
  · exact ⟨f+2,by omega,.inl (by rw [pow_add]; omega)⟩
  · exact ⟨f+1,by omega,.inr (by rw [pow_succ]; omega)⟩

/-- Above five thirty-seconds. -/
theorem cubic_list {α : ℝ} (h : 5/32 < α) : ∃ C, ∀ k ≥ 4, ∃ E : Finset ℕ, #E ≤ C*(k+1)^2 ∧
    ∀ q ∈ upperTail k α, q ∈ E ∨ (∃ s ∈ sorted {1} (k+1), q = 2^(k-2) + s) ∨
      (α ≤ 3/16 ∧ ∃ s ∈ sorted {1,3} (k-2), q = 3*2^(k-4) + s) := by
  let g := if α ≤ 3/16 then 4*α-5/8 else 4*α-3/4
  have hg : 0 < g := by unfold g; split <;> linarith
  obtain ⟨r,hr,gap⟩ := power (c := 4) hg
  obtain ⟨H,dense⟩ := two_dense' hr
  let B (k : ℕ) := (Description.book (k+1) H 1).image (·/2)
  let X (k : ℕ) := (few false (k-1) ∪ four false (k-1)).image (2^(k-2) + ·)
  let Y (k : ℕ) := (few true (k-4) ∪ four true (k-4)).image (3*2^(k-4) + ·)
  refine ⟨2*Description.constant H 1 + 2*661,fun k hk => ⟨B k ∪ (X k ∪ Y k),?_,?_⟩⟩
  · have a : #(B k) ≤ Description.constant H 1 * (k+1+1) :=
      card_image_le.trans ((Description.book_bound ..).trans (by simp))
    have t (b : Bool) (M : ℕ) (hM : M ≤ k) : #(few b M ∪ four b M) ≤ 661*(k+1)^2 := by
      have h1 := few_card b M
      have h2 := four_card b M
      have h3 := card_union_le (few b M) (four b M)
      have h4 : (M+1)^2 ≤ (k+1)^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have b : #(X k) ≤ 661*(k+1)^2 := card_image_le.trans (t _ _ (by omega))
    have c : #(Y k) ≤ 661*(k+1)^2 := card_image_le.trans (t _ _ (by omega))
    have d := card_union_le (B k) (X k ∪ Y k)
    have e := card_union_le (X k) (Y k)
    have f : k+1+1 ≤ 2*(k+1)^2 := by nlinarith
    have := Nat.mul_le_mul_left (Description.constant H 1) f
    rw [add_mul]
    have : 2*Description.constant H 1*(k+1)^2 = Description.constant H 1*(2*(k+1)^2) := by ring
    omega
  rintro q ⟨hq,hd⟩
  obtain ⟨n,U,hU,hN⟩ := homogenize hq
  have big : 2^finrank ℝ U ≤ 8*(points U 0).ncard := by
    rw [hU,hN,pow_succ]
    have : (2:ℝ)^k ≤ 8*q := by
      have : (0:ℝ) < 2^k := by positivity
      nlinarith
    have : 2^k ≤ 8*q := by exact_mod_cast this
    omega
  rcases dense big with d|⟨i,j,e,i',j',e',he,he',hr',hW⟩
  · rw [hU,hN] at d
    exact .inl (mem_union_left _ (half_book d))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm : finrank ℝ (U ⊓ LinearMap.ker ((tie i j e).prod (tie i' j' e')) :
      Submodule ℝ (Fin n → ℝ)) = m+3 := by omega
  set N := (points (U ⊓ LinearMap.ker ((tie i j e).prod (tie i' j' e'))) 0).ncard
  have pk : (0:ℝ) < 2^(m+3) := by positivity
  have pr : (0:ℝ) < 2^r := by positivity
  have hW' : (2:ℝ)^r*(2*q) ≤ 2^r*N + 4*2^(m+3) := by
    rw [hU,hN,show m+4+1 = m+3+2 by omega,pow_add 2 (m+3) 2] at hW
    have : 2^r*(2*q) ≤ 2^r*N + 4*2^(m+3) := by omega
    exact_mod_cast this
  have hd' : 4*α*2^(m+3) ≤ 2*q := by
    rw [show m+4 = m+3+1 by omega,pow_succ] at hd
    linarith
  have dens (γ : ℝ) (hγ : g ≤ 4*α-γ) := gain (β := 4*α) (γ := γ) pk pr hd' hW' (gap _ hγ)
  have h58 := dens (5/8) (by unfold g; split <;> linarith)
  have five : 5*2^(m+3) < 8*N := by
    have : (5:ℝ)*2^(m+3) < 8*N := by linarith
    exact_mod_cast this
  rcases cubic_shape hN he he' hm five with ⟨s,e,t⟩|⟨hw,_,s,e,t⟩
  · have eq : q = 2^(m+4-2) + s := by
      rw [show m+4-2 = m+2 by omega]
      rw [show m+3 = m+2+1 by omega,pow_succ] at e
      omega
    rcases t with t|t|t
    · exact .inl (mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨s,mem_union_left _ (mem_few t),eq.symm⟩)))
    · exact .inr (.inl ⟨s,mem_sorted (three_sorted t),eq⟩)
    · exact .inl (mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨s,mem_union_right _ (mem_four t),eq.symm⟩)))
  have hα : α ≤ 3/16 := by
    by_contra n
    have := dens (3/4) (by unfold g; rw [ite_eq_right n])
    have e : (4:ℝ)*N = 3*2^(m+3) := by exact_mod_cast hw
    linarith
  have eq : q = 3*2^(m+4-4) + s := by
    rw [show m+4-4 = m by omega]
    rw [pow_add] at e
    omega
  rcases t with t|t|t
  · exact .inl (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨s,mem_union_left _ (mem_few t),eq.symm⟩)))
  · exact .inr (.inr ⟨hα,s,mem_sorted (three_sorted t),eq⟩)
  · exact .inl (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨s,mem_union_right _ (mem_four t),eq.symm⟩)))

/-- The number of sizes above five thirty-seconds. -/
theorem cubic_upper {α : ℝ} (h : 5/32 < α) : ∃ C, ∀ k ≥ 4,
    12*(upperTail k α).ncard ≤ (if α ≤ 3/16 then 9 else 1)*k^3 + C*(k+1)^2 := by
  obtain ⟨C,hC⟩ := cubic_list h
  refine ⟨12*C+9*216,fun k hk => ?_⟩
  obtain ⟨E,hE,sub⟩ := hC k hk
  let A := (sorted {1} (k+1)).image (2^(k-2) + ·)
  let D := if α ≤ 3/16 then (sorted {1,3} (k-2)).image (3*2^(k-4) + ·) else ∅
  have s : upperTail k α ⊆ ((E ∪ (A ∪ D) : Finset ℕ) : Set ℕ) := by
    intro q hq
    rw [mem_coe]
    rcases sub q hq with e|⟨s,hs,e⟩|⟨ha,s,hs,e⟩
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨s,hs,e.symm⟩))
    · refine mem_union_right _ (mem_union_right _ ?_)
      unfold D
      rw [ite_eq_left ha]
      exact mem_image.mpr ⟨s,hs,e.symm⟩
  have le := Set.ncard_le_ncard s
  rw [Set.ncard_coe_finset] at le
  have u := card_union_le E (A ∪ D)
  have v := card_union_le A D
  have a : #A ≤ _ := card_image_le
  have a' := sorted_card {1} (k+1)
  rw [card_singleton,one_pow,one_mul] at a'
  have poly : (k+1+5)*(k+1+4)*(k+1+3)+6*(k+1+3)^2 ≤ k^3 + 216*(k+1)^2 := by
    linarith [Nat.zero_le k,Nat.zero_le (k^2)]
  have hD : 12*#D ≤ if α ≤ 3/16 then 8*(k^3 + 216*(k+1)^2) else 0 := by
    unfold D
    split
    · have d := sorted_card {1,3} (k-2)
      have c : #((sorted {1,3} (k-2)).image (3*2^(k-4) + ·)) ≤ _ := card_image_le
      rw [show #({1,3} : Finset ℕ) = 2 by rfl] at d
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
      rw [Nat.add_sub_cancel] at d c ⊢
      have : (m+5)*(m+4)*(m+3)+6*(m+3)^2 ≤ (m+2)^3 + 216*(m+2+1)^2 := by
        linarith [Nat.zero_le m,Nat.zero_le (m^2)]
      omega
    · simp
  split at hD <;> rename_i ha <;> simp only [ha,↓reduceIte] <;> linarith

end CubeSections.Signs
