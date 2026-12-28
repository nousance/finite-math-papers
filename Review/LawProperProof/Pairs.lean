module

public import Review.LawProperProof.Shorter

/-! Two distinct patterns on one side or two patterns on opposite sides hold
together with an exponentially smaller probability. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {m n k : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {a : ι → F}
  {q : ℕ} [Fact q.Prime] {b : ι → ZMod q}

theorem hit_mass {α : Type} [LinearOrder α] [Fintype α] (f : Row α a) (n : ℕ) :
    mass w (fun X : Matrix α (Fin n) ι => Hit f X) = colMass a w f ^ n :=
  mass_columns (w := w) (fun x : α → ι => Sat f (fun i => a (x i)))

theorem colMass_nonneg {α : Type} [LinearOrder α] [Fintype α] (hw : ∀ i, 0 ≤ w i) (f : Row α a) :
    0 ≤ colMass a w f :=
  sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun _ _ => hw _) le_rfl

theorem same_side (hp : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hb : Function.Injective b)
    (ref : SameProducts a b) {f f' : Row (Fin m) a} (hf : f ∈ patterns univ k)
    (hf' : f' ∈ patterns univ k) (hne : f ≠ f') (n : ℕ) :
    mass w (fun X : Matrix (Fin m) (Fin n) ι => Hit f X ∧ Hit f' X) ≤ Exact.base a w (k+1) ^ n := by
  have e : (fun X : Matrix (Fin m) (Fin n) ι => Hit f X ∧ Hit f' X) =
      fun X => ∀ j, Sat f (fun i => a (X.col j i)) ∧ Sat f' (fun i => a (X.col j i)) := by
    funext X
    exact propext ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩
  rw [e,mass_columns (w := w) (fun x : Fin m → ι => Sat f (fun i => a (x i)) ∧ Sat f' (fun i => a (x i)))]
  refine pow_le_pow_left₀ (sum_nonneg fun x _ => ?_)
    ((le_of_eq (sum_congr rfl fun x _ => ?_)).trans (pairMass_le ref hp hs hb hf hf' hne)) n
  · split
    · exact prod_nonneg fun _ _ => (hp _).le
    · exact le_rfl
  · by_cases h : Sat f (fun i => a (x i)) ∧ Sat f' (fun i => a (x i))
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]

/-- The row that a marked row copies. -/
def target {α : Type} (f : Row α a) (i : α) : α := match f i with | some (some (r,_)) => r | _ => i

/-- The rows that a pattern reads. -/
def used {α : Type} [LinearOrder α] [Fintype α] (f : Row α a) : Finset α :=
  marked f ∪ (marked f).image (target f)

theorem card_used {α : Type} [LinearOrder α] [Fintype α] {f : Row α a} (hf : f ∈ patterns univ k) :
    #(used f) ≤ 2*k := by
  have := (mem_patterns.mp hf).2
  refine (card_union_le _ _).trans ?_
  have := card_image_le (s := marked f) (f := target f)
  omega

theorem hit_congr {α β : Type} [LinearOrder α] [Fintype α] [Fintype β] {f : Row α a} {X Y : Matrix α β ι}
    (h : ∀ i ∈ used f, ∀ j, X i j = Y i j) : Hit f X ↔ Hit f Y := by
  refine forall_congr' fun j => forall_congr' fun i => and_congr ?_ ?_
  · refine imp_congr_right fun e => ?_
    change a (X i j) = 0 ↔ a (Y i j) = 0
    rw [h i (mem_union_left _ (mem_marked.mpr (by simp [e]))) j]
  · refine forall_congr' fun r => forall_congr' fun g => imp_congr_right fun e => ?_
    have hi : i ∈ marked f := mem_marked.mpr (by simp [e])
    have hr : r ∈ used f := mem_union_right _ (mem_image.mpr ⟨i,hi,by simp [target,e]⟩)
    change a (X i j) = (g:F) * a (X r j) ↔ a (Y i j) = (g:F) * a (Y r j)
    rw [h i (mem_union_left _ hi) j,h r hr j]

theorem opposite_sides (hp : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hb : Function.Injective b)
    (ref : SameProducts a b) {f f' : Row (Fin n) a} (hf : f ∈ patterns univ k)
    (hf' : f' ∈ patterns univ k) {M : ℝ} (hM : Exact.base a w k ≤ M) (hM0 : 0 < M) (hM1 : M ≤ 1)
    (hn : 2*k ≤ n) :
    mass w (fun X : Matrix (Fin n) (Fin n) ι => Hit f X ∧ Hit f' Xᵀ) ≤ (M^(2*k))⁻¹ * (M^2)^n := by
  let S := used f
  let e := keep S
  let g := Function.Embedding.refl (Fin n)
  have hSn : #S ≤ n := by simpa using card_le_univ S
  have hS : #S ≤ 2*k := card_used hf
  let B (Z : Matrix (Fin (n-#S)) (Fin n) ι) : Prop := Hit f' Zᵀ
  have h1 := mass_rect_le (w := w) e g hp hs (fun X : Matrix (Fin n) (Fin n) ι => Hit f X) (fun _ => B)
    (fun X Y => by
      apply hit_congr
      intro i hi j
      rw [replace_out]
      rintro ⟨⟨u,v⟩,huv⟩
      have : e u = i := congrArg Prod.fst huv
      exact keep_notMem S u (this ▸ hi)) (fun _ _ _ => Iff.rfl) (b := M^(n-#S)) (fun _ => by
      rw [mass_transpose (w := w) (fun Z : Matrix (Fin n) (Fin (n-#S)) ι => Hit f' Z),hit_mass]
      exact pow_le_pow_left₀ (colMass_nonneg (fun i => (hp i).le) f')
        ((colMass_le ref hp hs hb hf').trans hM) _)
  refine (mass_mono hp ?_).trans (h1.trans ?_)
  · intro X hX
    exact ⟨hX.1,fun i => hX.2 (e i)⟩
  · rw [hit_mass]
    have h2 : colMass a w f ^ n ≤ M^n := pow_le_pow_left₀ (colMass_nonneg (fun i => (hp i).le) f)
      ((colMass_le ref hp hs hb hf).trans hM) n
    have h3 : M^(n-#S) ≤ (M^(2*k))⁻¹ * M^n := by
      rw [← div_eq_inv_mul,le_div_iff₀ (pow_pos hM0 _),← pow_add]
      exact pow_le_pow_of_le_one hM0.le hM1 (by omega)
    calc
      _ ≤ M^n * ((M^(2*k))⁻¹ * M^n) := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul]; ring

/-- In a large square a pattern gives a vanishing minor of order `n-k`. -/
theorem Hit.minor {f : Row (Fin n) a} (hf : f ∈ patterns univ k) (hk : 0 < k) (hn : k + 2 ≤ n)
    {X : Matrix (Fin n) (Fin n) ι} (h : Hit f X) : Minor (n-k) (X.map a) := by
  obtain ⟨adm,hc⟩ := mem_patterns.mp hf
  obtain ⟨i,hi⟩ : (marked f).Nonempty := card_pos.mp (by omega)
  obtain ⟨r,c,hri,hrel⟩ : ∃ r : Fin n, ∃ c : F, r ≠ i ∧ ∀ j, a (X i j) = c * a (X r j) := by
    rcases e : f i with _ | _ | ⟨r,g⟩
    · exact (mem_marked.mp hi e).elim
    · obtain ⟨r,hr⟩ := exists_mem_ne (s := (univ : Finset (Fin n))) (by simp; omega) i
      exact ⟨r,0,hr.2,fun j => by rw [zero_mul]; exact (h j i).1 e⟩
    · exact ⟨r,g,(adm.2 i r g e).2.1.ne,fun j => (h j i).2 r g e⟩
  have hpair : #({i,r} : Finset (Fin n)) = 2 := card_pair hri.symm
  obtain ⟨T,hT,_,hTc⟩ := exists_subsuperset_card_eq (subset_univ ({i,r} : Finset (Fin n)))
    (show #({i,r} : Finset (Fin n)) ≤ n-k by omega) (by simp)
  let ρ := T.orderEmbOfFin hTc
  have hmem (x : Fin n) (hx : x ∈ T) : ∃ u, ρ u = x := by
    have : x ∈ Set.range ρ := by rw [T.range_orderEmbOfFin hTc]; exact hx
    exact this
  obtain ⟨u,hu⟩ := hmem i (hT (by simp))
  obtain ⟨v,hv⟩ := hmem r (hT (by simp))
  have huv : u ≠ v := fun e => hri (by rw [← hu,← hv,e])
  refine ⟨ρ,Fin.castLEOrderEmb (Nat.sub_le n k),?_⟩
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨Pi.single u 1 - c • Pi.single v 1,?_,?_⟩
  · intro e
    have := congrFun e u
    simp [huv] at this
  · rw [Matrix.sub_vecMul,Matrix.smul_vecMul,Matrix.single_one_vecMul,Matrix.single_one_vecMul]
    funext j
    simp only [Pi.sub_apply,Pi.smul_apply,Matrix.row,Matrix.submatrix_apply,Matrix.map_apply,hu,hv,
      Pi.zero_apply,smul_eq_mul]
    rw [hrel,sub_self]

end JSS.Proper
