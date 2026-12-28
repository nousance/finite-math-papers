module
public import Review.ExpansionProof.PentCountChart
public import Review.ExpansionProof.PentCountOrbit
public import Review.ExpansionProof.PentCountCore
public import Review.ExpansionProof.HexadGain

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Function Core
open scoped Classical


/-!
# Five-dimensional active reduced cores at half mass

Every core has eight labels. The accepted space is exactly a signed
placement of the singleton array with the two doubled directions.
There are 8! times 2^8 codes, each space counted 64 times.
-/

variable {s r : ℕ} {V : Space s}

private theorem five_chart_of_mem (h : s = 5 + r) (hv : V ∈ cores s r) :
    ∃ P : Chart V 5, Nonempty (Pentagon P) := by
  obtain ⟨hr,hd,hs,hc⟩ := mem_cores.mp hv
  have he : finrank ℝ V = 5 := Nat.add_right_cancel (hd.trans h)
  have hP := exists_chart V
  rw [he] at hP hc
  exact hr.pentagon hP.some hs hc

theorem labels_cores_five (h : s = 5 + r) (hv : V ∈ cores s r) : s = 8 := by
  obtain ⟨_,⟨D⟩⟩ := five_chart_of_mem h hv
  exact D.labels

theorem mem_cores_five {W : Space 8} :
    W ∈ cores 8 3 ↔ ∃ c : Pent.Code, Pent.decode c = W := by
  constructor
  · intro hw
    obtain ⟨_,⟨D⟩⟩ := five_chart_of_mem (by decide : 8 = 5 + 3) hw
    exact Pent.of_chart D
  · rintro ⟨c,rfl⟩
    exact Pent.decode_mem c

private theorem range_eq {α β : Type} [Fintype α] [DecidableEq β]
    (S : Finset β) (f : α → β) (h : ∀ w, w ∈ S ↔ ∃ a, f a = w) :
    S = univ.image f := by
  ext w
  simp only [h,mem_image,mem_univ,true_and]

theorem card_cores_five (s r : ℕ) (h : s = 5 + r) :
    (cores s r).card = if r = 3 then 161280 else 0 := by
  by_cases hr : r = 3
  · subst r
    subst s
    rw [ite_eq_left rfl]
    have he := range_eq (cores 8 3) Pent.decode (fun _ => mem_cores_five)
    exact (congrArg Finset.card he).trans Pent.orbit_card
  · rw [ite_eq_right hr,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro V hv
    have hs := labels_cores_five h hv
    omega

theorem gain_cores_five (h : s = 5 + r) (hv : V ∈ cores s r) : gain V = 0 := by
  obtain ⟨hr,hd,hs,hc⟩ := mem_cores.mp hv
  have he : finrank ℝ V = 5 := Nat.add_right_cancel (hd.trans h)
  exact hr.gain_zero hs hc he.ge

end FiniteMath.Boundary.Expansion.Lift
end
