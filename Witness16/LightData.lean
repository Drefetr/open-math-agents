import Witness16.Bank

/-!
Seven possible eight-position links. Check each link independently.
The three types of adjacent-light move below suffice for both prices.
-/
namespace Erdos151.Witness16
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private theorem test0 : lightTest forms (lightLinks[0]?.getD []) = true := by
  decide +kernel

private theorem test1 : lightTest forms (lightLinks[1]?.getD []) = true := by
  decide +kernel

private theorem test2 : lightTest forms (lightLinks[2]?.getD []) = true := by
  decide +kernel

private theorem test3 : lightTest forms (lightLinks[3]?.getD []) = true := by
  decide +kernel

private theorem test4 : lightTest forms (lightLinks[4]?.getD []) = true := by
  decide +kernel

private theorem test5 : lightTest forms (lightLinks[5]?.getD []) = true := by
  decide +kernel

private theorem test6 : lightTest forms (lightLinks[6]?.getD []) = true := by
  decide +kernel

theorem light_checked : lightLinks.all (lightTest forms) = true := by
  have all (r : List (List Nat)) (n : Nat) (len : r.length = n)
      (h : ∀ i : Fin n, lightTest forms (r[i.val]?.getD []) = true) :
      r.all (lightTest forms) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have res := h ⟨i,by omega⟩
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using res
  apply all lightLinks 7 rfl
  rintro ⟨i,hi⟩
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6

theorem pair12_checked : pairTest forms moves 1 2 = true := by decide +kernel
theorem pair22_checked : pairTest forms moves 2 2 = true := by decide +kernel
theorem pair23_checked : pairTest forms moves 2 3 = true := by decide +kernel

theorem pairs_checked {a c : Nat} (h : (a,c) ∈ [(1,2),(2,2),(2,3)]) :
    pairTest forms moves a c = true := by
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pair12_checked
  · exact pair22_checked
  · exact pair23_checked

end Erdos151.Witness16
