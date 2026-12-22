import Order67ThirteenHighElevenZeroSixSpokeMixedCover
import Mathlib

namespace Erdos151.Order67

open Finset

private def mixedSevenPairs : List (Finset (Fin 6)) :=
  [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5},
   {1, 2}, {1, 3}, {1, 4}, {1, 5},
   {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]

def mixedSevenCapProfiles : List (Fin 6 → Fin 3) :=
  [fun _ => 0] ++
  (List.finRange 6).map (fun a x => if x = a then 1 else 0) ++
  (List.finRange 6).map (fun a x => if x = a then 2 else 0) ++
  mixedSevenPairs.map (fun s x => if x ∈ s then 1 else 0)

private def mixedSevenCheckRow (i : Fin 38) : Bool :=
  mixedSevenCapProfiles.all (fun d =>
    (List.finRange 3).all (fun j => decide (checkMixedCoverSeven i d j)))

theorem mixedSevenAtlasCheck0 : mixedSevenCheckRow ⟨0, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck1 : mixedSevenCheckRow ⟨1, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck2 : mixedSevenCheckRow ⟨2, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck3 : mixedSevenCheckRow ⟨3, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck4 : mixedSevenCheckRow ⟨4, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck5 : mixedSevenCheckRow ⟨5, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck6 : mixedSevenCheckRow ⟨6, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck7 : mixedSevenCheckRow ⟨7, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck8 : mixedSevenCheckRow ⟨8, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck9 : mixedSevenCheckRow ⟨9, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck10 : mixedSevenCheckRow ⟨10, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck11 : mixedSevenCheckRow ⟨11, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck12 : mixedSevenCheckRow ⟨12, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck13 : mixedSevenCheckRow ⟨13, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck14 : mixedSevenCheckRow ⟨14, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck15 : mixedSevenCheckRow ⟨15, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck16 : mixedSevenCheckRow ⟨16, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck17 : mixedSevenCheckRow ⟨17, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck18 : mixedSevenCheckRow ⟨18, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck19 : mixedSevenCheckRow ⟨19, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck20 : mixedSevenCheckRow ⟨20, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck21 : mixedSevenCheckRow ⟨21, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck22 : mixedSevenCheckRow ⟨22, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck23 : mixedSevenCheckRow ⟨23, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck24 : mixedSevenCheckRow ⟨24, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck25 : mixedSevenCheckRow ⟨25, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck26 : mixedSevenCheckRow ⟨26, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck27 : mixedSevenCheckRow ⟨27, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck28 : mixedSevenCheckRow ⟨28, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck29 : mixedSevenCheckRow ⟨29, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck30 : mixedSevenCheckRow ⟨30, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck31 : mixedSevenCheckRow ⟨31, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck32 : mixedSevenCheckRow ⟨32, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck33 : mixedSevenCheckRow ⟨33, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck34 : mixedSevenCheckRow ⟨34, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck35 : mixedSevenCheckRow ⟨35, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck36 : mixedSevenCheckRow ⟨36, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheck37 : mixedSevenCheckRow ⟨37, by decide⟩ = true := by
  decide

theorem mixedSevenAtlasCheckAll (i : Fin 38) : mixedSevenCheckRow i = true := by
  fin_cases i
  · exact mixedSevenAtlasCheck0
  · exact mixedSevenAtlasCheck1
  · exact mixedSevenAtlasCheck2
  · exact mixedSevenAtlasCheck3
  · exact mixedSevenAtlasCheck4
  · exact mixedSevenAtlasCheck5
  · exact mixedSevenAtlasCheck6
  · exact mixedSevenAtlasCheck7
  · exact mixedSevenAtlasCheck8
  · exact mixedSevenAtlasCheck9
  · exact mixedSevenAtlasCheck10
  · exact mixedSevenAtlasCheck11
  · exact mixedSevenAtlasCheck12
  · exact mixedSevenAtlasCheck13
  · exact mixedSevenAtlasCheck14
  · exact mixedSevenAtlasCheck15
  · exact mixedSevenAtlasCheck16
  · exact mixedSevenAtlasCheck17
  · exact mixedSevenAtlasCheck18
  · exact mixedSevenAtlasCheck19
  · exact mixedSevenAtlasCheck20
  · exact mixedSevenAtlasCheck21
  · exact mixedSevenAtlasCheck22
  · exact mixedSevenAtlasCheck23
  · exact mixedSevenAtlasCheck24
  · exact mixedSevenAtlasCheck25
  · exact mixedSevenAtlasCheck26
  · exact mixedSevenAtlasCheck27
  · exact mixedSevenAtlasCheck28
  · exact mixedSevenAtlasCheck29
  · exact mixedSevenAtlasCheck30
  · exact mixedSevenAtlasCheck31
  · exact mixedSevenAtlasCheck32
  · exact mixedSevenAtlasCheck33
  · exact mixedSevenAtlasCheck34
  · exact mixedSevenAtlasCheck35
  · exact mixedSevenAtlasCheck36
  · exact mixedSevenAtlasCheck37

theorem mixedSevenCheck_of_profile (i : Fin 38) (d : Fin 6 → Fin 3)
    (hProfile : d ∈ mixedSevenCapProfiles) (j : Fin 3) :
    checkMixedCoverSeven i d j := by
  have hi : mixedSevenCapProfiles.all (fun d =>
      (List.finRange 3).all (fun j => decide (checkMixedCoverSeven i d j))) = true :=
    mixedSevenAtlasCheckAll i
  have hd := (List.all_eq_true.mp hi) d hProfile
  exact of_decide_eq_true ((List.all_eq_true.mp hd) j (List.mem_finRange j))

end Erdos151.Order67
