import Order67ThirteenHighElevenZeroSixSpokeMixedCover
import Mathlib

set_option maxRecDepth 10000

namespace Erdos151.Order67

open Finset

private def mixedSixMProfiles : List (Finset (Fin 7)) := [
  {(0 : Fin 7), (1 : Fin 7), (2 : Fin 7), (3 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (2 : Fin 7), (4 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (2 : Fin 7), (5 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (2 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (3 : Fin 7), (4 : Fin 7)},
  {(0 : Fin 7), (1 : Fin 7), (3 : Fin 7), (5 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (3 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (4 : Fin 7), (5 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (4 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (1 : Fin 7), (5 : Fin 7), (6 : Fin 7)},
  {(0 : Fin 7), (2 : Fin 7), (3 : Fin 7), (4 : Fin 7)}, {(0 : Fin 7), (2 : Fin 7), (3 : Fin 7), (5 : Fin 7)}, {(0 : Fin 7), (2 : Fin 7), (3 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (2 : Fin 7), (4 : Fin 7), (5 : Fin 7)}, {(0 : Fin 7), (2 : Fin 7), (4 : Fin 7), (6 : Fin 7)},
  {(0 : Fin 7), (2 : Fin 7), (5 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (3 : Fin 7), (4 : Fin 7), (5 : Fin 7)}, {(0 : Fin 7), (3 : Fin 7), (4 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (3 : Fin 7), (5 : Fin 7), (6 : Fin 7)}, {(0 : Fin 7), (4 : Fin 7), (5 : Fin 7), (6 : Fin 7)},
  {(1 : Fin 7), (2 : Fin 7), (3 : Fin 7), (4 : Fin 7)}, {(1 : Fin 7), (2 : Fin 7), (3 : Fin 7), (5 : Fin 7)}, {(1 : Fin 7), (2 : Fin 7), (3 : Fin 7), (6 : Fin 7)}, {(1 : Fin 7), (2 : Fin 7), (4 : Fin 7), (5 : Fin 7)}, {(1 : Fin 7), (2 : Fin 7), (4 : Fin 7), (6 : Fin 7)},
  {(1 : Fin 7), (2 : Fin 7), (5 : Fin 7), (6 : Fin 7)}, {(1 : Fin 7), (3 : Fin 7), (4 : Fin 7), (5 : Fin 7)}, {(1 : Fin 7), (3 : Fin 7), (4 : Fin 7), (6 : Fin 7)}, {(1 : Fin 7), (3 : Fin 7), (5 : Fin 7), (6 : Fin 7)}, {(1 : Fin 7), (4 : Fin 7), (5 : Fin 7), (6 : Fin 7)},
  {(2 : Fin 7), (3 : Fin 7), (4 : Fin 7), (5 : Fin 7)}, {(2 : Fin 7), (3 : Fin 7), (4 : Fin 7), (6 : Fin 7)}, {(2 : Fin 7), (3 : Fin 7), (5 : Fin 7), (6 : Fin 7)}, {(2 : Fin 7), (4 : Fin 7), (5 : Fin 7), (6 : Fin 7)}, {(3 : Fin 7), (4 : Fin 7), (5 : Fin 7), (6 : Fin 7)}
]

private def mixedSixCheckRow (i : Fin 107) : Bool :=
  mixedSixMProfiles.all (fun M => decide (checkMixedCoverSix i M))

theorem mixedSixAtlasCheck0 : mixedSixCheckRow ⟨0, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck1 : mixedSixCheckRow ⟨1, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck2 : mixedSixCheckRow ⟨2, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck3 : mixedSixCheckRow ⟨3, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck4 : mixedSixCheckRow ⟨4, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck5 : mixedSixCheckRow ⟨5, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck6 : mixedSixCheckRow ⟨6, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck7 : mixedSixCheckRow ⟨7, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck8 : mixedSixCheckRow ⟨8, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck9 : mixedSixCheckRow ⟨9, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck10 : mixedSixCheckRow ⟨10, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck11 : mixedSixCheckRow ⟨11, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck12 : mixedSixCheckRow ⟨12, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck13 : mixedSixCheckRow ⟨13, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck14 : mixedSixCheckRow ⟨14, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck15 : mixedSixCheckRow ⟨15, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck16 : mixedSixCheckRow ⟨16, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck17 : mixedSixCheckRow ⟨17, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck18 : mixedSixCheckRow ⟨18, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck19 : mixedSixCheckRow ⟨19, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck20 : mixedSixCheckRow ⟨20, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck21 : mixedSixCheckRow ⟨21, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck22 : mixedSixCheckRow ⟨22, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck23 : mixedSixCheckRow ⟨23, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck24 : mixedSixCheckRow ⟨24, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck25 : mixedSixCheckRow ⟨25, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck26 : mixedSixCheckRow ⟨26, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck27 : mixedSixCheckRow ⟨27, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck28 : mixedSixCheckRow ⟨28, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck29 : mixedSixCheckRow ⟨29, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck30 : mixedSixCheckRow ⟨30, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck31 : mixedSixCheckRow ⟨31, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck32 : mixedSixCheckRow ⟨32, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck33 : mixedSixCheckRow ⟨33, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck34 : mixedSixCheckRow ⟨34, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck35 : mixedSixCheckRow ⟨35, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck36 : mixedSixCheckRow ⟨36, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck37 : mixedSixCheckRow ⟨37, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck38 : mixedSixCheckRow ⟨38, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck39 : mixedSixCheckRow ⟨39, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck40 : mixedSixCheckRow ⟨40, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck41 : mixedSixCheckRow ⟨41, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck42 : mixedSixCheckRow ⟨42, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck43 : mixedSixCheckRow ⟨43, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck44 : mixedSixCheckRow ⟨44, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck45 : mixedSixCheckRow ⟨45, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck46 : mixedSixCheckRow ⟨46, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck47 : mixedSixCheckRow ⟨47, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck48 : mixedSixCheckRow ⟨48, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck49 : mixedSixCheckRow ⟨49, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck50 : mixedSixCheckRow ⟨50, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck51 : mixedSixCheckRow ⟨51, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck52 : mixedSixCheckRow ⟨52, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck53 : mixedSixCheckRow ⟨53, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck54 : mixedSixCheckRow ⟨54, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck55 : mixedSixCheckRow ⟨55, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck56 : mixedSixCheckRow ⟨56, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck57 : mixedSixCheckRow ⟨57, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck58 : mixedSixCheckRow ⟨58, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck59 : mixedSixCheckRow ⟨59, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck60 : mixedSixCheckRow ⟨60, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck61 : mixedSixCheckRow ⟨61, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck62 : mixedSixCheckRow ⟨62, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck63 : mixedSixCheckRow ⟨63, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck64 : mixedSixCheckRow ⟨64, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck65 : mixedSixCheckRow ⟨65, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck66 : mixedSixCheckRow ⟨66, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck67 : mixedSixCheckRow ⟨67, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck68 : mixedSixCheckRow ⟨68, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck69 : mixedSixCheckRow ⟨69, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck70 : mixedSixCheckRow ⟨70, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck71 : mixedSixCheckRow ⟨71, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck72 : mixedSixCheckRow ⟨72, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck73 : mixedSixCheckRow ⟨73, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck74 : mixedSixCheckRow ⟨74, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck75 : mixedSixCheckRow ⟨75, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck76 : mixedSixCheckRow ⟨76, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck77 : mixedSixCheckRow ⟨77, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck78 : mixedSixCheckRow ⟨78, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck79 : mixedSixCheckRow ⟨79, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck80 : mixedSixCheckRow ⟨80, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck81 : mixedSixCheckRow ⟨81, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck82 : mixedSixCheckRow ⟨82, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck83 : mixedSixCheckRow ⟨83, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck84 : mixedSixCheckRow ⟨84, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck85 : mixedSixCheckRow ⟨85, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck86 : mixedSixCheckRow ⟨86, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck87 : mixedSixCheckRow ⟨87, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck88 : mixedSixCheckRow ⟨88, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck89 : mixedSixCheckRow ⟨89, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck90 : mixedSixCheckRow ⟨90, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck91 : mixedSixCheckRow ⟨91, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck92 : mixedSixCheckRow ⟨92, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck93 : mixedSixCheckRow ⟨93, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck94 : mixedSixCheckRow ⟨94, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck95 : mixedSixCheckRow ⟨95, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck96 : mixedSixCheckRow ⟨96, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck97 : mixedSixCheckRow ⟨97, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck98 : mixedSixCheckRow ⟨98, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck99 : mixedSixCheckRow ⟨99, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck100 : mixedSixCheckRow ⟨100, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck101 : mixedSixCheckRow ⟨101, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck102 : mixedSixCheckRow ⟨102, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck103 : mixedSixCheckRow ⟨103, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck104 : mixedSixCheckRow ⟨104, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck105 : mixedSixCheckRow ⟨105, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheck106 : mixedSixCheckRow ⟨106, by decide⟩ = true := by
  decide

theorem mixedSixAtlasCheckAll (i : Fin 107) : mixedSixCheckRow i = true := by
  fin_cases i
  · exact mixedSixAtlasCheck0
  · exact mixedSixAtlasCheck1
  · exact mixedSixAtlasCheck2
  · exact mixedSixAtlasCheck3
  · exact mixedSixAtlasCheck4
  · exact mixedSixAtlasCheck5
  · exact mixedSixAtlasCheck6
  · exact mixedSixAtlasCheck7
  · exact mixedSixAtlasCheck8
  · exact mixedSixAtlasCheck9
  · exact mixedSixAtlasCheck10
  · exact mixedSixAtlasCheck11
  · exact mixedSixAtlasCheck12
  · exact mixedSixAtlasCheck13
  · exact mixedSixAtlasCheck14
  · exact mixedSixAtlasCheck15
  · exact mixedSixAtlasCheck16
  · exact mixedSixAtlasCheck17
  · exact mixedSixAtlasCheck18
  · exact mixedSixAtlasCheck19
  · exact mixedSixAtlasCheck20
  · exact mixedSixAtlasCheck21
  · exact mixedSixAtlasCheck22
  · exact mixedSixAtlasCheck23
  · exact mixedSixAtlasCheck24
  · exact mixedSixAtlasCheck25
  · exact mixedSixAtlasCheck26
  · exact mixedSixAtlasCheck27
  · exact mixedSixAtlasCheck28
  · exact mixedSixAtlasCheck29
  · exact mixedSixAtlasCheck30
  · exact mixedSixAtlasCheck31
  · exact mixedSixAtlasCheck32
  · exact mixedSixAtlasCheck33
  · exact mixedSixAtlasCheck34
  · exact mixedSixAtlasCheck35
  · exact mixedSixAtlasCheck36
  · exact mixedSixAtlasCheck37
  · exact mixedSixAtlasCheck38
  · exact mixedSixAtlasCheck39
  · exact mixedSixAtlasCheck40
  · exact mixedSixAtlasCheck41
  · exact mixedSixAtlasCheck42
  · exact mixedSixAtlasCheck43
  · exact mixedSixAtlasCheck44
  · exact mixedSixAtlasCheck45
  · exact mixedSixAtlasCheck46
  · exact mixedSixAtlasCheck47
  · exact mixedSixAtlasCheck48
  · exact mixedSixAtlasCheck49
  · exact mixedSixAtlasCheck50
  · exact mixedSixAtlasCheck51
  · exact mixedSixAtlasCheck52
  · exact mixedSixAtlasCheck53
  · exact mixedSixAtlasCheck54
  · exact mixedSixAtlasCheck55
  · exact mixedSixAtlasCheck56
  · exact mixedSixAtlasCheck57
  · exact mixedSixAtlasCheck58
  · exact mixedSixAtlasCheck59
  · exact mixedSixAtlasCheck60
  · exact mixedSixAtlasCheck61
  · exact mixedSixAtlasCheck62
  · exact mixedSixAtlasCheck63
  · exact mixedSixAtlasCheck64
  · exact mixedSixAtlasCheck65
  · exact mixedSixAtlasCheck66
  · exact mixedSixAtlasCheck67
  · exact mixedSixAtlasCheck68
  · exact mixedSixAtlasCheck69
  · exact mixedSixAtlasCheck70
  · exact mixedSixAtlasCheck71
  · exact mixedSixAtlasCheck72
  · exact mixedSixAtlasCheck73
  · exact mixedSixAtlasCheck74
  · exact mixedSixAtlasCheck75
  · exact mixedSixAtlasCheck76
  · exact mixedSixAtlasCheck77
  · exact mixedSixAtlasCheck78
  · exact mixedSixAtlasCheck79
  · exact mixedSixAtlasCheck80
  · exact mixedSixAtlasCheck81
  · exact mixedSixAtlasCheck82
  · exact mixedSixAtlasCheck83
  · exact mixedSixAtlasCheck84
  · exact mixedSixAtlasCheck85
  · exact mixedSixAtlasCheck86
  · exact mixedSixAtlasCheck87
  · exact mixedSixAtlasCheck88
  · exact mixedSixAtlasCheck89
  · exact mixedSixAtlasCheck90
  · exact mixedSixAtlasCheck91
  · exact mixedSixAtlasCheck92
  · exact mixedSixAtlasCheck93
  · exact mixedSixAtlasCheck94
  · exact mixedSixAtlasCheck95
  · exact mixedSixAtlasCheck96
  · exact mixedSixAtlasCheck97
  · exact mixedSixAtlasCheck98
  · exact mixedSixAtlasCheck99
  · exact mixedSixAtlasCheck100
  · exact mixedSixAtlasCheck101
  · exact mixedSixAtlasCheck102
  · exact mixedSixAtlasCheck103
  · exact mixedSixAtlasCheck104
  · exact mixedSixAtlasCheck105
  · exact mixedSixAtlasCheck106

theorem mixedSixMProfiles_complete (M : Finset (Fin 7)) (hM : M.card = 4) :
    M ∈ mixedSixMProfiles := by
  have hTable : mixedSixMProfiles.toFinset = (univ : Finset (Fin 7)).powersetCard 4 := by
    decide
  have hMem : M ∈ (univ : Finset (Fin 7)).powersetCard 4 := by
    rw [Finset.mem_powersetCard]
    exact ⟨subset_univ _, hM⟩
  rw [← hTable] at hMem
  exact List.mem_toFinset.mp hMem

theorem mixedSixCheck_of_profile (i : Fin 107) (M : Finset (Fin 7))
    (hProfile : M ∈ mixedSixMProfiles) : checkMixedCoverSix i M := by
  have hi : mixedSixMProfiles.all (fun M => decide (checkMixedCoverSix i M)) = true :=
    mixedSixAtlasCheckAll i
  exact of_decide_eq_true ((List.all_eq_true.mp hi) M hProfile)

theorem mixedSixCheck_all (i : Fin 107) (M : Finset (Fin 7)) : checkMixedCoverSix i M := by
  by_cases hM : M.card = 4
  · exact mixedSixCheck_of_profile i M (mixedSixMProfiles_complete M hM)
  · simp [checkMixedCoverSix, hM]

end Erdos151.Order67
