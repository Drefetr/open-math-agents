import MaxAttained
import SpectrumZero01
import SpectrumZero02
import SpectrumZero03
import SpectrumZero04
import SpectrumZero05
import SpectrumZero06
import SpectrumZero07
import SpectrumZero08
import SpectrumZero09

/-! Pair the two endpoints at identical H and A. Most branches reuse
    their old zero profile. The remaining branches use fresh zero data. -/
namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck MaxScreen
open Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap21.Paired
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def Point.paired (p : Point) : Prop :=
  ∃ h a, Fixed p.pair p.flags h a 0 ∧ Fixed p.pair p.flags h a p.bound

theorem Point.standard (p : Point) (vb : p.pair.valid 35) (ok : retained p.flags p.pair)
    (top : Fixed p.pair p.flags (Fringe.floor p.pair p.flags)
      (38-Fringe.floor p.pair p.flags) p.bound) : p.paired :=
  ⟨_,_,(bareProfile177 vb ok).2,top⟩

theorem ends1 : point1.paired :=
  ⟨_,_,zero1,fixed1⟩
theorem ends2 : point2.paired :=
  ⟨_,_,zero2,fixed2⟩
theorem ends3 : point3.paired :=
  point3.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed3
theorem ends4 : point4.paired :=
  point4.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed4
theorem ends5 : point5.paired :=
  ⟨_,_,zero5,fixed5⟩
theorem ends6 : point6.paired :=
  point6.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed6
theorem ends7 : point7.paired :=
  point7.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed7
theorem ends8 : point8.paired :=
  point8.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed8
theorem ends9 : point9.paired :=
  point9.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed9
theorem ends10 : point10.paired :=
  ⟨_,_,zero10,fixed10⟩
theorem ends11 : point11.paired :=
  ⟨_,_,zero11,fixed11⟩
theorem ends12 : point12.paired :=
  point12.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed12
theorem ends13 : point13.paired :=
  point13.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed13
theorem ends14 : point14.paired :=
  point14.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed14
theorem ends15 : point15.paired :=
  point15.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed15
theorem ends16 : point16.paired :=
  point16.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed16
theorem ends17 : point17.paired :=
  point17.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed17
theorem ends18 : point18.paired :=
  ⟨_,_,zero18,fixed18⟩
theorem ends19 : point19.paired :=
  point19.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed19
theorem ends20 : point20.paired :=
  ⟨_,_,zero20,fixed20⟩
theorem ends21 : point21.paired :=
  point21.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed21
theorem ends22 : point22.paired :=
  point22.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed22
theorem ends23 : point23.paired :=
  ⟨_,_,zero23,fixed23⟩
theorem ends24 : point24.paired :=
  ⟨_,_,zero24,fixed24⟩
theorem ends25 : point25.paired :=
  ⟨_,_,zero25,fixed25⟩
theorem ends26 : point26.paired :=
  ⟨_,_,zero26,fixed26⟩
theorem ends27 : point27.paired :=
  ⟨_,_,zero27,fixed27⟩
theorem ends28 : point28.paired :=
  point28.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed28
theorem ends29 : point29.paired :=
  point29.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed29
theorem ends30 : point30.paired :=
  ⟨_,_,zero30,fixed30⟩
theorem ends31 : point31.paired :=
  ⟨_,_,zero31,fixed31⟩
theorem ends32 : point32.paired :=
  ⟨_,_,zero32,fixed32⟩
theorem ends33 : point33.paired :=
  point33.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed33
theorem ends34 : point34.paired :=
  point34.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed34
theorem ends35 : point35.paired :=
  point35.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed35
theorem ends36 : point36.paired :=
  point36.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed36
theorem ends37 : point37.paired :=
  ⟨_,_,zero37,fixed37⟩
theorem ends38 : point38.paired :=
  ⟨_,_,zero38,fixed38⟩
theorem ends39 : point39.paired :=
  point39.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed39
theorem ends40 : point40.paired :=
  point40.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed40
theorem ends41 : point41.paired :=
  point41.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed41
theorem ends42 : point42.paired :=
  point42.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed42
theorem ends43 : point43.paired :=
  ⟨_,_,zero43,fixed43⟩
theorem ends44 : point44.paired :=
  ⟨_,_,zero44,fixed44⟩
theorem ends45 : point45.paired :=
  point45.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed45
theorem ends46 : point46.paired :=
  point46.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed46
theorem ends47 : point47.paired :=
  point47.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed47
theorem ends48 : point48.paired :=
  ⟨_,_,zero48,fixed48⟩
theorem ends49 : point49.paired :=
  point49.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed49
theorem ends50 : point50.paired :=
  point50.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed50
theorem ends51 : point51.paired :=
  point51.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed51
theorem ends52 : point52.paired :=
  point52.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed52
theorem ends53 : point53.paired :=
  point53.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed53
theorem ends54 : point54.paired :=
  point54.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed54
theorem ends55 : point55.paired :=
  point55.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed55
theorem ends56 : point56.paired :=
  point56.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed56
theorem ends57 : point57.paired :=
  point57.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed57
theorem ends58 : point58.paired :=
  point58.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed58
theorem ends59 : point59.paired :=
  point59.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed59
theorem ends60 : point60.paired :=
  point60.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed60
theorem ends61 : point61.paired :=
  point61.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed61
theorem ends62 : point62.paired :=
  point62.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed62
theorem ends63 : point63.paired :=
  point63.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed63
theorem ends64 : point64.paired :=
  point64.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed64
theorem ends65 : point65.paired :=
  point65.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed65
theorem ends66 : point66.paired :=
  point66.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed66
theorem ends67 : point67.paired :=
  point67.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed67
theorem ends68 : point68.paired :=
  point68.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed68
theorem ends69 : point69.paired :=
  ⟨_,_,zero69,fixed69⟩
theorem ends70 : point70.paired :=
  ⟨_,_,zero70,fixed70⟩
theorem ends71 : point71.paired :=
  point71.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed71
theorem ends72 : point72.paired :=
  point72.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed72
theorem ends73 : point73.paired :=
  point73.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed73
theorem ends74 : point74.paired :=
  point74.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed74
theorem ends75 : point75.paired :=
  point75.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed75
theorem ends76 : point76.paired :=
  point76.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed76
theorem ends77 : point77.paired :=
  point77.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed77
theorem ends78 : point78.paired :=
  ⟨_,_,zero78,fixed78⟩
theorem ends79 : point79.paired :=
  ⟨_,_,zero79,fixed79⟩
theorem ends80 : point80.paired :=
  point80.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed80
theorem ends81 : point81.paired :=
  point81.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed81
theorem ends82 : point82.paired :=
  point82.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed82
theorem ends83 : point83.paired :=
  point83.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed83
theorem ends84 : point84.paired :=
  point84.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed84
theorem ends85 : point85.paired :=
  point85.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed85
theorem ends86 : point86.paired :=
  ⟨_,_,zero86,fixed86⟩
theorem ends87 : point87.paired :=
  point87.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed87
theorem ends88 : point88.paired :=
  point88.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed88
theorem ends89 : point89.paired :=
  point89.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed89
theorem ends90 : point90.paired :=
  point90.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed90
theorem ends91 : point91.paired :=
  point91.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed91
theorem ends92 : point92.paired :=
  point92.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed92
theorem ends93 : point93.paired :=
  point93.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed93
theorem ends94 : point94.paired :=
  point94.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed94
theorem ends95 : point95.paired :=
  point95.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed95
theorem ends96 : point96.paired :=
  point96.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed96
theorem ends97 : point97.paired :=
  point97.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed97
theorem ends98 : point98.paired :=
  point98.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed98
theorem ends99 : point99.paired :=
  point99.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed99
theorem ends100 : point100.paired :=
  point100.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed100
theorem ends101 : point101.paired :=
  point101.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed101
theorem ends102 : point102.paired :=
  point102.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed102
theorem ends103 : point103.paired :=
  point103.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed103
theorem ends104 : point104.paired :=
  point104.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed104
theorem ends105 : point105.paired :=
  point105.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed105
theorem ends106 : point106.paired :=
  point106.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed106
theorem ends107 : point107.paired :=
  point107.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed107
theorem ends108 : point108.paired :=
  point108.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed108
theorem ends109 : point109.paired :=
  point109.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed109
theorem ends110 : point110.paired :=
  point110.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed110
theorem ends111 : point111.paired :=
  point111.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed111
theorem ends112 : point112.paired :=
  point112.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed112
theorem ends113 : point113.paired :=
  point113.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed113
theorem ends114 : point114.paired :=
  point114.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed114
theorem ends115 : point115.paired :=
  point115.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed115
theorem ends116 : point116.paired :=
  point116.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed116
theorem ends117 : point117.paired :=
  ⟨_,_,zero117,fixed117⟩
theorem ends118 : point118.paired :=
  point118.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed118
theorem ends119 : point119.paired :=
  point119.standard (by unfold Layers.Branch.valid; decide +kernel) (by decide +kernel) fixed119

theorem allEnds : ∀ p ∈ points, p.paired := by
  change ∀ p ∈ [point1,point2,point3,point4,point5,point6,point7,point8,
    point9,point10,point11,point12,point13,point14,point15,point16,
    point17,point18,point19,point20,point21,point22,point23,point24,
    point25,point26,point27,point28,point29,point30,point31,point32,
    point33,point34,point35,point36,point37,point38,point39,point40,
    point41,point42,point43,point44,point45,point46,point47,point48,
    point49,point50,point51,point52,point53,point54,point55,point56,
    point57,point58,point59,point60,point61,point62,point63,point64,
    point65,point66,point67,point68,point69,point70,point71,point72,
    point73,point74,point75,point76,point77,point78,point79,point80,
    point81,point82,point83,point84,point85,point86,point87,point88,
    point89,point90,point91,point92,point93,point94,point95,point96,
    point97,point98,point99,point100,point101,point102,point103,point104,
    point105,point106,point107,point108,point109,point110,point111,point112,
    point113,point114,point115,point116,point117,point118,point119], p.paired
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨ends1,ends2,ends3,ends4,ends5,ends6,ends7,
      ends8,ends9,ends10,ends11,ends12,ends13,ends14,
      ends15,ends16,ends17,ends18,ends19,ends20,ends21,
      ends22,ends23,ends24,ends25,ends26,ends27,ends28,
      ends29,ends30,ends31,ends32,ends33,ends34,ends35,
      ends36,ends37,ends38,ends39,ends40,ends41,ends42,
      ends43,ends44,ends45,ends46,ends47,ends48,ends49,
      ends50,ends51,ends52,ends53,ends54,ends55,ends56,
      ends57,ends58,ends59,ends60,ends61,ends62,ends63,
      ends64,ends65,ends66,ends67,ends68,ends69,ends70,
      ends71,ends72,ends73,ends74,ends75,ends76,ends77,
      ends78,ends79,ends80,ends81,ends82,ends83,ends84,
      ends85,ends86,ends87,ends88,ends89,ends90,ends91,
      ends92,ends93,ends94,ends95,ends96,ends97,ends98,
      ends99,ends100,ends101,ends102,ends103,ends104,ends105,
      ends106,ends107,ends108,ends109,ends110,ends111,ends112,
      ends113,ends114,ends115,ends116,ends117,ends118,ends119,by simp⟩

#print axioms allEnds
end Erdos151.Cap21.Limit.Maximum
