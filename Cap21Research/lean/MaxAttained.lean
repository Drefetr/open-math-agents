import MaxRegions
import MaxBlock01_177
import MaxBlock02_177
import MaxBlock03_177
import MaxBlock04_177
import MaxBlock05_177
import MaxBlock06_177
import MaxBlock07_177
import MaxBlock08_177
import MaxBlock09_177
import MaxBlock10_177
import MaxBlock11_177
import MaxBlock12_177
import MaxBlock13_177
import MaxBlock14_177
import MaxBlock15_177
import MaxBlock16_177
import MaxBlock17_177
import MaxBlock18_177
import MaxBlock19_177
import MaxBlock20_177
import MaxBlock21_177
import MaxBlock22_177
import MaxBlock23_177
import MaxBlock24_177
import MaxBlock25_177
import MaxBlock26_177
import MaxBlock27_177
import MaxBlock28_177
import MaxBlock29_177
import MaxBlock30_177
import MaxBlock31_177
import MaxBlock32_177
import MaxBlock33_177
import MaxBlock34_177
import MaxBlock35_177
import MaxBlock36_177
import MaxBlock37_177
import MaxBlock38_177
import MaxBlock39_177
import MaxBlock40_177

namespace Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck MaxScreen
set_option maxHeartbeats 0
set_option maxRecDepth 131072


theorem allPoints : ∀ p ∈ points, p.attained := by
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
    point113,point114,point115,point116,point117,point118,point119], p.attained
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨attained1,attained2,attained3,attained4,attained5,attained6,attained7,
      attained8,attained9,attained10,attained11,attained12,attained13,attained14,
      attained15,attained16,attained17,attained18,attained19,attained20,attained21,
      attained22,attained23,attained24,attained25,attained26,attained27,attained28,
      attained29,attained30,attained31,attained32,attained33,attained34,attained35,
      attained36,attained37,attained38,attained39,attained40,attained41,attained42,
      attained43,attained44,attained45,attained46,attained47,attained48,attained49,
      attained50,attained51,attained52,attained53,attained54,attained55,attained56,
      attained57,attained58,attained59,attained60,attained61,attained62,attained63,
      attained64,attained65,attained66,attained67,attained68,attained69,attained70,
      attained71,attained72,attained73,attained74,attained75,attained76,attained77,
      attained78,attained79,attained80,attained81,attained82,attained83,attained84,
      attained85,attained86,attained87,attained88,attained89,attained90,attained91,
      attained92,attained93,attained94,attained95,attained96,attained97,attained98,
      attained99,attained100,attained101,attained102,attained103,attained104,attained105,
      attained106,attained107,attained108,attained109,attained110,attained111,attained112,
      attained113,attained114,attained115,attained116,attained117,attained118,attained119,by simp⟩

#print axioms allPoints
end Erdos151.Cap21.Limit.Maximum
