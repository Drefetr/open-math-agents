import Order67ThirteenHighTenExteriorHistogramPart000
import Order67ThirteenHighTenExteriorHistogramPart018
import Order67ThirteenHighTenExteriorHistogramPart036
import Order67ThirteenHighTenExteriorHistogramPart054
import Order67ThirteenHighTenExteriorHistogramPart072
import Order67ThirteenHighTenExteriorHistogramPart090
import Order67ThirteenHighTenExteriorHistogramPart108
import Order67ThirteenHighTenExteriorHistogramPart126
import Order67ThirteenHighTenExteriorHistogramPart144
import Order67ThirteenHighTenExteriorHistogramPart162

namespace Erdos151.Order67.EightExterior
set_option maxHeartbeats 0
set_option maxRecDepth 180000

theorem all_eight_exterior_histograms (h : Histogram)
    (size : h.one+h.two+h.three+h.four+h.five=8) (total : h.total≤21) : Certified h := by
  obtain ⟨a,b,c,d,e⟩ := h
  change a+b+c+d+e=8 at size
  change a*1+b*2+c*3+d*4+e*5≤21 at total
  have je : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
  rcases je with rfl | rfl | rfl | rfl
  · have jd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases jd with rfl | rfl | rfl | rfl | rfl
    · have jc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by omega
      rcases jc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=8 := by omega
          subst a
          exact hist_80000
        · have ea : a=7 := by omega
          subst a
          exact hist_71000
        · have ea : a=6 := by omega
          subst a
          exact hist_62000
        · have ea : a=5 := by omega
          subst a
          exact hist_53000
        · have ea : a=4 := by omega
          subst a
          exact hist_44000
        · have ea : a=3 := by omega
          subst a
          exact hist_35000
        · have ea : a=2 := by omega
          subst a
          exact hist_26000
        · have ea : a=1 := by omega
          subst a
          exact hist_17000
        · have ea : a=0 := by omega
          subst a
          exact hist_08000
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=7 := by omega
          subst a
          exact hist_70100
        · have ea : a=6 := by omega
          subst a
          exact hist_61100
        · have ea : a=5 := by omega
          subst a
          exact hist_52100
        · have ea : a=4 := by omega
          subst a
          exact hist_43100
        · have ea : a=3 := by omega
          subst a
          exact hist_34100
        · have ea : a=2 := by omega
          subst a
          exact hist_25100
        · have ea : a=1 := by omega
          subst a
          exact hist_16100
        · have ea : a=0 := by omega
          subst a
          exact hist_07100
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=6 := by omega
          subst a
          exact hist_60200
        · have ea : a=5 := by omega
          subst a
          exact hist_51200
        · have ea : a=4 := by omega
          subst a
          exact hist_42200
        · have ea : a=3 := by omega
          subst a
          exact hist_33200
        · have ea : a=2 := by omega
          subst a
          exact hist_24200
        · have ea : a=1 := by omega
          subst a
          exact hist_15200
        · have ea : a=0 := by omega
          subst a
          exact hist_06200
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50300
        · have ea : a=4 := by omega
          subst a
          exact hist_41300
        · have ea : a=3 := by omega
          subst a
          exact hist_32300
        · have ea : a=2 := by omega
          subst a
          exact hist_23300
        · have ea : a=1 := by omega
          subst a
          exact hist_14300
        · have ea : a=0 := by omega
          subst a
          exact hist_05300
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40400
        · have ea : a=3 := by omega
          subst a
          exact hist_31400
        · have ea : a=2 := by omega
          subst a
          exact hist_22400
        · have ea : a=1 := by omega
          subst a
          exact hist_13400
        · have ea : a=0 := by omega
          subst a
          exact hist_04400
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
        rcases jb with rfl | rfl | rfl | rfl
        · have ea : a=3 := by omega
          subst a
          exact hist_30500
        · have ea : a=2 := by omega
          subst a
          exact hist_21500
        · have ea : a=1 := by omega
          subst a
          exact hist_12500
        · have ea : a=0 := by omega
          subst a
          exact hist_03500
      · have jb : b=0 ∨ b=1 := by omega
        rcases jb with rfl | rfl
        · have ea : a=2 := by omega
          subst a
          exact hist_20600
        · have ea : a=1 := by omega
          subst a
          exact hist_11600
    · have jc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
      rcases jc with rfl | rfl | rfl | rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=7 := by omega
          subst a
          exact hist_70010
        · have ea : a=6 := by omega
          subst a
          exact hist_61010
        · have ea : a=5 := by omega
          subst a
          exact hist_52010
        · have ea : a=4 := by omega
          subst a
          exact hist_43010
        · have ea : a=3 := by omega
          subst a
          exact hist_34010
        · have ea : a=2 := by omega
          subst a
          exact hist_25010
        · have ea : a=1 := by omega
          subst a
          exact hist_16010
        · have ea : a=0 := by omega
          subst a
          exact hist_07010
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=6 := by omega
          subst a
          exact hist_60110
        · have ea : a=5 := by omega
          subst a
          exact hist_51110
        · have ea : a=4 := by omega
          subst a
          exact hist_42110
        · have ea : a=3 := by omega
          subst a
          exact hist_33110
        · have ea : a=2 := by omega
          subst a
          exact hist_24110
        · have ea : a=1 := by omega
          subst a
          exact hist_15110
        · have ea : a=0 := by omega
          subst a
          exact hist_06110
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50210
        · have ea : a=4 := by omega
          subst a
          exact hist_41210
        · have ea : a=3 := by omega
          subst a
          exact hist_32210
        · have ea : a=2 := by omega
          subst a
          exact hist_23210
        · have ea : a=1 := by omega
          subst a
          exact hist_14210
        · have ea : a=0 := by omega
          subst a
          exact hist_05210
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40310
        · have ea : a=3 := by omega
          subst a
          exact hist_31310
        · have ea : a=2 := by omega
          subst a
          exact hist_22310
        · have ea : a=1 := by omega
          subst a
          exact hist_13310
        · have ea : a=0 := by omega
          subst a
          exact hist_04310
      · have jb : b=0 ∨ b=1 ∨ b=2 := by omega
        rcases jb with rfl | rfl | rfl
        · have ea : a=3 := by omega
          subst a
          exact hist_30410
        · have ea : a=2 := by omega
          subst a
          exact hist_21410
        · have ea : a=1 := by omega
          subst a
          exact hist_12410
      · have eb : b=0 := by omega
        subst b
        have ea : a=2 := by omega
        subst a
        exact hist_20510
    · have jc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega
      rcases jc with rfl | rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=6 := by omega
          subst a
          exact hist_60020
        · have ea : a=5 := by omega
          subst a
          exact hist_51020
        · have ea : a=4 := by omega
          subst a
          exact hist_42020
        · have ea : a=3 := by omega
          subst a
          exact hist_33020
        · have ea : a=2 := by omega
          subst a
          exact hist_24020
        · have ea : a=1 := by omega
          subst a
          exact hist_15020
        · have ea : a=0 := by omega
          subst a
          exact hist_06020
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50120
        · have ea : a=4 := by omega
          subst a
          exact hist_41120
        · have ea : a=3 := by omega
          subst a
          exact hist_32120
        · have ea : a=2 := by omega
          subst a
          exact hist_23120
        · have ea : a=1 := by omega
          subst a
          exact hist_14120
        · have ea : a=0 := by omega
          subst a
          exact hist_05120
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
        rcases jb with rfl | rfl | rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40220
        · have ea : a=3 := by omega
          subst a
          exact hist_31220
        · have ea : a=2 := by omega
          subst a
          exact hist_22220
        · have ea : a=1 := by omega
          subst a
          exact hist_13220
      · have jb : b=0 ∨ b=1 := by omega
        rcases jb with rfl | rfl
        · have ea : a=3 := by omega
          subst a
          exact hist_30320
        · have ea : a=2 := by omega
          subst a
          exact hist_21320
    · have jc : c=0 ∨ c=1 ∨ c=2 := by omega
      rcases jc with rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50030
        · have ea : a=4 := by omega
          subst a
          exact hist_41030
        · have ea : a=3 := by omega
          subst a
          exact hist_32030
        · have ea : a=2 := by omega
          subst a
          exact hist_23030
        · have ea : a=1 := by omega
          subst a
          exact hist_14030
      · have jb : b=0 ∨ b=1 ∨ b=2 := by omega
        rcases jb with rfl | rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40130
        · have ea : a=3 := by omega
          subst a
          exact hist_31130
        · have ea : a=2 := by omega
          subst a
          exact hist_22130
      · have eb : b=0 := by omega
        subst b
        have ea : a=3 := by omega
        subst a
        exact hist_30230
    · have ec : c=0 := by omega
      subst c
      have jb : b=0 ∨ b=1 := by omega
      rcases jb with rfl | rfl
      · have ea : a=4 := by omega
        subst a
        exact hist_40040
      · have ea : a=3 := by omega
        subst a
        exact hist_31040
  · have jd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases jd with rfl | rfl | rfl | rfl
    · have jc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
      rcases jc with rfl | rfl | rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=7 := by omega
          subst a
          exact hist_70001
        · have ea : a=6 := by omega
          subst a
          exact hist_61001
        · have ea : a=5 := by omega
          subst a
          exact hist_52001
        · have ea : a=4 := by omega
          subst a
          exact hist_43001
        · have ea : a=3 := by omega
          subst a
          exact hist_34001
        · have ea : a=2 := by omega
          subst a
          exact hist_25001
        · have ea : a=1 := by omega
          subst a
          exact hist_16001
        · have ea : a=0 := by omega
          subst a
          exact hist_07001
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=6 := by omega
          subst a
          exact hist_60101
        · have ea : a=5 := by omega
          subst a
          exact hist_51101
        · have ea : a=4 := by omega
          subst a
          exact hist_42101
        · have ea : a=3 := by omega
          subst a
          exact hist_33101
        · have ea : a=2 := by omega
          subst a
          exact hist_24101
        · have ea : a=1 := by omega
          subst a
          exact hist_15101
        · have ea : a=0 := by omega
          subst a
          exact hist_06101
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50201
        · have ea : a=4 := by omega
          subst a
          exact hist_41201
        · have ea : a=3 := by omega
          subst a
          exact hist_32201
        · have ea : a=2 := by omega
          subst a
          exact hist_23201
        · have ea : a=1 := by omega
          subst a
          exact hist_14201
        · have ea : a=0 := by omega
          subst a
          exact hist_05201
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
        rcases jb with rfl | rfl | rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40301
        · have ea : a=3 := by omega
          subst a
          exact hist_31301
        · have ea : a=2 := by omega
          subst a
          exact hist_22301
        · have ea : a=1 := by omega
          subst a
          exact hist_13301
      · have jb : b=0 ∨ b=1 := by omega
        rcases jb with rfl | rfl
        · have ea : a=3 := by omega
          subst a
          exact hist_30401
        · have ea : a=2 := by omega
          subst a
          exact hist_21401
    · have jc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega
      rcases jc with rfl | rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=6 := by omega
          subst a
          exact hist_60011
        · have ea : a=5 := by omega
          subst a
          exact hist_51011
        · have ea : a=4 := by omega
          subst a
          exact hist_42011
        · have ea : a=3 := by omega
          subst a
          exact hist_33011
        · have ea : a=2 := by omega
          subst a
          exact hist_24011
        · have ea : a=1 := by omega
          subst a
          exact hist_15011
        · have ea : a=0 := by omega
          subst a
          exact hist_06011
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50111
        · have ea : a=4 := by omega
          subst a
          exact hist_41111
        · have ea : a=3 := by omega
          subst a
          exact hist_32111
        · have ea : a=2 := by omega
          subst a
          exact hist_23111
        · have ea : a=1 := by omega
          subst a
          exact hist_14111
      · have jb : b=0 ∨ b=1 ∨ b=2 := by omega
        rcases jb with rfl | rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40211
        · have ea : a=3 := by omega
          subst a
          exact hist_31211
        · have ea : a=2 := by omega
          subst a
          exact hist_22211
      · have eb : b=0 := by omega
        subst b
        have ea : a=3 := by omega
        subst a
        exact hist_30311
    · have jc : c=0 ∨ c=1 := by omega
      rcases jc with rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
        rcases jb with rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50021
        · have ea : a=4 := by omega
          subst a
          exact hist_41021
        · have ea : a=3 := by omega
          subst a
          exact hist_32021
        · have ea : a=2 := by omega
          subst a
          exact hist_23021
      · have jb : b=0 ∨ b=1 := by omega
        rcases jb with rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40121
        · have ea : a=3 := by omega
          subst a
          exact hist_31121
    · have ec : c=0 := by omega
      subst c
      have eb : b=0 := by omega
      subst b
      have ea : a=4 := by omega
      subst a
      exact hist_40031
  · have jd : d=0 ∨ d=1 := by omega
    rcases jd with rfl | rfl
    · have jc : c=0 ∨ c=1 ∨ c=2 := by omega
      rcases jc with rfl | rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
        rcases jb with rfl | rfl | rfl | rfl | rfl | rfl
        · have ea : a=6 := by omega
          subst a
          exact hist_60002
        · have ea : a=5 := by omega
          subst a
          exact hist_51002
        · have ea : a=4 := by omega
          subst a
          exact hist_42002
        · have ea : a=3 := by omega
          subst a
          exact hist_33002
        · have ea : a=2 := by omega
          subst a
          exact hist_24002
        · have ea : a=1 := by omega
          subst a
          exact hist_15002
      · have jb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
        rcases jb with rfl | rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50102
        · have ea : a=4 := by omega
          subst a
          exact hist_41102
        · have ea : a=3 := by omega
          subst a
          exact hist_32102
        · have ea : a=2 := by omega
          subst a
          exact hist_23102
      · have jb : b=0 ∨ b=1 := by omega
        rcases jb with rfl | rfl
        · have ea : a=4 := by omega
          subst a
          exact hist_40202
        · have ea : a=3 := by omega
          subst a
          exact hist_31202
    · have jc : c=0 ∨ c=1 := by omega
      rcases jc with rfl | rfl
      · have jb : b=0 ∨ b=1 ∨ b=2 := by omega
        rcases jb with rfl | rfl | rfl
        · have ea : a=5 := by omega
          subst a
          exact hist_50012
        · have ea : a=4 := by omega
          subst a
          exact hist_41012
        · have ea : a=3 := by omega
          subst a
          exact hist_32012
      · have eb : b=0 := by omega
        subst b
        have ea : a=4 := by omega
        subst a
        exact hist_40112
  · have ed : d=0 := by omega
    subst d
    have ec : c=0 := by omega
    subst c
    have jb : b=0 ∨ b=1 := by omega
    rcases jb with rfl | rfl
    · have ea : a=5 := by omega
      subst a
      exact hist_50003
    · have ea : a=4 := by omega
      subst a
      exact hist_41003

#print axioms all_eight_exterior_histograms
end Erdos151.Order67.EightExterior
