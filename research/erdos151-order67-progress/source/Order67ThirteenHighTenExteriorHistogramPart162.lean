import Order67ThirteenHighTenExteriorHistogramCheck

namespace Erdos151.Order67.EightExterior
set_option maxHeartbeats 0
set_option maxRecDepth 180000

theorem hist_05300 : Certified ⟨0,5,3,0,0⟩ := ⟨1,true,true,by decide,by decide⟩

theorem hist_05210 : Certified ⟨0,5,2,1,0⟩ := ⟨1,true,true,by decide,by decide⟩

theorem hist_05201 : Certified ⟨0,5,2,0,1⟩ := ⟨1,true,true,by decide,by decide⟩

theorem hist_05120 : Certified ⟨0,5,1,2,0⟩ := ⟨2,false,false,by decide,by decide⟩

theorem hist_04400 : Certified ⟨0,4,4,0,0⟩ := ⟨1,true,true,by decide,by decide⟩

theorem hist_04310 : Certified ⟨0,4,3,1,0⟩ := ⟨1,true,true,by decide,by decide⟩

theorem hist_03500 : Certified ⟨0,3,5,0,0⟩ := ⟨1,true,true,by decide,by decide⟩
#print axioms hist_05300
#print axioms hist_05210
#print axioms hist_05201
#print axioms hist_05120
#print axioms hist_04400
#print axioms hist_04310
#print axioms hist_03500
end Erdos151.Order67.EightExterior
