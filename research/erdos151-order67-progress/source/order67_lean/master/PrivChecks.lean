import order67_lean.private41.Table
import order67_lean.master.PrivLay
import order67_lean.master.PrivPair
import order67_lean.master.PrivOne
import order67_lean.master.PrivFour
import order67_lean.master.PrivSix

/-! All private-group checks needed by the charge table. -/
namespace Erdos151.Order67.Master

theorem privateChecks : Private41.Checks :=
  ⟨noSeventeenMasks,noMask17Layout,noPair11,noOneQuad,noFourQuads,noSixQuads⟩

end Erdos151.Order67.Master
