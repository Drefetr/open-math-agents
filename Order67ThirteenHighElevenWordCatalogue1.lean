import Order67ThirteenHighElevenCertificate64N8186
import Order67ThirteenHighElevenCertificate64N8188
import Order67ThirteenHighElevenCertificate96N8190
import Order67ThirteenHighElevenCertificate5843512N7679
import Order67ThirteenHighElevenCertificate20764315N4095
import Order67ThirteenHighElevenCertificate5843521N7679
import Order67ThirteenHighElevenCertificate5843528N7679
import Order67ThirteenHighElevenCertificate5844143N7679
import Order67ThirteenHighElevenCertificate5844158N7679
import Order67ThirteenHighElevenCertificate20619580N4095
import Order67ThirteenHighElevenCertificate20619582N4095
import Order67ThirteenHighElevenCertificate20619687N4095
import Order67ThirteenHighElevenCertificate1510N8190
import Order67ThirteenHighElevenCertificate1511N8190
import Order67ThirteenHighElevenCertificate20619608N4095
import Order67ThirteenHighElevenCertificate20619824N4095

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue1 : List Certificate := [
  profile64N8186,
  profile64N8188,
  profile96N8190,
  profile5843512N7679,
  profile20764315N4095,
  profile5843521N7679,
  profile5843528N7679,
  profile5844143N7679,
  profile5844158N7679,
  profile20619580N4095,
  profile20619582N4095,
  profile20619687N4095,
  profile1510N8190,
  profile1511N8190,
  profile20619608N4095,
  profile20619824N4095]

theorem profileCatalogue1_checked : ∀ cert ∈ profileCatalogue1, CheckedProfile cert := by
  simp only [profileCatalogue1,List.forall_mem_cons]
  exact ⟨profile64N8186_checked,
    profile64N8188_checked,
    profile96N8190_checked,
    profile5843512N7679_checked,
    profile20764315N4095_checked,
    profile5843521N7679_checked,
    profile5843528N7679_checked,
    profile5844143N7679_checked,
    profile5844158N7679_checked,
    profile20619580N4095_checked,
    profile20619582N4095_checked,
    profile20619687N4095_checked,
    profile1510N8190_checked,
    profile1511N8190_checked,
    profile20619608N4095_checked,
    profile20619824N4095_checked, by simp⟩

#print axioms profileCatalogue1_checked
end Erdos151.Order67.RankElevenLowWord
