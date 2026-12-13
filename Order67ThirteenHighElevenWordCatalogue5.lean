import Order67ThirteenHighElevenCertificate23745N8191
import Order67ThirteenHighElevenCertificate5843511N7679
import Order67ThirteenHighElevenCertificate20619699N8191
import Order67ThirteenHighElevenCertificate7164216N8191
import Order67ThirteenHighElevenCertificate1503N8191
import Order67ThirteenHighElevenCertificate1509N8191
import Order67ThirteenHighElevenCertificate5843558N8191
import Order67ThirteenHighElevenCertificate5843559N8191
import Order67ThirteenHighElevenCertificate20619824N8191
import Order67ThirteenHighElevenCertificate64N8187
import Order67ThirteenHighElevenCertificate64N8189
import Order67ThirteenHighElevenCertificate64N8190
import Order67ThirteenHighElevenCertificate10008393N8191
import Order67ThirteenHighElevenCertificate226N8191
import Order67ThirteenHighElevenCertificate5843520N8191
import Order67ThirteenHighElevenCertificate5843522N8191

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue5 : List Certificate := [
  profile23745N8191,
  profile5843511N7679,
  profile20619699N8191,
  profile7164216N8191,
  profile1503N8191,
  profile1509N8191,
  profile5843558N8191,
  profile5843559N8191,
  profile20619824N8191,
  profile64N8187,
  profile64N8189,
  profile64N8190,
  profile10008393N8191,
  profile226N8191,
  profile5843520N8191,
  profile5843522N8191]

theorem profileCatalogue5_checked : ∀ cert ∈ profileCatalogue5, CheckedProfile cert := by
  simp only [profileCatalogue5,List.forall_mem_cons]
  exact ⟨profile23745N8191_checked,
    profile5843511N7679_checked,
    profile20619699N8191_checked,
    profile7164216N8191_checked,
    profile1503N8191_checked,
    profile1509N8191_checked,
    profile5843558N8191_checked,
    profile5843559N8191_checked,
    profile20619824N8191_checked,
    profile64N8187_checked,
    profile64N8189_checked,
    profile64N8190_checked,
    profile10008393N8191_checked,
    profile226N8191_checked,
    profile5843520N8191_checked,
    profile5843522N8191_checked, by simp⟩

#print axioms profileCatalogue5_checked
end Erdos151.Order67.RankElevenLowWord
