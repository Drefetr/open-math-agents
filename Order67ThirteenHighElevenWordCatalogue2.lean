import Order67ThirteenHighElevenCertificate101N8189
import Order67ThirteenHighElevenCertificate101N8190
import Order67ThirteenHighElevenCertificate1503N8190
import Order67ThirteenHighElevenCertificate1509N8190
import Order67ThirteenHighElevenCertificate20619702N8191
import Order67ThirteenHighElevenCertificate5843520N7679
import Order67ThirteenHighElevenCertificate5844143N8191
import Order67ThirteenHighElevenCertificate7164217N8191
import Order67ThirteenHighElevenCertificate10008722N8191
import Order67ThirteenHighElevenCertificate5843542N7679
import Order67ThirteenHighElevenCertificate5844158N8191
import Order67ThirteenHighElevenCertificate94N8190
import Order67ThirteenHighElevenCertificate95N8190
import Order67ThirteenHighElevenCertificate252N8190
import Order67ThirteenHighElevenCertificate5843522N7679
import Order67ThirteenHighElevenCertificate5843558N7679

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue2 : List Certificate := [
  profile101N8189,
  profile101N8190,
  profile1503N8190,
  profile1509N8190,
  profile20619702N8191,
  profile5843520N7679,
  profile5844143N8191,
  profile7164217N8191,
  profile10008722N8191,
  profile5843542N7679,
  profile5844158N8191,
  profile94N8190,
  profile95N8190,
  profile252N8190,
  profile5843522N7679,
  profile5843558N7679]

theorem profileCatalogue2_checked : ∀ cert ∈ profileCatalogue2, CheckedProfile cert := by
  simp only [profileCatalogue2,List.forall_mem_cons]
  exact ⟨profile101N8189_checked,
    profile101N8190_checked,
    profile1503N8190_checked,
    profile1509N8190_checked,
    profile20619702N8191_checked,
    profile5843520N7679_checked,
    profile5844143N8191_checked,
    profile7164217N8191_checked,
    profile10008722N8191_checked,
    profile5843542N7679_checked,
    profile5844158N8191_checked,
    profile94N8190_checked,
    profile95N8190_checked,
    profile252N8190_checked,
    profile5843522N7679_checked,
    profile5843558N7679_checked, by simp⟩

#print axioms profileCatalogue2_checked
end Erdos151.Order67.RankElevenLowWord
