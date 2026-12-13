import Order67ThirteenHighElevenCertificate20793605N8191
import Order67ThirteenHighElevenCertificate5864224N8191
import Order67ThirteenHighElevenCertificate220N8191
import Order67ThirteenHighElevenCertificate7N8191
import Order67ThirteenHighElevenCertificate5843512N8191
import Order67ThirteenHighElevenCertificate15139362N8191
import Order67ThirteenHighElevenCertificate20619582N8191
import Order67ThirteenHighElevenCertificate3919N8191
import Order67ThirteenHighElevenCertificate20619687N8191
import Order67ThirteenHighElevenCertificate5N8191
import Order67ThirteenHighElevenCertificate15139363N8191
import Order67ThirteenHighElevenCertificate20619580N8191
import Order67ThirteenHighElevenCertificate61N8190
import Order67ThirteenHighElevenCertificate2398N8191
import Order67ThirteenHighElevenCertificate5843540N7679
import Order67ThirteenHighElevenCertificate15139366N8191

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue6 : List Certificate := [
  profile20793605N8191,
  profile5864224N8191,
  profile220N8191,
  profile7N8191,
  profile5843512N8191,
  profile15139362N8191,
  profile20619582N8191,
  profile3919N8191,
  profile20619687N8191,
  profile5N8191,
  profile15139363N8191,
  profile20619580N8191,
  profile61N8190,
  profile2398N8191,
  profile5843540N7679,
  profile15139366N8191]

theorem profileCatalogue6_checked : ∀ cert ∈ profileCatalogue6, CheckedProfile cert := by
  simp only [profileCatalogue6,List.forall_mem_cons]
  exact ⟨profile20793605N8191_checked,
    profile5864224N8191_checked,
    profile220N8191_checked,
    profile7N8191_checked,
    profile5843512N8191_checked,
    profile15139362N8191_checked,
    profile20619582N8191_checked,
    profile3919N8191_checked,
    profile20619687N8191_checked,
    profile5N8191_checked,
    profile15139363N8191_checked,
    profile20619580N8191_checked,
    profile61N8190_checked,
    profile2398N8191_checked,
    profile5843540N7679_checked,
    profile15139366N8191_checked, by simp⟩

#print axioms profileCatalogue6_checked
end Erdos151.Order67.RankElevenLowWord
