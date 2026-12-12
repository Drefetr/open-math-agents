import Order67ThirteenHighElevenCertificate5843682N8191
import Order67ThirteenHighElevenCertificate5864224N7679
import Order67ThirteenHighElevenCertificate5844250N8191
import Order67ThirteenHighElevenCertificate1597N8190
import Order67ThirteenHighElevenCertificate20619579N4095
import Order67ThirteenHighElevenCertificate5843559N7679
import Order67ThirteenHighElevenCertificate7164219N8191
import Order67ThirteenHighElevenCertificate10008392N8191
import Order67ThirteenHighElevenCertificate62N8190
import Order67ThirteenHighElevenCertificate98N8189
import Order67ThirteenHighElevenCertificate98N8190
import Order67ThirteenHighElevenCertificate226N8190
import Order67ThirteenHighElevenCertificate20619581N4095
import Order67ThirteenHighElevenCertificate20619825N8191
import Order67ThirteenHighElevenCertificate5843528N8191
import Order67ThirteenHighElevenCertificate15139368N8191

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue3 : List Certificate := [
  profile5843682N8191,
  profile5864224N7679,
  profile5844250N8191,
  profile1597N8190,
  profile20619579N4095,
  profile5843559N7679,
  profile7164219N8191,
  profile10008392N8191,
  profile62N8190,
  profile98N8189,
  profile98N8190,
  profile226N8190,
  profile20619581N4095,
  profile20619825N8191,
  profile5843528N8191,
  profile15139368N8191]

theorem profileCatalogue3_checked : ∀ cert ∈ profileCatalogue3, CheckedProfile cert := by
  simp only [profileCatalogue3,List.forall_mem_cons]
  exact ⟨profile5843682N8191_checked,
    profile5864224N7679_checked,
    profile5844250N8191_checked,
    profile1597N8190_checked,
    profile20619579N4095_checked,
    profile5843559N7679_checked,
    profile7164219N8191_checked,
    profile10008392N8191_checked,
    profile62N8190_checked,
    profile98N8189_checked,
    profile98N8190_checked,
    profile226N8190_checked,
    profile20619581N4095_checked,
    profile20619825N8191_checked,
    profile5843528N8191_checked,
    profile15139368N8191_checked, by simp⟩

#print axioms profileCatalogue3_checked
end Erdos151.Order67.RankElevenLowWord
