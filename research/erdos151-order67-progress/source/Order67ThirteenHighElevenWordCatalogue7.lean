import Order67ThirteenHighElevenCertificate20764315N8191
import Order67ThirteenHighElevenCertificate3747N8191
import Order67ThirteenHighElevenCertificate219N8190
import Order67ThirteenHighElevenCertificate1502N8191
import Order67ThirteenHighElevenCertificate5843540N8191
import Order67ThirteenHighElevenCertificate20619581N8191
import Order67ThirteenHighElevenCertificate98N8191
import Order67ThirteenHighElevenCertificate3N8191
import Order67ThirteenHighElevenCertificate100N8191
import Order67ThirteenHighElevenCertificate5843511N8191
import Order67ThirteenHighElevenCertificate219N8191
import Order67ThirteenHighElevenCertificate3746N8191
import Order67ThirteenHighElevenCertificate2N8191
import Order67ThirteenHighElevenCertificate3745N8191
import Order67ThirteenHighElevenCertificate20619579N8191
import Order67ThirteenHighElevenCertificate64N8191

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue7 : List Certificate := [
  profile20764315N8191,
  profile3747N8191,
  profile219N8190,
  profile1502N8191,
  profile5843540N8191,
  profile20619581N8191,
  profile98N8191,
  profile3N8191,
  profile100N8191,
  profile5843511N8191,
  profile219N8191,
  profile3746N8191,
  profile2N8191,
  profile3745N8191,
  profile20619579N8191,
  profile64N8191]

theorem profileCatalogue7_checked : ∀ cert ∈ profileCatalogue7, CheckedProfile cert := by
  simp only [profileCatalogue7,List.forall_mem_cons]
  exact ⟨profile20764315N8191_checked,
    profile3747N8191_checked,
    profile219N8190_checked,
    profile1502N8191_checked,
    profile5843540N8191_checked,
    profile20619581N8191_checked,
    profile98N8191_checked,
    profile3N8191_checked,
    profile100N8191_checked,
    profile5843511N8191_checked,
    profile219N8191_checked,
    profile3746N8191_checked,
    profile2N8191_checked,
    profile3745N8191_checked,
    profile20619579N8191_checked,
    profile64N8191_checked, by simp⟩

#print axioms profileCatalogue7_checked
end Erdos151.Order67.RankElevenLowWord
