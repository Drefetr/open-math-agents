import Order67ThirteenHighElevenCertificate40N8190
import Order67ThirteenHighElevenCertificate100N8189
import Order67ThirteenHighElevenCertificate100N8190
import Order67ThirteenHighElevenCertificate1502N8190
import Order67ThirteenHighElevenCertificate5843542N8191
import Order67ThirteenHighElevenCertificate20619608N8191
import Order67ThirteenHighElevenCertificate6N8191
import Order67ThirteenHighElevenCertificate220N8190
import Order67ThirteenHighElevenCertificate2397N8191
import Order67ThirteenHighElevenCertificate2403N8191
import Order67ThirteenHighElevenCertificate24443N8191
import Order67ThirteenHighElevenCertificate24446N8191
import Order67ThirteenHighElevenCertificate5843521N8191
import Order67ThirteenHighElevenCertificate15139365N8191
import Order67ThirteenHighElevenCertificate15139367N8191
import Order67ThirteenHighElevenCertificate15139361N8191

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue4 : List Certificate := [
  profile40N8190,
  profile100N8189,
  profile100N8190,
  profile1502N8190,
  profile5843542N8191,
  profile20619608N8191,
  profile6N8191,
  profile220N8190,
  profile2397N8191,
  profile2403N8191,
  profile24443N8191,
  profile24446N8191,
  profile5843521N8191,
  profile15139365N8191,
  profile15139367N8191,
  profile15139361N8191]

theorem profileCatalogue4_checked : ∀ cert ∈ profileCatalogue4, CheckedProfile cert := by
  simp only [profileCatalogue4,List.forall_mem_cons]
  exact ⟨profile40N8190_checked,
    profile100N8189_checked,
    profile100N8190_checked,
    profile1502N8190_checked,
    profile5843542N8191_checked,
    profile20619608N8191_checked,
    profile6N8191_checked,
    profile220N8190_checked,
    profile2397N8191_checked,
    profile2403N8191_checked,
    profile24443N8191_checked,
    profile24446N8191_checked,
    profile5843521N8191_checked,
    profile15139365N8191_checked,
    profile15139367N8191_checked,
    profile15139361N8191_checked, by simp⟩

#print axioms profileCatalogue4_checked
end Erdos151.Order67.RankElevenLowWord
