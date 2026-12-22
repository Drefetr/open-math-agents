import Order67ThirteenHighElevenCertificate65N8184
import Order67ThirteenHighElevenCertificate65N8185
import Order67ThirteenHighElevenCertificate65N8186
import Order67ThirteenHighElevenCertificate65N8188
import Order67ThirteenHighElevenCertificate65N8187
import Order67ThirteenHighElevenCertificate65N8189
import Order67ThirteenHighElevenCertificate65N8190
import Order67ThirteenHighElevenCertificate65N8191
import Order67ThirteenHighElevenCertificate41N8190
import Order67ThirteenHighElevenCertificate42N8190
import Order67ThirteenHighElevenCertificate64N8184
import Order67ThirteenHighElevenCertificate20619699N4095
import Order67ThirteenHighElevenCertificate20619702N4095
import Order67ThirteenHighElevenCertificate20619825N4095
import Order67ThirteenHighElevenCertificate20793605N4095
import Order67ThirteenHighElevenCertificate64N8185

/-! Checked natural free-slot inequalities for sixteen labelled grade profiles. -/
namespace Erdos151.Order67.RankElevenLowWord

def profileCatalogue0 : List Certificate := [
  profile65N8184,
  profile65N8185,
  profile65N8186,
  profile65N8188,
  profile65N8187,
  profile65N8189,
  profile65N8190,
  profile65N8191,
  profile41N8190,
  profile42N8190,
  profile64N8184,
  profile20619699N4095,
  profile20619702N4095,
  profile20619825N4095,
  profile20793605N4095,
  profile64N8185]

theorem profileCatalogue0_checked : ∀ cert ∈ profileCatalogue0, CheckedProfile cert := by
  simp only [profileCatalogue0,List.forall_mem_cons]
  exact ⟨profile65N8184_checked,
    profile65N8185_checked,
    profile65N8186_checked,
    profile65N8188_checked,
    profile65N8187_checked,
    profile65N8189_checked,
    profile65N8190_checked,
    profile65N8191_checked,
    profile41N8190_checked,
    profile42N8190_checked,
    profile64N8184_checked,
    profile20619699N4095_checked,
    profile20619702N4095_checked,
    profile20619825N4095_checked,
    profile20793605N4095_checked,
    profile64N8185_checked, by simp⟩

#print axioms profileCatalogue0_checked
end Erdos151.Order67.RankElevenLowWord
