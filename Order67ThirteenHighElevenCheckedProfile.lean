import Order67ThirteenHighElevenWordRowPayments

namespace Erdos151.Order67.RankElevenLowWord

structure CheckedProfile (c : Certificate) : Prop where
  nineBound : c.nines < 8192
  weights : weightsOK c = true
  distinct : distinctCosts c
  masks : ∀ s < 8192, lowMaskOK c s = true ∧ rowsCover c s = true
  strict : 54*(c.cap : ℤ) < lowerScore c

end Erdos151.Order67.RankElevenLowWord
