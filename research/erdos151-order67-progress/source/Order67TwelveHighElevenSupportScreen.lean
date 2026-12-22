import Order67TwelveHighElevenSupportScreenCore
import Order67TwelveHighElevenSupportScreenData
import Order67TwelveHighElevenSupportScreenReplay

/-! Instantiate the abstract high-support obstruction with the closed kernel checks. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

noncomputable def support_screen_impossible {V : Type*} [Fintype V] [DecidableEq V] :=
  support_screen_impossible_of_checks (V := V) checkedCrossingChunks checkedCompletionChunks

#print axioms support_screen_impossible

end Erdos151.Order67.TwelveHighEleven.SupportScreen
