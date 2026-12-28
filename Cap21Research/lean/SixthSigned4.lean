import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge16 : Charge := ⟨-390764484,377094562,-486854916,0,0,0,500524838⟩

theorem signed16 : checkPre plan16 charge16 inputs := by decide +kernel

def charge17 : Charge := ⟨0,-630162003,362568698,-479110558,0,0,746703863⟩

theorem signed17 : checkPre plan17 charge17 inputs := by decide +kernel

def charge18 : Charge := ⟨0,-621496630,233990477,224498258,0,0,621496533⟩

theorem signed18 : checkPre plan18 charge18 inputs := by decide +kernel

def charge19 : Charge := ⟨134863681,-379721546,302603325,-376475077,0,0,318729617⟩

theorem signed19 : checkPre plan19 charge19 inputs := by decide +kernel

#print axioms signed16
end Erdos151.Cap21.Limit.StepSix
