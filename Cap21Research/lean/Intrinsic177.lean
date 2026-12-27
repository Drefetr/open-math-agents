import Live177
import IntrinsicPrices

/-! Both intrinsic cuts reject the previous live assignment. A different
    allocation at the same cell attains equality in both. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role Erdos151.PriceCheck.Paired.Live.Sharp

def passes (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  Cuts D (tally L U fun _ _ u => u.onSet) (tally L U fun _ _ u => u.extra)
    (lastExtra L) (tally L U fun _ _ u => tenLink u)

def jointSharp (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  jointLive n D L U ∧ passes D L U

instance (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Decidable (jointSharp n D L U) := by
  unfold jointSharp passes
  infer_instance

/-- N, E, final excess, links to tens, and the two left sides. -/
def report (D : ℤ) (L : Profile) (U : Entries) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let V := tally L U fun _ _ u => u.onSet
  let Z := lastExtra L
  let E := (tally L U fun _ _ u => u.extra) + Z
  let J := tally L U fun _ _ u => tenLink u
  (V+D,E,Z,J,2*E+(V+D),J+V+4*Z)

def liveDegrees (L : Profile) (U : Entries) (e : ℤ) :=
  (tally L U fun _ _ u => if u.extra = e then u.onSet else 0) +
    ws L (fun y => if y.role = last ∧ y.e = e then 1 else 0)

def contacts (L : Profile) (U : Entries) (e : ℤ) :=
  tally L U fun _ _ u => if u.extra = e then u.link else 0

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem rejectsLive177 :
    report 4 Live177Hosts Live177Entries = (80,64,0,10,208,86) ∧
    (report 4 Live177Hosts Live177Entries).2.2.2.2.1 < 60*4 ∧
    (report 4 Live177Hosts Live177Entries).2.2.2.2.2 < 23*4 ∧
    ¬ jointSharp 177 4 Live177Hosts Live177Entries := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => ?_⟩
  exact (by unfold passes; decide +kernel : ¬ passes 4 Live177Hosts Live177Entries) h.2

def Sharp177Hosts : Profile := [
  (30,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (36,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (90,⟨stay,⟨8,13,3,8,true⟩,0,0,0⟩),
  (44,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (9,⟨stay,⟨18,3,2,16,true⟩,0,0,0⟩),
  (7,⟨stay,⟨18,3,3,16,true⟩,0,0,0⟩),
  (16,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (16,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (12,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (15,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (2,⟨pre,⟨8,13,4,8,true⟩,0,10,0⟩),
  (6,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (1,⟨pre,⟨9,12,2,9,true⟩,1,10,0⟩),
  (1,⟨pre,⟨9,12,5,9,true⟩,1,10,0⟩),
  (6,⟨pre,⟨9,12,5,9,true⟩,1,12,0⟩),
  (2,⟨pre,⟨11,10,2,11,true⟩,0,10,0⟩),
  (4,⟨pre,⟨11,10,6,11,true⟩,3,10,0⟩),
  (2,⟨pre,⟨12,9,2,12,true⟩,1,7,0⟩),
  (8,⟨pre,⟨12,9,5,12,true⟩,0,6,0⟩),
  (4,⟨pre,⟨12,9,5,12,true⟩,4,9,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,0,6,0⟩),
  (14,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (2,⟨pre,⟨14,7,1,14,true⟩,1,7,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (4,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (8,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (14,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (17,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (4,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (3,⟨idle,⟨0,13,2,0,false⟩,0,0,12⟩),
  (1,⟨idle,⟨0,15,3,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,18,5,0,false⟩,0,0,15⟩),
  (1,⟨idle,⟨0,18,6,0,false⟩,0,0,15⟩),
  (69,⟨idle,⟨0,19,7,0,false⟩,0,0,15⟩),
  (225,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (6,⟨idle,⟨2,19,8,2,false⟩,0,0,15⟩),
  (6,⟨idle,⟨2,19,9,2,false⟩,0,0,15⟩),
  (7,⟨idle,⟨2,19,9,2,false⟩,0,0,19⟩),
  (1,⟨idle,⟨3,18,6,3,false⟩,0,0,15⟩),
  (1,⟨idle,⟨3,18,7,3,false⟩,0,0,14⟩),
  (8,⟨idle,⟨11,7,0,11,false⟩,0,0,12⟩),
  (2,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (1,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Sharp177Entries : Entries := [
  (⟨1,0,16,15⟩,⟨1,0,0,0⟩),
  (⟨29,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨2,1,15,14⟩,⟨2,0,0,0⟩),
  (⟨34,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨88,2,17,16⟩,⟨0,0,0,0⟩),
  (⟨2,2,17,17⟩,⟨0,0,0,0⟩),
  (⟨40,3,6,7⟩,⟨0,1,0,1⟩),
  (⟨4,3,6,6⟩,⟨1,1,0,2⟩),
  (⟨9,4,8,7⟩,⟨0,1,1,0⟩),
  (⟨7,5,7,8⟩,⟨0,1,1,0⟩),
  (⟨16,6,7,6⟩,⟨0,1,1,2⟩)]

theorem sharpWitness177 : jointSharp 177 4 Sharp177Hosts Sharp177Entries := by decide +kernel

theorem sharpData177 :
    let L := Sharp177Hosts
    let U := Sharp177Entries
    let v := liveDegrees L U
    let j := contacts L U
    let side := terminalSide L (tags U)
    report 4 L U = (80,80,0,16,240,92) ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (20,40,20,16,0,16) ∧
    jointSeven L (tags U) = ⟨0,9,0,10,5⟩ ∧
    (ws (side false) (fun y => y.d),ws (side true) (fun y => y.d),
      ws (side false) (fun y => y.z 177),ws (side true) (fun y => y.z 177)) =
        ((8494:ℤ),(8488:ℤ),(110:ℤ),(446:ℤ)) := by decide +kernel

#print axioms rejectsLive177
#print axioms sharpWitness177
#print axioms sharpData177
end Erdos151.Cap21.Limit.LiveCell
