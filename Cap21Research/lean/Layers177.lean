import LayerProfiles
import SplitProfiles

/-! Smaller denominators with integral live labels. The last assignment
    requires positive delayed mass in the broader selection. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def Layers177Hosts : Profile := [
  (378,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (10,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (142,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (50,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (7,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (41,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (34,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (46,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (19,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (11,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (14,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (7,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (35,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (6,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (44,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (1,⟨pre,⟨16,4,1,16,true⟩,1,4,0⟩),
  (40,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (43,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (10,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,17,8,0,false⟩,0,0,17⟩),
  (74,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (18,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (354,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (314,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (35,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (2,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (8,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (22,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Layers177Entries : Entries := [
  (⟨213,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨51,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨114,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨6,1,16,15⟩,⟨1,0,0,0⟩),
  (⟨4,1,16,16⟩,⟨0,0,0,0⟩),
  (⟨2,2,6,6⟩,⟨0,0,0,0⟩),
  (⟨110,2,7,6⟩,⟨0,1,0,1⟩),
  (⟨20,2,7,7⟩,⟨0,1,1,0⟩),
  (⟨10,2,6,6⟩,⟨0,1,1,1⟩),
  (⟨30,3,6,6⟩,⟨0,1,1,2⟩),
  (⟨20,3,7,7⟩,⟨0,1,1,2⟩)]

theorem layersWitness177 :
    jointStage 177 10 Layers177Hosts Layers177Entries true ∧
    layerChecks 3 3 10 Layers177Hosts Layers177Entries := by
  decide +kernel

theorem layersData177 :
    let L := Layers177Hosts
    let U := Layers177Entries
    let v := liveDegrees L U
    let j := contacts L U
    splitTotals L U = (378,264,202,0,3,0) ∧
    stageTotals true L U = (384,288,154,24,0) ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (30,120,50,20,10,50) ∧
    (U.all fun u => u.2.onSet == 0 || u.1.count % 10 == 0) = true ∧
    (L.filter fun u => u.2.role == last).map Prod.fst = [10] := by
  decide +kernel

#print axioms layersWitness177
#print axioms layersData177

def Nested177Hosts : Profile := [
  (449,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (17,⟨stay,⟨9,12,1,9,true⟩,0,0,0⟩),
  (170,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (60,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (3,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (8,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (46,⟨pre,⟨8,13,3,8,true⟩,0,11,0⟩),
  (40,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (56,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (22,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (1,⟨pre,⟨8,13,5,8,true⟩,0,12,0⟩),
  (1,⟨pre,⟨9,12,3,9,true⟩,1,11,0⟩),
  (14,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (1,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (16,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (6,⟨pre,⟨13,8,1,13,true⟩,0,8,0⟩),
  (8,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (35,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (7,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (1,⟨pre,⟨14,7,2,14,true⟩,6,7,0⟩),
  (52,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (48,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (55,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (12,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (3,⟨idle,⟨0,14,3,0,false⟩,0,0,14⟩),
  (83,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (1,⟨idle,⟨0,19,8,0,false⟩,0,0,15⟩),
  (457,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (373,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (41,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (1,⟨idle,⟨2,19,9,2,false⟩,0,0,20⟩),
  (1,⟨idle,⟨4,17,6,4,false⟩,0,0,15⟩),
  (10,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (26,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Nested177Entries : Entries := [
  (⟨257,0,16,17⟩,⟨0,0,0,0⟩),
  (⟨60,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨132,0,17,17⟩,⟨0,0,0,0⟩),
  (⟨11,1,16,15⟩,⟨1,0,0,0⟩),
  (⟨6,1,16,16⟩,⟨0,0,0,0⟩),
  (⟨2,2,6,6⟩,⟨0,0,0,0⟩),
  (⟨132,2,7,6⟩,⟨0,1,0,1⟩),
  (⟨24,2,7,7⟩,⟨0,1,1,0⟩),
  (⟨12,2,6,6⟩,⟨0,1,1,1⟩),
  (⟨36,3,6,6⟩,⟨0,1,1,2⟩),
  (⟨24,3,7,7⟩,⟨0,1,1,2⟩)]

theorem nestedWitness177 :
    jointStage 177 12 Nested177Hosts Nested177Entries true ∧
    layerChecks 3 4 12 Nested177Hosts Nested177Entries := by
  decide +kernel

theorem nestedData177 :
    let L := Nested177Hosts
    let U := Nested177Entries
    let v := liveDegrees L U
    let j := contacts L U
    splitTotals L U = (449,317,283,0,3,0) ∧
    stageTotals true L U = (457,343,219,26,0) ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (36,144,60,24,12,60) ∧
    (U.all fun u => u.2.onSet == 0 || u.1.count % 12 == 0) = true ∧
    (L.filter fun u => u.2.role == last).map Prod.fst = [12] := by
  decide +kernel

#print axioms nestedWitness177
#print axioms nestedData177

def Delay177Hosts : Profile := [
  (3,⟨stay,⟨8,13,1,8,true⟩,0,0,0⟩),
  (2479,⟨stay,⟨8,13,2,8,true⟩,0,0,0⟩),
  (910,⟨stay,⟨20,1,1,18,true⟩,0,0,0⟩),
  (320,⟨stay,⟨21,0,0,18,true⟩,0,0,0⟩),
  (267,⟨pre,⟨8,13,2,8,true⟩,0,11,0⟩),
  (43,⟨pre,⟨8,13,3,8,true⟩,0,10,0⟩),
  (208,⟨pre,⟨8,13,3,8,true⟩,0,12,0⟩),
  (291,⟨pre,⟨8,13,4,8,true⟩,0,9,0⟩),
  (124,⟨pre,⟨8,13,4,8,true⟩,0,13,0⟩),
  (74,⟨pre,⟨9,12,4,9,true⟩,1,12,0⟩),
  (11,⟨pre,⟨10,11,4,10,true⟩,2,11,0⟩),
  (71,⟨pre,⟨11,10,4,11,true⟩,3,10,0⟩),
  (1,⟨pre,⟨12,9,4,12,true⟩,0,7,0⟩),
  (56,⟨pre,⟨13,8,1,13,true⟩,0,8,0⟩),
  (103,⟨pre,⟨13,8,2,13,true⟩,0,8,0⟩),
  (105,⟨pre,⟨14,7,1,14,true⟩,1,6,0⟩),
  (11,⟨pre,⟨14,7,1,14,true⟩,1,7,0⟩),
  (1,⟨pre,⟨14,7,1,14,true⟩,6,7,0⟩),
  (37,⟨pre,⟨14,7,2,14,true⟩,0,7,0⟩),
  (267,⟨pre,⟨14,7,3,14,true⟩,0,6,0⟩),
  (259,⟨pre,⟨18,0,0,18,true⟩,2,0,0⟩),
  (311,⟨pre,⟨18,0,0,18,true⟩,3,0,0⟩),
  (64,⟨last,⟨18,0,0,18,true⟩,0,0,0⟩),
  (2,⟨idle,⟨0,13,2,0,false⟩,0,0,13⟩),
  (4,⟨idle,⟨0,14,4,0,false⟩,0,0,14⟩),
  (1,⟨idle,⟨0,18,8,0,false⟩,0,0,18⟩),
  (322,⟨idle,⟨0,19,7,0,false⟩,0,0,17⟩),
  (2,⟨idle,⟨0,19,7,0,false⟩,0,0,19⟩),
  (2729,⟨idle,⟨0,19,8,0,false⟩,0,0,16⟩),
  (1742,⟨idle,⟨0,19,8,0,false⟩,0,0,17⟩),
  (104,⟨idle,⟨0,19,8,0,false⟩,0,0,18⟩),
  (207,⟨idle,⟨2,19,8,2,false⟩,0,0,16⟩),
  (11,⟨idle,⟨10,7,0,10,false⟩,0,0,12⟩),
  (53,⟨idle,⟨12,5,0,12,false⟩,0,0,11⟩),
  (135,⟨idle,⟨12,6,0,12,false⟩,0,0,12⟩)]

def Delay177Entries : Entries := [
  (⟨3,0,17,16⟩,⟨0,0,0,0⟩),
  (⟨1,1,14,15⟩,⟨2,0,0,0⟩),
  (⟨1,1,15,14⟩,⟨2,0,0,0⟩),
  (⟨7,1,15,16⟩,⟨1,0,0,0⟩),
  (⟨1142,1,16,17⟩,⟨0,0,0,0⟩),
  (⟨258,1,17,16⟩,⟨0,0,0,0⟩),
  (⟨1070,1,17,17⟩,⟨0,0,0,0⟩),
  (⟨2,2,6,6⟩,⟨0,0,0,0⟩),
  (⟨12,2,6,7⟩,⟨0,0,0,0⟩),
  (⟨64,2,6,6⟩,⟨0,1,0,0⟩),
  (⟨576,2,7,6⟩,⟨0,1,0,1⟩),
  (⟨64,3,7,6⟩,⟨0,1,0,2⟩),
  (⟨64,2,6,6⟩,⟨0,1,1,0⟩),
  (⟨192,2,6,6⟩,⟨0,1,1,1⟩),
  (⟨256,3,7,7⟩,⟨0,1,1,2⟩)]

theorem delayWitness177 :
    jointStage 177 64 Delay177Hosts Delay177Entries true ∧
    layerChecks 2 2 64 Delay177Hosts Delay177Entries := by
  decide +kernel

theorem delayData177 :
    let L := Delay177Hosts
    let U := Delay177Entries
    let v := liveDegrees L U
    let j := contacts L U
    splitTotals L U = (2482,1412,700,6,3,0) ∧
    stageTotals true L U = (2484,1432,684,20,6) ∧
    (v 0,v 1,v 2,j 0,j 1,j 2) = (192,768,320,64,192,256) ∧
    (U.all fun u => u.2.onSet == 0 || u.1.count % 64 == 0) = true ∧
    (L.filter fun u => u.2.role == last).map Prod.fst = [64] := by
  decide +kernel

#print axioms delayWitness177
#print axioms delayData177

end Erdos151.Cap21.Limit.LiveCell
