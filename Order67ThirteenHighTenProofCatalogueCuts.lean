import Order67ThirteenHighPositiveWidthCutoff
import Order67ThirteenHighTenRootedFiveWeight

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTenProofCatalogueCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTenJointRootCuts G ∧ (∀ x, bareContacts G H x = 10 →
    let P := H.filter (Bare G x)
    (∑ y ∈ P, bareContacts G H y) ≤ 26 ∧ (∑ y ∈ P, bareContacts G (H \ insert x P) y) ≤ 16)

theorem rank_ten_original_proof_catalogue_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) : RankTenProofCatalogueCuts G :=
  ⟨rank_ten_original_joint_root_cuts hG hc hn ha,
    RankTenJoint.rank_ten_original_ten_neighbours_omitted_contacts_le_sixteen hG hc hn ha⟩

#print axioms rank_ten_original_proof_catalogue_cuts
end Erdos151.Order67
