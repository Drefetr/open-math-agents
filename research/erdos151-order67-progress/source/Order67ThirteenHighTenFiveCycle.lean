import Order67ThirteenHighTenFiveCycleProfile
import Order67ThirteenHighTenFiveSecond

/-! Both length-two walks from a five-contact ten would have to use the same intermediate vertex. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_cycle_impossible {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    (∀ v∈H, bareDegree G v=9 → ordinaryContacts G (lows H) v≤6) →
    (∀ x, bareDegree G x=10 → bareContacts G H x=5 →
      (∑ v∈H.filter (Bare G x),ordinaryContacts G (lows H) v)=29 →
      ∀ v∈H.filter (Bare G x),9≤bareDegree G v → spokes G H v≤5) →
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 → False := by
  intro H nine strict x gx dx
  let P := fun z => H.filter (Bare G z)
  let T := fun z => (P z).filter fun v => bareDegree G v=10 ∧ bareContacts G H v=5
  have prof := five_cycle_profile hG hc hn ha nine strict
  obtain ⟨two,_,few⟩ := prof x gx dx
  change (T x).card=2 at two
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have walk (y) (hy : y∈T x) :
      ∃ z v, z≠x ∧ v∈P x ∧ bareDegree G v≤8 ∧ P v={x,z} ∧ P x∩P z={y,v} := by
    obtain ⟨yp,gy,dy⟩ := mem_filter.mp hy
    have xy := (mem_filter.mp yp).2
    have m : x∈T y := mem_filter.mpr ⟨mem_filter.mpr ⟨xh,bare_symm xy⟩,gx,dx⟩
    have size : ((T y).erase x).card=1 := by
      have s : (T y).card=2 := (prof y gy dy).1
      rw [card_erase_of_mem m,s]
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<((T y).erase x).card by omega)
    obtain ⟨zx,zt⟩ := mem_erase.mp hz
    obtain ⟨zp,gz,dz⟩ := mem_filter.mp zt
    exact ⟨z,by
      obtain ⟨v,hv,gv,r,q⟩ := five_second hG hc hn ha x y z gx gy gz dx dy dz xy
        (mem_filter.mp zp).2 zx.symm (prof z gz dz).2.1 (prof y gy dy).2.1
      exact ⟨v,zx,hv,gv,r,q⟩⟩
  obtain ⟨a,am⟩ := card_pos.mp (show 0<(T x).card by omega)
  have size := card_erase_of_mem am
  obtain ⟨b,bm⟩ := card_pos.mp (show 0<((T x).erase a).card by omega)
  obtain ⟨ba,bt⟩ := mem_erase.mp bm
  obtain ⟨z,v,zx,vp,gv,r,q⟩ := walk a am
  obtain ⟨w,u,wx,up,gu,s,t⟩ := walk b bt
  have uv : u=v := card_le_one.mp few u (mem_filter.mpr ⟨up,gu⟩) v (mem_filter.mpr ⟨vp,gv⟩)
  subst u
  have ww : w∈P v := by rw [s]; simp
  rw [r,mem_insert,mem_singleton] at ww
  have wz := ww.resolve_left wx
  subst w
  have bb : b∈P x∩P z := by rw [t]; simp
  rw [q,mem_insert,mem_singleton] at bb
  have bv := bb.resolve_left ba
  have gb := (mem_filter.mp bt).2.1
  subst b
  omega

#print axioms five_cycle_impossible
end Erdos151.Order67.TenSlack
