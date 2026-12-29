import Sites109

/-! Delete the fourth triple without changing any of the first three rows. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.Direct (Enumeration)

private def upSite (s : Fin 13) : Fin 16 := ⟨s.val, by omega⟩
private def upRoot (i : Fin 3) : Fin 4 := ⟨i.val, by omega⟩
private def owner3 (s : Fin 13) : Option (Fin 3) :=
  if 4 ≤ s.val then some ⟨(s.val - 4) / 3, by omega⟩ else none

private theorem lift_owner : ∀ s, fourSites.owner (upSite s) = (owner3 s).map upRoot := by
  decide +kernel

private def net3 : Graph (Fin 13) where
  adj x y := fourSites.net.adj (upSite x) (upSite y)
  symm := fun h => fourSites.net.symm h
  loopless := fun x => fourSites.net.loopless (upSite x)

/-- The induced site graph on the four empty sites and the first three triples. -/
def threeSites : Sites (Fin 3) (Fin 13) where
  net := net3
  owner := owner3
  free := fun x y z => fourSites.free (upSite x) (upSite y) (upSite z)
  mates := by
    intro x y i hx hy
    exact fourSites.mates (upSite x) (upSite y) (upRoot i)
      (by rw [lift_owner, hx]; rfl) (by rw [lift_owner, hy]; rfl)

private theorem injectSite : Function.Injective upSite :=
  fun _ _ eq => Fin.ext (congrArg (@Fin.val 16) eq)

private theorem injectRoot : Function.Injective upRoot :=
  fun _ _ eq => Fin.ext (congrArg (@Fin.val 4) eq)

private theorem fibres (i : Fin 3) :
    image upSite (fun s => threeSites.owner s = some i) =
    (fun s => fourSites.owner s = some (upRoot i)) := by
  have covers : ∀ i : Fin 3, ∀ s, fourSites.owner s = some (upRoot i) →
      ∃ t, owner3 t = some i ∧ upSite t = s := by decide +kernel
  funext s
  apply propext
  constructor
  · rintro ⟨t, own, rfl⟩
    change owner3 t = _ at own
    rw [lift_owner, own]
    rfl
  · exact covers i s

theorem threeProfile : Profile threeSites (indices 3) (indices 13) 2 10 := by
  constructor
  · rw [card_indices, card_indices]
  · intro i
    rw [← card_image (indices 16) _ injectSite, fibres]
    exact fourProfile.copies _
  · intro B ind
    have lifted := fourProfile.bound (image upSite B)
      ((independent_image (fun x y => show threeSites.net.adj x y ↔
          fourSites.net.adj (upSite x) (upSite y) from Iff.rfl) B).mpr ind)
    have sub : (indices 4).card (used fourSites (image upSite B)) ≤
        (indices 3).card (used threeSites B) := by
      rw [← card_image (indices 4) _ injectRoot]
      apply Enumeration.mono
      rintro i ⟨_, ⟨t, bt, rfl⟩, own⟩
      rw [lift_owner] at own
      cases h : owner3 t with
      | none => rw [h] at own; cases own
      | some j =>
          rw [h] at own
          exact ⟨j, ⟨t, bt, h⟩, Option.some.inj own⟩
    rw [card_image _ (indices 13) injectSite] at lifted
    exact Nat.le_trans lifted (Nat.add_le_add_right sub 2)

#check threeProfile
#print axioms threeProfile
end Erdos151.Restore109
