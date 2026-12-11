import Order67ThirteenHighTwelveEightTenLocator

/-! Every actual eight-spoke ten graph gives a valid finite component profile with the same edges. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_profile_relabel
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} :
    let P := eightTenHighs G H
    ∃ profile : EightTenComponentProfile, eightTenComponentProfileValid profile ∧
      eightTenComponentVertexCount profile = P.card ∧
      ∃ e : Fin P.card ≃ P, ∀ u v, eightTenComponentAdjNat profile u.val v.val = true ↔ Bare G (e u).val (e v).val := by
  intro P
  obtain ⟨k,size,cycle,e,hCard,hPos,hCyc,hAdj,hSep⟩ :=
    rank_twelve_eight_ten_component_index (G := G) (H := H)
  let profile : EightTenComponentProfile := List.ofFn (fun c => (size c,cycle c))
  have hValid : eightTenComponentProfileValid profile := by
    intro p hp
    obtain ⟨c,hc⟩ := List.mem_ofFn.mp hp
    subst p
    exact ⟨hPos c,hCyc c⟩
  have hTotal : eightTenComponentVertexCount profile = P.card := by
    change ((List.ofFn (fun c => (size c,cycle c))).map Prod.fst).sum = P.card
    rw [List.map_ofFn,List.sum_ofFn]
    exact hCard
  let f : (Σ c : Fin k, Fin (size c)) ≃ Fin P.card := finSigmaFinEquiv.trans (finCongr hCard)
  let g := f.symm.trans e
  have hLoc (c : Fin k) (i : Fin (size c)) :
      eightTenComponentLocate profile (f ⟨c,i⟩).val = some ⟨c.val,size c,cycle c,i.val⟩ := by
    change eightTenComponentLocateFrom 0 profile (finSigmaFinEquiv (n := size) ⟨c,i⟩).val = _
    simpa only [Nat.zero_add] using eight_ten_locate_sigma_label size cycle c i 0
  refine ⟨profile,hValid,hTotal,g,?_⟩
  intro u v
  obtain ⟨⟨c,i⟩,rfl⟩ := f.surjective u
  obtain ⟨⟨d,j⟩,rfl⟩ := f.surjective v
  have hg (a : Σ z : Fin k, Fin (size z)) : g (f a) = e a := by simp [g]
  rw [hg,hg]
  unfold eightTenComponentAdjNat
  rw [hLoc,hLoc]
  change eightTenSameComponentAdjacent ⟨c.val,size c,cycle c,i.val⟩ ⟨d.val,size d,cycle d,j.val⟩ = true ↔ _
  by_cases hcd : c = d
  · subst d
    have hBool (a b : Fin (size c)) (hab : a < b) :
        eightTenSameComponentAdjacent ⟨c.val,size c,cycle c,a.val⟩ ⟨c.val,size c,cycle c,b.val⟩ = true ↔
          b.val = a.val + 1 ∨ (cycle c = true ∧ a.val = 0 ∧ b.val + 1 = size c) := by
      have hlt : a.val < b.val := hab
      have hb0 : b.val ≠ 0 := by omega
      have he : b.val + 1 ≠ a.val := by omega
      have hEq : a.val + 1 = b.val ↔ b.val = a.val + 1 := eq_comm
      by_cases hc : cycle c = true <;>
        simp [eightTenSameComponentAdjacent,hc,hb0,he,hEq]
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hBool i j hij).trans (hAdj c i j hij).symm
    · subst j
      have hc : ¬ (cycle c = true ∧ i.val = 0 ∧ i.val + 1 = size c) := fun ⟨h,hi,hN⟩ => by
        have h4 := hCyc c h
        omega
      have hn : ¬ Bare G (e ⟨c,i⟩).val (e ⟨c,i⟩).val := fun h => h.1.ne rfl
      simp [eightTenSameComponentAdjacent,hc,hn]
    · have hf : eightTenSameComponentAdjacent ⟨c.val,size c,cycle c,i.val⟩ ⟨c.val,size c,cycle c,j.val⟩ =
          eightTenSameComponentAdjacent ⟨c.val,size c,cycle c,j.val⟩ ⟨c.val,size c,cycle c,i.val⟩ := by
        simp [eightTenSameComponentAdjacent,Bool.or_left_comm,Bool.or_comm]
      rw [hf, hBool j i hji, ← hAdj c j i hji]
      exact ⟨flipBare,flipBare⟩
  · have hn : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    have h := hSep c d i j hcd
    simp [eightTenSameComponentAdjacent,hn,h]

#print axioms rank_twelve_eight_ten_profile_relabel
end Erdos151.Order67.RankTwelveCrossing
