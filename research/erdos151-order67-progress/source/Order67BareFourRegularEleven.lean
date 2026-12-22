import Order67FourRegularMuTwo

/-! Bare incidence obstruction for eleven highs with four bare neighbours each. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem bare_four_regular_eleven_impossible
    {G : SimpleGraph (Fin 67)} {V : Finset (Fin 67)} (hV : V.card = 11)
    (hFour : ∀ v ∈ V, bareContacts G V v = 4)
    (hTwo : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ¬Bare G u v →
      2 ≤ bareContacts G (V.filter (Bare G u)) v) : False := by
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hExact (u : Fin 67) (hu : u ∈ V) (v : Fin 67) (hv : v ∈ V) (hne : u ≠ v)
      (hn : ¬Bare G u v) : bareContacts G (V.filter (Bare G u)) v = 2 := by
    let R := V.filter (Bare G u)
    let W := (V \ R).erase u
    have hR4 : R.card = 4 := hFour u hu
    have huR : u ∉ R := fun h => (mem_filter.mp h).2.1.ne rfl
    have hW6 : W.card = 6 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu,huR⟩),card_sdiff_of_subset (filter_subset _ _),hV,hR4]
    have hvW : v ∈ W := mem_erase.mpr ⟨hne.symm,mem_sdiff.mpr ⟨hv,fun h => hn (mem_filter.mp h).2⟩⟩
    have hWlow (w : Fin 67) (hw : w ∈ W) : 2 ≤ bareContacts G R w := by
      obtain ⟨hwu,⟨hwV,hwR⟩⟩ := (mem_erase.mp hw).imp_right mem_sdiff.mp
      exact hTwo u hu w hwV hwu.symm (fun h => hwR (mem_filter.mpr ⟨hwV,h⟩))
    have hRcap (r : Fin 67) (hr : r ∈ R) : bareContacts G W r ≤ 3 := by
      obtain ⟨hrV,hur⟩ := mem_filter.mp hr
      have hs : insert u (W.filter (Bare G r)) ⊆ V.filter (Bare G r) :=
        insert_subset (mem_filter.mpr ⟨hu,hSym hur⟩)
          (filter_subset_filter _ (erase_subset _ _ |>.trans sdiff_subset))
      have hh := card_le_card hs
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)] at hh
      change bareContacts G W r + 1 ≤ bareContacts G V r at hh
      rw [hFour r hrV] at hh
      omega
    have hUpper := sum_le_sum (s := R) (g := fun _ => 3) hRcap
    rw [sum_const,smul_eq_mul,hR4,sum_bareContacts_comm] at hUpper
    have hLower := sum_le_sum (s := W.erase v) (f := fun _ => 2)
      (fun w hw => hWlow w (mem_erase.mp hw).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hvW,hW6] at hLower
    have hAdd := sum_erase_add W (bareContacts G R) hvW
    have hMin := hWlow v hvW
    change bareContacts G R v = 2
    omega
  let X := {v : Fin 67 // v ∈ V}
  haveI : Fintype X := Fintype.ofFinite X
  let G' : SimpleGraph X :=
    { Adj := fun a b => Bare G a.1 b.1
      symm := ⟨fun _ _ h => hSym h⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  haveI : DecidableRel G'.Adj := fun _ _ => Classical.propDecidable _
  have hCard : Fintype.card X = 11 := (Fintype.card_coe V).trans hV
  have hDeg (v : X) : G'.degree v = 4 := by
    have hEq : (G'.neighborFinset v).card = (V.filter (Bare G v.1)).card := by
      apply Finset.card_bij (fun w _ => w.1)
      · intro w hw
        exact mem_filter.mpr ⟨w.2,(G'.mem_neighborFinset v w).mp hw⟩
      · intro w _ z _ h
        exact Subtype.ext h
      · intro w hw
        obtain ⟨hwV,hvw⟩ := mem_filter.mp hw
        exact ⟨⟨w,hwV⟩,(G'.mem_neighborFinset v ⟨w,hwV⟩).mpr hvw,rfl⟩
    rw [←card_neighborFinset_eq_degree,hEq]
    exact hFour v.1 v.2
  have hTri (a b d : X) (hab : G'.Adj a b) (hbd : G'.Adj b d) (hda : G'.Adj d a) : False :=
    hda.2 ⟨b.1,hbd.1,hab.1.symm⟩
  apply not_four_regular_mu_two_of_card_eleven G' hCard hDeg hTri
  intro a b hab hn
  have he : (univ.filter (fun x : X => G'.Adj a x ∧ G'.Adj b x)).card =
      bareContacts G (V.filter (Bare G a.1)) b.1 := by
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨x.2,ha⟩,hb⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨⟨hxV,ha⟩,hb⟩ := (mem_filter.mp hx).imp_left mem_filter.mp
      exact ⟨⟨x,hxV⟩,mem_filter.mpr ⟨mem_univ _,ha,hb⟩,rfl⟩
  rw [he]
  exact hExact a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h)) hn

#print axioms bare_four_regular_eleven_impossible
end Erdos151.Order67
