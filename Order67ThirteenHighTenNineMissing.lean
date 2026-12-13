import Order67ThirteenHighTenNineTripleSwap

/-! Each absent high pair costs one slot in each direction. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a b i u v w : Fin 67}

def Shared (G : Graph) (H J : Finset (Fin 67)) (a b : Fin 67) : Prop :=
  ∃ w∈lows H \ J, G.Adj w a ∧ G.Adj w b ∧ ∀ z∈J,G.Adj w z → z=a ∨ z=b

noncomputable def slotLoss (G : Graph) (H J : Finset (Fin 67)) (b : Fin 67) :=
  4-(matesAt G H J b).card

theorem NineRow.mate_map (r : NineRow G H J x) (bj : b∈J) :
    ∃ f : Fin 67 → Fin 67, Set.InjOn f (matesAt G H J b) ∧
      ∀ u∈matesAt G H J b, f u∈J∩H ∧ b≠f u ∧ Bare G (f u) u ∧
        ∀ z∈J,G.Adj u z → z=b ∨ z=f u := by
  let M := matesAt G H J b
  have pick (u) (hu : u∈M) := (mate_data hu).2.2
  choose! f hf ne edge hit using pick
  have inj : Set.InjOn f M := by
    intro u hu v hv eq
    by_contra uv
    have pv : ∀ z∈J,G.Adj v z → z=b ∨ z=f u := by rw [eq]; exact hit v hv
    have adj := r.two_swap (hf u hu) bj (ne u hu) (mate_data hu).1 (mate_data hv).1 uv (hit u hu) pv
    have av : Bare G (f u) v := by rw [eq]; exact edge v hv
    exact av.2 ⟨u,(edge u hu).1.symm,adj⟩
  exact ⟨f,inj,fun u hu => ⟨hf u hu,ne u hu,edge u hu,hit u hu⟩⟩

theorem NineRow.absent_bound (r : NineRow G H J x) (aj : a∈J∩H) (B : Finset (Fin 67))
    (inc : B⊆(J∩H).erase a) (no : ∀ b∈B, ¬Shared G H J a b) :
    B.card≤ slotLoss G H J a := by
  obtain ⟨f,inj,hit⟩ := r.mate_map (mem_inter.mp aj).1
  let M := matesAt G H J a
  have sub : M.image f⊆(J∩H).erase a \ B := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨fj,af,fu,p⟩ := hit u hu
    obtain ⟨uo,ua,_⟩ := mate_data hu
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨af.symm,fj⟩,fun m => no _ m ⟨u,uo,ua,fu.1.symm,p⟩⟩
  have small := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset inc,card_erase_of_mem aj,r.width] at small
  have ub := card_le_card inc
  rw [card_erase_of_mem aj,r.width] at ub
  unfold slotLoss
  omega

theorem NineRow.mixed_missing (r : NineRow G H J x) (il : i∈J \ H)
    (aj : a∈J∩H) (bj : b∈J∩H) (ab : a≠b)
    (uo : u∈lows H \ J) (vo : v∈lows H \ J) (uv : u≠v) (no : ¬G.Adj u v)
    (au : Bare G a u) (bv : Bare G b v)
    (hu : ∀ z∈J,G.Adj u z → z=i ∨ z=a) (hv : ∀ z∈J,G.Adj v z → z=i ∨ z=b) :
    ¬Shared G H J a b := by
  obtain ⟨ij,ih⟩ := mem_sdiff.mp il
  have ia : i≠a := fun h => ih (h.symm ▸ (mem_inter.mp aj).2)
  have ib : i≠b := fun h => ih (h.symm ▸ (mem_inter.mp bj).2)
  rintro ⟨w,wo,wa,wb,hw⟩
  have uw : u≠w := by
    intro e
    subst w
    exact (hu b (mem_inter.mp bj).1 wb).elim ib.symm ab.symm
  have vw : v≠w := by
    intro e
    subst w
    exact (hv a (mem_inter.mp aj).1 wa).elim ia.symm ab
  apply no
  exact r.three_swap aj bj ij ab ia ib uo vo wo uv uw vw
    (fun z zj uz => (hu z zj uz).imp_right Or.inl)
    (fun z zj vz => (hv z zj vz).imp_right Or.inr)
    (fun z zj wz => Or.inr (hw z zj wz))
    (fun h => au.2 ⟨w,wa,h.symm⟩) (fun h => bv.2 ⟨w,wb,h.symm⟩)

#print axioms NineRow.mate_map
#print axioms NineRow.absent_bound
#print axioms NineRow.mixed_missing
end Erdos151.Order67.TenSlack
