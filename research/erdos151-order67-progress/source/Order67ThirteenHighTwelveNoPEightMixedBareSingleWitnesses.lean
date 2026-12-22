import Order67ThirteenHighTwelveNoPEightMixedOnePairDiscarded
import Order67PEmptyEightOnePairTerminal

/-! The sole centre-covering discard must see the two singleton leaves. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_centre_covering_discard_sees_single_leaves
    {G : SimpleGraph (Fin 67)} {H J L M : Finset (Fin 67)} {u p a b d e x : Fin 67}
    (K : EightMixedProbe G H u p) (hK : K.anchors = J)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hab : Bare G a b) (had : Bare G a d) (hbe : Bare G b e)
    (hae : a ≠ e) (hbd : b ≠ d)
    (hCap : ∀ z, z ≠ u → bareContacts G J z ≤ 2)
    (hSelection : (a ∈ J ∧ e ∈ J) ∨ (b ∈ J ∧ d ∈ J) ∨ (d ∈ J ∧ e ∈ J))
    (hTarget : ∀ z ∈ ({a,b,d,e} : Finset (Fin 67)), z ∈ H ∧ z ≠ u ∧ z ≠ p ∧
      ¬G.Adj p z ∧ (∀ y, G.Adj z y → Bare G z y)) :
    let C := ((lows H).filter (Bare G u)) \ J
    (∀ y ∈ C, y ≠ x → ∃ v ∈ L, Bare G y v ∧ ∃ w ∈ M, Bare G y w) →
    (∀ y ∈ C, ∀ v ∈ L, ∀ w ∈ M, Bare G y v → Bare G y w →
      ∀ z ∈ ({a,b,d,e} : Finset (Fin 67)), ¬Bare G y z) →
    Bare G x d ∧ Bare G x e := by
  intro C hRoute hMiss
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hWitness (z : Fin 67) (hz : z ∈ ({a,b,d,e} : Finset (Fin 67)))
      (hSelected : z ∈ J ∨ 2 ≤ bareContacts G (J ∩ H) z) : Bare G x z := by
    obtain ⟨hzH,hzu,hzp,hpz,hPure⟩ := hTarget z hz
    obtain ⟨y,hy,hyz⟩ := K.pure_witness_meets_discarded ctx hH hAlpha hP huH hu8 hpH hup hzH hzp hpz hPure
      (by rw [hK]; exact hCap z hzu) (hK.symm ▸ hSelected)
    rw [hK] at hy
    by_cases he : y = x
    · exact he ▸ hyz
    obtain ⟨v,hv,hyv,w,hw,hyw⟩ := hRoute y hy he
    exact (hMiss y hy v hv w hw hyv hyw z hz hyz).elim
  have hTwo (s t z : Fin 67) (hs : s ∈ ({a,b,d,e} : Finset (Fin 67))) (ht : t ∈ ({a,b,d,e} : Finset (Fin 67)))
      (hst : s ≠ t) (hsJ : s ∈ J) (htJ : t ∈ J) (hzs : Bare G z s) (hzt : Bare G z t) :
      2 ≤ bareContacts G (J ∩ H) z := by
    have hSub : ({s,t} : Finset (Fin 67)) ⊆ (J ∩ H).filter (Bare G z) :=
      insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨hsJ,(hTarget s hs).1⟩,hzs⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_inter.mpr ⟨htJ,(hTarget t ht).1⟩,hzt⟩))
    have hh := card_le_card hSub
    rwa [card_pair hst] at hh
  have ha : a ∈ ({a,b,d,e} : Finset (Fin 67)) := by simp
  have hb : b ∈ ({a,b,d,e} : Finset (Fin 67)) := by simp
  have hd : d ∈ ({a,b,d,e} : Finset (Fin 67)) := by simp
  have he : e ∈ ({a,b,d,e} : Finset (Fin 67)) := by simp
  rcases hSelection with ⟨haJ,heJ⟩ | ⟨hbJ,hdJ⟩ | ⟨hdJ,heJ⟩
  · have hxa := hWitness a ha (Or.inl haJ)
    have hxb := hWitness b hb (Or.inr (hTwo a e b ha he hae haJ heJ (hSym hab) hbe))
    exact (hab.2 ⟨x,hxa.1,hxb.1⟩).elim
  · have hxb := hWitness b hb (Or.inl hbJ)
    have hxa := hWitness a ha (Or.inr (hTwo b d a hb hd hbd hbJ hdJ hab had))
    exact (hab.2 ⟨x,hxa.1,hxb.1⟩).elim
  · exact ⟨hWitness d hd (Or.inl hdJ),hWitness e he (Or.inl heJ)⟩

#print axioms rank_twelve_centre_covering_discard_sees_single_leaves
end Erdos151.Order67.ThirteenHighThirteen
