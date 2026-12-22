import Order67ThirteenHighTenNineMateRows

/-! Forbid independent triples of lows supported on three anchors including two highs. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows effective)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a b i u v w : Fin 67}

theorem NineRow.three_swap (r : NineRow G H J x) (aj : a∈J∩H) (bj : b∈J∩H)
    (ij : i∈J) (ab : a≠b) (ia : i≠a) (ib : i≠b)
    (uo : u∈lows H \ J) (vo : v∈lows H \ J) (wo : w∈lows H \ J)
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (hu : ∀ z∈J,G.Adj u z → z=i ∨ z=a ∨ z=b)
    (hv : ∀ z∈J,G.Adj v z → z=i ∨ z=a ∨ z=b)
    (hw : ∀ z∈J,G.Adj w z → z=i ∨ z=a ∨ z=b)
    (nu : ¬G.Adj u w) (nv : ¬G.Adj v w) : G.Adj u v := by
  by_contra no
  let R := ((J.erase a).erase b).erase i
  have sub : R⊆J := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have size : R.card=7 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,ij⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨ab.symm,(mem_inter.mp bj).1⟩),card_erase_of_mem (mem_inter.mp aj).1,r.size]
  have away (z) (hz : z∈R) : ¬(z=i ∨ z=a ∨ z=b) := by
    obtain ⟨zi,h⟩ := mem_erase.mp hz
    obtain ⟨zb,h⟩ := mem_erase.mp h
    exact fun e => e.elim zi (fun f => f.elim (mem_erase.mp h).1 zb)
  have wi := indep_insert_of_misses (r.ind.mono sub) (x:=w) (fun z h m => away z h (hw z (sub h) m))
  have vi := indep_insert_of_misses wi (x:=v) (by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact nv
    exact fun m => away z h (hv z (sub h) m))
  let T := insert u (insert v (insert w R))
  have ti : G.IsIndepSet T := indep_insert_of_misses vi (x:=u) (by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|h
    · exact no
    · exact nu
    exact fun m => away z h (hu z (sub h) m))
  have ur : u∉R := fun m => (mem_sdiff.mp uo).2 (sub m)
  have vr : v∉R := fun m => (mem_sdiff.mp vo).2 (sub m)
  have wr : w∉R := fun m => (mem_sdiff.mp wo).2 (sub m)
  have ts : T.card=10 := by
    unfold T
    rw [card_insert_of_notMem (by simp [uv,uw,ur]),card_insert_of_notMem (by simp [vw,vr]),
      card_insert_of_notMem wr,size]
  have incl : T∩H⊆((J∩H).erase a).erase b := by
    intro z hz
    obtain ⟨m,h⟩ := mem_inter.mp hz
    simp only [T,mem_insert] at m
    rcases m with rfl|rfl|rfl|q
    · exact ((mem_sdiff.mp (mem_sdiff.mp uo).1).2 h).elim
    · exact ((mem_sdiff.mp (mem_sdiff.mp vo).1).2 h).elim
    · exact ((mem_sdiff.mp (mem_sdiff.mp wo).1).2 h).elim
    have p := (mem_erase.mp q).2
    exact mem_erase.mpr ⟨(mem_erase.mp p).1,mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp p).2).1,mem_inter.mpr ⟨sub q,h⟩⟩⟩
  have width := card_le_card incl
  rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bj⟩),card_erase_of_mem aj,r.width] at width
  have floor : 63≤effective G T := effective_floor_at_local_ten r.ctx.fourFree r.ctx.no14 ti
    (ordinary_local_of_maximum_independent ti (ts.trans r.rank.symm)) ts
  have eq := bareDegree_sum_eq_effective_add_excess ti
  change (∑ v∈T,bareDegree G v)=effective G T+∑ z∈univ \ T,(bareContacts G T z-2) at eq
  have raw := r.ctx.raw_partition_bound T
  have top := sum_le_sum (s:=T∩H) (fun z _ => r.cap z)
  rw [sum_const,smul_eq_mul] at top
  have := card_sdiff_add_card_inter T H
  omega

#print axioms NineRow.three_swap
end Erdos151.Order67.TenSlack
