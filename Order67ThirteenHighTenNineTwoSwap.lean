import Order67ThirteenHighTenNineThreeEndpoint
import Order67ThirteenHighTenPrivateFibre

/-! Two independent low replacements are impossible when one discarded anchor is high. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a b u v : Fin 67}

structure NineRow (G : Graph) (H J : Finset (Fin 67)) (x : Fin 67) : Prop where
  ctx : ManyHigh.Context G H
  rank : G.indepNum=10
  cap : ∀ v, bareDegree G v≤9
  xh : x∈H
  xj : x∉J
  keep : 8≤bareContacts G J x
  ind : G.IsIndepSet J
  size : J.card=10
  width : (J∩H).card=5

theorem NineRow.two_swap (r : NineRow G H J x)
    (aj : a∈J∩H) (bj : b∈J) (ba : b≠a)
    (out : u∈lows H \ J) (ov : v∈lows H \ J) (ne : u≠v)
    (pu : ∀ z∈J,G.Adj u z → z=b ∨ z=a)
    (pv : ∀ z∈J,G.Adj v z → z=b ∨ z=a) : G.Adj u v := by
  by_contra no
  let R := (J.erase a).erase b
  have rs : R.card=8 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,bj⟩),card_erase_of_mem (mem_inter.mp aj).1,r.size]
  have sub : R⊆J := (erase_subset _ _).trans (erase_subset _ _)
  have rest (z) (hz : z∈R) : ¬(z=b ∨ z=a) :=
    fun h => h.elim (mem_erase.mp hz).1 (mem_erase.mp (mem_erase.mp hz).2).1
  have iv := indep_insert_of_misses (r.ind.mono sub) (x:=v)
    (fun z hz vz => rest z hz (pv z (sub hz) vz))
  let T := insert u (insert v R)
  have ti : G.IsIndepSet T := indep_insert_of_misses iv (x:=u) (by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact no
    exact fun uz => rest z m (pu z (sub m) uz))
  have ur : u∉R := fun h => (mem_sdiff.mp out).2 (sub h)
  have vr : v∉R := fun h => (mem_sdiff.mp ov).2 (sub h)
  have ts : T.card=10 := by
    unfold T
    rw [card_insert_of_notMem (by simp [ne,ur]),card_insert_of_notMem vr,rs]
  have uh := (mem_sdiff.mp (mem_sdiff.mp out).1).2
  have vh := (mem_sdiff.mp (mem_sdiff.mp ov).1).2
  have ss : T∩H⊆(J∩H).erase a := by
    intro z hz
    obtain ⟨zt,zh⟩ := mem_inter.mp hz
    rcases mem_insert.mp zt with rfl|vt
    · exact (uh zh).elim
    rcases mem_insert.mp vt with rfl|zr
    · exact (vh zh).elim
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp zr).2).1,mem_inter.mpr ⟨sub zr,zh⟩⟩
  have width := card_le_card ss
  rw [card_erase_of_mem aj,r.width] at width
  have xt : x∉T := fun h => r.xj (mem_inter.mp (mem_erase.mp (ss (mem_inter.mpr ⟨h,r.xh⟩))).2).1
  have keep : J.filter (Bare G x)⊆insert a (insert b (T.filter (Bare G x))) := by
    intro z hz
    obtain ⟨zj,xz⟩ := mem_filter.mp hz
    by_cases za : z=a
    · exact mem_insert.mpr (Or.inl za)
    by_cases zb : z=b
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl zb))
    have zr : z∈R := mem_erase.mpr ⟨zb,mem_erase.mpr ⟨za,zj⟩⟩
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem zr),xz⟩))
  have k := (r.keep.trans (card_le_card keep)).trans (card_insert_le _ _)
  have i : (insert b (T.filter (Bare G x))).card≤bareContacts G T x+1 := card_insert_le _ _
  have floor := retained_grade_cost r.ctx r.rank ti ts xt
  have small := sum_le_sum (s:=T∩H) (fun v _ => r.cap v)
  rw [sum_const,smul_eq_mul] at small
  omega

#print axioms NineRow.two_swap
end Erdos151.Order67.TenSlack
