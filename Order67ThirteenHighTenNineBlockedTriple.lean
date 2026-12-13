import Order67ThirteenHighTenCrossBudget
import Order67NineAnchorVerifiedFloor

/-! At the seven pivot, all highs avoiding w force a second excess column. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open ManyHigh (bareRow bare_row_cut)
open ElevenSlack (excess crossLoss)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {z a b w x : Fin 67}

theorem nine_blocked_triple (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (hz : z∈H) (gz : bareDegree G z=9) (dz : bareContacts G H z=3)
    (ah : a∈H) (bh : b∈H) (ga : bareDegree G a=7) (gb : bareDegree G b≤8)
    (za : Bare G z a) (zb : Bare G z b) (ab : a≠b) (da : 2≤bareContacts G H a)
    (db : 2≤bareContacts G H b) (wh : w∈H) (zw : Bare G z w) (wa : w≠a) (wb : w≠b)
    (xa : Bare G x a) (xz : x≠z)
    (block : ∀ y∈H, y≠w → ¬Bare G w y → y=x ∨ Bare G x y) : False := by
  let J := bareRow G z
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent z
  have js : J.card=9 := (TwelveHighUpper.bare_row_card z).trans gz
  have jw : (J∩H).card=3 := (bare_row_cut (G:=G) (H:=H) z).2.trans dz
  have aj : a∈J := mem_filter.mpr ⟨mem_univ _,za⟩
  have bj : b∈J := mem_filter.mpr ⟨mem_univ _,zb⟩
  have zj : z∉J := fun h => (mem_filter.mp h).2.1.ne rfl
  have non : ¬ OrdinaryLocal G J := by
    intro loc
    have floor : 52≤effective G J := effective_floor_at_local_nine c.fourFree c.no14 ji loc js
    have raw := bareDegree_sum_eq_effective_add_excess ji
    change (∑ y∈J,bareDegree G y)=effective G J+∑ y∈univ \ J,(bareContacts G J y-2) at raw
    have cnt : bareContacts G J z=9 := by
      have eq : J.filter (Bare G z)=J := filter_eq_self.mpr fun y hy => (mem_filter.mp hy).2
      unfold bareContacts
      rw [eq,js]
    have r := single_le_sum (s:=univ \ J) (f:=fun y => bareContacts G J y-2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ z,zj⟩)
    have mem : a∈J∩H := mem_inter.mpr ⟨aj,ah⟩
    have hi := sum_le_sum (s:=(J∩H).erase a) (fun y _ => (bare_degree_le_independence_number G y).trans_eq ha)
    rw [sum_const,smul_eq_mul,card_erase_of_mem mem,jw] at hi
    have := sum_erase_add (J∩H) (bareDegree G) mem
    have := c.raw_partition_bound J
    have := card_sdiff_add_card_inter J H
    omega
  obtain ⟨T,ti,st⟩ := exists_ordinary_enlargement_step ji non
  have ts : T.card=10 := by rw [st.size,js]
  have floor : 63≤effective G T :=
    effective_floor_at_local_ten c.fourFree c.no14 ti (ordinary_local_of_maximum_independent ti (ts.trans ha.symm)) ts
  have width := AtMostFiveHigh.step_high_bound (H:=H) st
  have part := card_sdiff_add_card_inter J T
  have loss := st.lost
  have kt : (J∩T).card≤bareContacts G T z := card_le_card fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩
  have zt : z∉T := by
    intro h
    have zero : bareContacts G T z=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨k,e⟩ := mem_filter.mp hv
      exact ti h k e.1.ne e.1
    omega
  have cap := cross_budget c hH ha cut ti
  unfold crossLoss excess at cap
  have r := single_le_sum (s:=univ \ T) (f:=fun y => bareContacts G T y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ z,zt⟩)
  have q := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hz,zt⟩)
  have mono : bareContacts G (T∩H) z≤bareContacts G H z := card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) z
  have ca := bare_row_cut (G:=G) (H:=H) a
  have cb := bare_row_cut (G:=G) (H:=H) b
  let f := fun v => 15-(bareDegree G v+spokes G H v)
  have ra : 3≤f a := by unfold f; omega
  have rb : 1≤f b := by unfold f; omega
  have both : a∈T ∨ b∈T := by
    by_contra! miss
    have s : ({a,b} : Finset (Fin 67))⊆J \ T := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact mem_sdiff.mpr ⟨aj,miss.1⟩
      · exact mem_sdiff.mpr ⟨bj,miss.2⟩
    have bound := (card_le_card s).trans loss
    simp [ab] at bound
  have mincost : 1≤∑ v∈T∩H,f v := by
    rcases both with h|h
    · exact (le_trans (by decide : 1≤3) ra).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨h,ah⟩))
    · exact rb.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨h,bh⟩))
  have five : (T∩H).card=5 := by
    by_contra ne
    have out : a∉T := by
      intro h
      have large := ra.trans (single_le_sum (s:=T∩H) (f:=f) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨h,ah⟩))
      unfold f at large
      omega
    have small : bareContacts G (T∩H) z+1≤bareContacts G H z := by
      have sub : insert a ((T∩H).filter (Bare G z))⊆H.filter (Bare G z) := by
        apply insert_subset (mem_filter.mpr ⟨ah,za⟩)
        exact filter_subset_filter _ inter_subset_right
      have sz := card_le_card sub
      rw [card_insert_of_notMem (by simp [out])] at sz
      exact sz
    unfold f at mincost
    omega
  have p := card_sdiff_add_card_inter T J
  rw [inter_comm T J] at p
  have sm : (T∩H) \ (J∩H) ⊆ T \ J := by
    intro y hy
    obtain ⟨k,n⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp k).1,fun h => n (mem_inter.mpr ⟨h,(mem_inter.mp k).2⟩)⟩
  have := card_le_card sm
  have := card_sdiff_add_card_inter (T∩H) (J∩H)
  have eq : T∩H∩(J∩H)=J∩H := eq_of_subset_of_card_le inter_subset_right (by omega)
  have sub : ({a,b} : Finset (Fin 67))⊆T∩H := by
    have s : ({a,b} : Finset (Fin 67))⊆J∩H := by
      intro v hv
      rcases mem_insert.mp hv with e|e
      · rw [e]; exact mem_inter.mpr ⟨aj,ah⟩
      · rw [mem_singleton.mp e]; exact mem_inter.mpr ⟨bj,bh⟩
    rw [←eq] at s
    exact s.trans inter_subset_left
  have wk : w∈J∩H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,zw⟩,wh⟩
  have wt : w∈T∩H := inter_subset_left (show w∈T∩H∩(J∩H) by rw [eq]; exact wk)
  have pay := sum_le_sum_of_subset (f:=f) (insert_subset wt sub)
  rw [sum_insert (by simp [wa,wb]),sum_insert (by simp [ab]),sum_singleton] at pay
  have atT : a∈T := (mem_inter.mp (sub (mem_insert_self _ _))).1
  have xt : x∉T := fun h => ti h atT xa.1.ne xa.1
  have lot : 4≤bareContacts G T x := by
    have ss : (T∩H).erase w⊆T.filter (Bare G x) := by
      intro y hy
      obtain ⟨yw,yk⟩ := mem_erase.mp hy
      obtain ⟨yt,yh⟩ := mem_inter.mp yk
      have no : ¬Bare G w y := fun h => ti (mem_inter.mp wt).1 yt h.1.ne h.1
      exact mem_filter.mpr ⟨yt,(block y yh yw no).resolve_left (fun h => xt (h ▸ yt))⟩
    have := card_le_card ss
    rw [card_erase_of_mem wt,five] at this
    exact this
  have two : ({x,z} : Finset (Fin 67))⊆univ \ T := insert_subset
    (mem_sdiff.mpr ⟨mem_univ _,xt⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,zt⟩))
  have extra := sum_le_sum_of_subset (f:=fun y => bareContacts G T y-2) two
  rw [sum_insert (by simp [xz]),sum_singleton] at extra
  unfold f at pay ra rb
  omega

#print axioms nine_blocked_triple
end Erdos151.Order67.TenSlack
