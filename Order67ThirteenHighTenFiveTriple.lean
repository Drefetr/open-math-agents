import Order67ThirteenHighTenFiveOverlap

/-! Three five-contact tens cannot surround the same five-contact centre. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open scoped Classical

theorem five_pair_overlap {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    let P := fun z => H.filter (Bare G z)
    ∀ a b d, bareDegree G a=10 → bareContacts G H a=5 →
      a≠b → a≠d → b≠d → ¬Bare G a b → ¬Bare G a d →
      (P a∩P b).card+(P a∩P d).card≤5 := by
  intro H P a b d ga da ab ad bd nb nd
  let J := bareRow G a
  let O := (univ \ J).erase a
  let f := fun v => bareContacts G J v-2
  have out (v) (av : a≠v) (no : ¬Bare G a v) : v∈O :=
    mem_erase.mpr ⟨av.symm,mem_sdiff.mpr ⟨mem_univ _,fun h => no (mem_filter.mp h).2⟩⟩
  have cnt (v) : (P a∩P v).card≤f v+2 := by
    have sub : P a∩P v⊆J.filter (Bare G v) := by
      intro z hz
      obtain ⟨m,n⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,(mem_filter.mp n).2⟩
    have : (P a∩P v).card≤bareContacts G J v := card_le_card sub
    unfold f
    omega
  have lim : (∑ v∈O,f v)+(∑ v∈J \ H,(5-bareDegree G v))≤1 :=
    (rank_ten_original_five_exterior hG hc hn ha a ga da).2.1
  have eq := sum_erase_add O f (out b ab nb)
  have le := single_le_sum (s:=O.erase b) (f:=f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨bd.symm,out d ad nd⟩)
  have := cnt b
  have := cnt d
  omega

theorem five_no_triple {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
      ((H.filter (Bare G x)).filter fun z => bareDegree G z=10 ∧ bareContacts G H z=5).card≤2 := by
  intro H x gx dx
  let P := fun z => H.filter (Bare G z)
  let T := (P x).filter fun z => bareDegree G z=10 ∧ bareContacts G H z=5
  change T.card≤2
  by_contra! big
  obtain ⟨a,am⟩ := card_pos.mp (show 0<T.card by omega)
  have na := card_erase_of_mem am
  obtain ⟨b,bm⟩ := card_pos.mp (show 0<(T.erase a).card by omega)
  have nb := card_erase_of_mem bm
  obtain ⟨d,dm⟩ := card_pos.mp (show 0<((T.erase a).erase b).card by omega)
  obtain ⟨db,dm⟩ := mem_erase.mp dm
  obtain ⟨da,dm⟩ := mem_erase.mp dm
  obtain ⟨ba,bm⟩ := mem_erase.mp bm
  have hH : H.card=13 := hc
  have px : (P x).card=5 := dx
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have edge (v) (m : v∈T) : Bare G x v := (mem_filter.mp (mem_filter.mp m).1).2
  have root (v) (m : v∈T) : x∈P v := mem_filter.mpr ⟨xh,bare_symm (edge v m)⟩
  have sub (v) (m : v∈T) : P v⊆H \ P x := fun _ h =>
    mem_sdiff.mpr ⟨(mem_filter.mp h).1,disjoint_right.mp (adjacent_disjoint_high (edge v m)) h⟩
  have no (v w) (m : v∈T) (n : w∈T) : ¬Bare G v w :=
    fun h => h.2 ⟨x,(edge v m).1,(edge w n).1⟩
  have pair (u v w) (m : u∈T) (n : v∈T) (k : w∈T) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
      (P u∩P v).card+(P u∩P w).card≤5 :=
    five_pair_overlap hG hc hn ha u v w (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
      uv uw vw (no u v m n) (no u w m k)
  have l := pair a b d am bm dm ba.symm da.symm db.symm
  have m := pair b a d bm am dm ba db.symm da.symm
  have n := pair d a b dm am bm da db ba.symm
  rw [inter_comm (P b) (P a)] at m
  rw [inter_comm (P d) (P a),inter_comm (P d) (P b)] at n
  have top := card_le_card (union_subset (union_subset (sub a am) (sub b bm)) (sub d dm))
  rw [card_sdiff_of_subset (show P x⊆H from filter_subset _ _),hH,px] at top
  have u := card_union_add_card_inter (P a) (P b)
  have v := card_union_add_card_inter (P a∪P b) (P d)
  rw [union_inter_distrib_right] at v
  have w := card_union_add_card_inter (P a∩P d) (P b∩P d)
  have pos : 0<((P a∩P d)∩(P b∩P d)).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨root a am,root d dm⟩,mem_inter.mpr ⟨root b bm,root d dm⟩⟩⟩
  have ca : (P a).card=5 := (mem_filter.mp am).2.2
  have cb : (P b).card=5 := (mem_filter.mp bm).2.2
  have cd : (P d).card=5 := (mem_filter.mp dm).2.2
  omega

#print axioms five_pair_overlap
#print axioms five_no_triple
end Erdos151.Order67.TenSlack
