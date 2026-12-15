import Order67G11ZeroPrismCount

/-! Every vertex of either triangle sees two of the three major anchors.
Within a triangle these pairs of labels are all different. -/
namespace Erdos151.Order67.G11.PureAnchor.Prism

open Finset SimpleGraph
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y q a b c : V} {T U : Finset V}

theorem Row.others (R : Row G x T) (ha : a ∈ T) :
    ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have n : (T.erase a).card = 2 := by rw [card_erase_of_mem ha,R.card]
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp n
  have hb : b ∈ T.erase a := by rw [eq]; simp
  have hc : c ∈ T.erase a := by rw [eq]; simp
  exact ⟨b,mem_of_mem_erase hb,c,mem_of_mem_erase hc,(mem_erase.mp hb).1.symm,
    (mem_erase.mp hc).1.symm,bc⟩

theorem Tight.same_extra (H : Tight G x) (hy : y ∈ extra G x) (hq : q ∈ extra G x) : y = q :=
  card_le_one.mp H.one y hy q hq

theorem Tight.exception (H : Tight G x) (hy : y ∈ S G x)
    (ha : a ∈ J G x y) (minor : y ∉ major G x) : y ∈ extra G x := by
  have pos := defect_of_member H.h4 H.pure H.cap hy ha
  have n : ¬ 2 ≤ m G x y := fun s => minor (mem_filter.mpr ⟨hy,s⟩)
  exact mem_filter.mpr ⟨hy,.inl (by omega)⟩

theorem Tight.full_card (H : Tight G x) (d : G.degree x = 11) : 7 ≤ (full G x).card := by
  have sub : S G x ⊆ full G x ∪ (major G x ∪ extra G x) := by
    intro y hy
    simp only [full,major,extra,mem_union,mem_filter,hy,true_and]
    omega
  have n := (card_le_card sub).trans (card_union_le _ _)
  rw [card_S,d] at n
  have s := card_union_le (major G x) (extra G x)
  rw [H.three] at s
  have := H.one
  omega

theorem label_sub (G : SimpleGraph V) (x a : V) : labels G x a ⊆ major G x := filter_subset _ _

theorem label_A (G : SimpleGraph V) (x a : V) : labels G x a ⊆ A G x a := by
  intro y hy
  obtain ⟨m,j⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp j).2⟩

theorem inJ (hy : y ∈ labels G x a) : a ∈ J G x y := (mem_filter.mp hy).2

theorem Row.common (R : Row G x T) (H : Tight G x) (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) :
    ∃ y ∈ labels G x a, y ∈ labels G x b := by
  obtain ⟨y,hy,ay,by'⟩ := (R.edge a ha b hb ne).2
  by_cases big : y ∈ major G x
  · exact ⟨y,mem_filter.mpr ⟨big,ay⟩,mem_filter.mpr ⟨big,by'⟩⟩
  have ey := H.exception hy ay big
  have low : m G x y ≤ 1 := by
    by_contra! n
    exact big (mem_filter.mpr ⟨hy,n⟩)
  obtain ⟨q,hq,aq,bq⟩ := (H.toBase.minor_pair hy low ay by' ne).2
  have maj : q ∈ major G x := by
    by_contra small
    exact (mem_erase.mp hq).1 (H.same_extra (H.exception (mem_of_mem_erase hq) aq small) ey)
  exact ⟨q,mem_filter.mpr ⟨maj,aq⟩,mem_filter.mpr ⟨maj,bq⟩⟩

theorem Row.no_three (R : Row G x T) (H : Tight G x)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ay : y ∈ labels G x a) (by' : y ∈ labels G x b) (cy : y ∈ labels G x c) : False :=
  free_J G x y H.h4 a (inJ ay) b (inJ by') c (inJ cy)
    ⟨(R.edge a ha b hb ab).1,(R.edge a ha c hc ac).1,(R.edge b hb c hc bc).1⟩

theorem Row.two (R : Row G x T) (H : Tight G x) (ha : a ∈ T) : (labels G x a).card = 2 := by
  obtain ⟨b,hb,c,hc,ab,ac,bc⟩ := R.others ha
  obtain ⟨p,ap,bp⟩ := R.common H ha hb ab
  obtain ⟨q,aq,cq⟩ := R.common H ha hc ac
  obtain ⟨s,bs,cs⟩ := R.common H hb hc bc
  have pq : p ≠ q := fun e => R.no_three H ha hb hc ab ac bc ap bp (e.symm ▸ cq)
  have lo : 1 < (labels G x a).card := one_lt_card.mpr ⟨p,ap,q,aq,pq⟩
  have sub : labels G x a ⊆ (major G x).erase s := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => R.no_three H ha hb hc ab ac bc (e ▸ hy) bs cs,
      label_sub G x a hy⟩
  have hi := card_le_card sub
  rw [card_erase_of_mem (label_sub G x b bs),H.three] at hi
  omega

theorem Row.different (R : Row G x T) (H : Tight G x) (ha : a ∈ T) (hb : b ∈ T)
    (ab : a ≠ b) : labels G x a ≠ labels G x b := by
  obtain ⟨c,hc,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < T.card by simp [ab,R.card])
  have ac : a ≠ c := fun e => miss (e ▸ mem_insert_self _ _)
  have bc : b ≠ c := fun e => miss (by rw [← e]; simp)
  obtain ⟨y,ay,cy⟩ := R.common H ha hc ac
  exact fun h => R.no_three H ha hb hc ab ac bc ay (h ▸ ay) cy

theorem Row.erase (R : Row G x T) (H : Tight G x) (ha : a ∈ T)
    (hy : y ∈ major G x) (miss : y ∉ labels G x a) :
    labels G x a = (major G x).erase y := by
  apply eq_of_subset_of_card_le
  · intro q hq
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hq),label_sub G x a hq⟩
  · rw [card_erase_of_mem hy,H.three,R.two H ha]

theorem Row.present (R : Row G x T) (H : Tight G x) (ha : a ∈ T) (hb : b ∈ T)
    (ab : a ≠ b) (hy : y ∈ major G x) : y ∈ labels G x a ∨ y ∈ labels G x b := by
  by_contra! h
  exact R.different H ha hb ab ((R.erase H ha hy h.1).trans (R.erase H hb hy h.2).symm)

theorem Row.partner (R : Row G x T) (H : Tight G x) (ha : a ∈ T) (hy : y ∈ major G x) :
    ∃ b ∈ T, a ≠ b ∧ y ∈ labels G x b := by
  obtain ⟨b,hb,c,hc,ab,ac,bc⟩ := R.others ha
  rcases R.present H hb hc bc hy with h|h
  · exact ⟨b,hb,ab,h⟩
  · exact ⟨c,hc,ac,h⟩

theorem Row.members (R : Row G x T) (H : Tight G x) (hy : y ∈ major G x) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ y ∈ labels G x a ∧ y ∈ labels G x b := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by rw [R.card]; decide)
  obtain ⟨a,ha,_,ay⟩ := R.partner H hu hy
  obtain ⟨b,hb,ab,by'⟩ := R.partner H ha hy
  exact ⟨a,ha,b,hb,ab,ay,by'⟩

theorem Row.two_anchor (R : Row G x T) (H : Tight G x) (ha : a ∈ T) :
    ∃ y ∈ labels G x a, m G x y = 2 := by
  by_contra! all
  have sub : labels G x a ⊆ extra G x := by
    intro y hy
    obtain ⟨sy,big⟩ := mem_filter.mp (label_sub G x a hy)
    have := all y hy
    exact mem_filter.mpr ⟨sy,.inr (by omega)⟩
  have le := (card_le_card sub).trans H.one
  rw [R.two H ha] at le
  omega

theorem Row.by_two (R : Row G x T) (H : Tight G x) (ha : a ∈ T)
    (ay : y ∈ labels G x a) (aq : q ∈ labels G x a) (ne : q ≠ y) :
    labels G x a = ({q,y} : Finset V) :=
  (eq_of_subset_of_card_le (insert_subset aq (singleton_subset_iff.mpr ay))
    (by rw [R.two H ha,card_eq_two.mpr ⟨q,y,ne,rfl⟩])).symm

theorem Row.unique (R : Row G x T) (H : Tight G x) (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b)
    (ay : y ∈ labels G x a) (by' : y ∈ labels G x b)
    (aq : q ∈ labels G x a) (ne : q ≠ y) : q ∉ labels G x b :=
  fun bq => R.different H ha hb ab ((R.by_two H ha ay aq ne).trans (R.by_two H hb by' bq ne).symm)

end Erdos151.Order67.G11.PureAnchor.Prism
