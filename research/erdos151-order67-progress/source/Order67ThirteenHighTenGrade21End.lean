import Order67ThirteenHighTenNineBlockedTriple
import Order67ThirteenHighTenGrade23Profile
import Order67ThirteenHighTenTriggerPoint
import Order67ThirteenHighTenExteriorActualMissTerra

/-! A selected neighbour of the seven sees two pivot neighbours and the omitted high. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint EightExterior
open ManyHigh (bareRow)
open ElevenSlack (excess)
open scoped Classical

theorem star_end {G : Graph} {H P K T : Finset (Fin 67)} {x w u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H)
    (hP : P=H.filter (Bare G x)) (pi : G.IsIndepSet P)
    (out : P⊆univ \ T) (cov : H \ P=insert w K) (kt : K⊆T) (hx : x∈K)
    (up : u∈P) (gu : bareDegree G u=7) (du : bareContacts G H u=2)
    (sub : bareRow G u∩H⊆T) (kdef : K=T∩H)
    (keep : 6≤bareContacts G T u) (eq : ElevenSlack.excess G T=4)
    (star : ∀ v∈K.erase x, bareDegree G v=9 ∧ bareContacts G P v=2 ∧ bareContacts G H v=3 ∧ Bare G v w)
    (top : ∀ b∈P,bareContacts G H b=2 → bareDegree G b≤8) : False := by
  have px (v) (hv : v∈P) : Bare G x v := (mem_filter.mp (hP ▸ hv : v∈H.filter (Bare G x))).2
  have ph : P⊆H := by rw [hP]; exact filter_subset _ _
  have wm : w∈H \ P := by rw [cov]; simp
  obtain ⟨wh,wp⟩ := mem_sdiff.mp wm
  have block (y) (yh : y∈H) (yw : y≠w) (no : ¬Bare G w y) : y=x ∨ Bare G x y := by
    by_cases yp : y∈P
    · exact Or.inr (px y yp)
    have h := mem_sdiff.mpr ⟨yh,yp⟩
    rw [cov,mem_insert] at h
    by_contra! h'
    exact no (bare_symm (star y (mem_erase.mpr ⟨h'.1,h.resolve_left yw⟩)).2.2.2)
  have xu := px u up
  have pos : 0<((H.filter (Bare G u)).erase x).card := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨xh,bare_symm xu⟩)]
    unfold bareContacts at du
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨zx,zm⟩ := mem_erase.mp hz
  obtain ⟨zh,uz⟩ := mem_filter.mp zm
  have zt := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z,uz⟩,zh⟩)
  have zk : z∈K := by rw [kdef]; exact mem_inter.mpr ⟨zt,zh⟩
  obtain ⟨gz,pz,dz,zw⟩ := star z (mem_erase.mpr ⟨zx,zk⟩)
  have pos : 0<((P.filter (Bare G z)).erase u).card := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨up,bare_symm uz⟩)]
    unfold bareContacts at pz
    omega
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨bu,bm⟩ := mem_erase.mp hb
  obtain ⟨bp,zb⟩ := mem_filter.mp bm
  have no : ¬Bare G b w := fun h => h.2 ⟨z,zb.1,zw.1⟩
  have low : 2≤bareContacts G H b := by
    have s : ({x,z} : Finset (Fin 67))⊆H.filter (Bare G b) :=
      insert_subset (mem_filter.mpr ⟨xh,bare_symm (px b bp)⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨zh,bare_symm zb⟩))
    have := card_le_card s
    rw [card_insert_of_notMem (by simp [zx.symm]),card_singleton] at this
    exact this
  have high := eight_exterior_row_actual_miss pi bp kt cov
  rw [if_neg no] at high
  have pair : ({b,u} : Finset (Fin 67))⊆univ \ T :=
    insert_subset (out bp) (singleton_subset_iff.mpr (out up))
  have r := sum_le_sum_of_subset (f:=fun y => bareContacts G T y-2) pair
  rw [sum_insert (by simp [bu]),sum_singleton] at r
  unfold ElevenSlack.excess at eq
  have db : bareContacts G H b=2 := by omega
  exact nine_blocked_triple c hH ha cut zh gz dz (ph up) (ph bp) gu (top b bp db)
    (bare_symm uz) zb bu.symm du.ge db.ge wh zw (fun h => wp (h.symm ▸ up)) (fun h => wp (h.symm ▸ bp))
    xu zx.symm block

#print axioms star_end
end Erdos151.Order67.TenSlack
