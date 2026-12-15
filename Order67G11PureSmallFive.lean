import Order67G11PureSmallWeight

/-! Two exceptional anchors would use all the available defect.
Every remaining full group would then need five distinct protectors. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

namespace Small
variable {G : SimpleGraph V} {x y a z : V}

theorem five_neighbors (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ S G x)
    (all : J G x y = Z G x) (low : m G x y ≤ 2)
    (five : (Z G x).card = 5) (hz : z ∈ Z G x) : 2 ≤ rZ G x z := by
  let R := (Z G x).erase z \ (Z G x).filter (G.Adj z)
  have sub : R ⊆ Z G x := sdiff_subset.trans (erase_subset _ _)
  have le : R.card ≤ 2 := by
    by_contra! many
    have inside : R ⊆ J G x y := all.symm ▸ sub
    have free : TriangleFree G R := fun a ha b hb c hc =>
      free_J G x y h4 a (inside ha) b (inside hb) c (inside hc)
    obtain ⟨b,hb,c,hc,ne,no⟩ := nonedge free many
    have mem : ({z,b,c} : Finset V) ⊆ J G x y := by
      rw [all]
      exact insert_subset hz (insert_subset (sub hb) (singleton_subset_iff.mpr (sub hc)))
    have zb := (mem_erase.mp (mem_sdiff.mp hb).1).1.symm
    have zc := (mem_erase.mp (mem_sdiff.mp hc).1).1.symm
    have sz : m G x y + 1 ≤ ({z,b,c} : Finset V).card := by
      simp [zb,zc,ne]
      omega
    obtain ⟨_,_,u,hu,v,hv,e,_⟩ := support_J h4 pure cap hy mem sz
    have miss {p} (hp : p ∈ R) (zp : G.Adj z p) : False :=
      (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sub hp,zp⟩)
    rcases mem_insert.mp hu with rfl|hu'
    · rcases mem_insert.mp hv with rfl|hv
      · exact e.ne rfl
      rcases mem_insert.mp hv with rfl|hv
      · exact miss hb e
      exact miss ((mem_singleton.mp hv).symm ▸ hc) e
    rcases mem_insert.mp hv with rfl|hv
    · rcases mem_insert.mp hu' with rfl|hu2
      · exact miss hb e.symm
      exact miss ((mem_singleton.mp hu2).symm ▸ hc) e.symm
    exact pair_independent no hu' hv e.ne e
  have bound := le_card_sdiff ((Z G x).filter (G.Adj z)) ((Z G x).erase z)
  unfold rZ
  rw [card_erase_of_mem hz,five] at bound
  unfold R at le
  omega

theorem uncovered (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (five : (Z G x).card = 5) (hy : y ∈ S G x) (ha : a ∈ S G x) (ne : a ≠ y)
    (jy : J G x y = Z G x) (ja : J G x a = Z G x) (low : m G x y = 2)
    (f : 9 ≤ (full G x).card) : False := by
  let D : Finset V := {a,y}
  have size : D.card = 2 := card_eq_two.mpr ⟨a,y,ne,rfl⟩
  have row (z) (hz : z ∈ Z G x) : 13 ≤ loadZ G x z ∧ A G x z = D := by
    have n := five_neighbors h4 pure cap hy jy low.le five hz
    have sub : D ⊆ A G x z := insert_subset (mem_A ha (ja.symm ▸ hz))
      (singleton_subset_iff.mpr (mem_A hy (jy.symm ▸ hz)))
    have q := card_le_card sub
    have high := capacity h4 pure cap hz
    unfold loadZ at *
    exact ⟨by omega,eq_of_subset_of_card_le sub (by omega) |>.symm⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (full G x).card by omega)
  have chooseP (z) (hz : z ∈ Z G x) : ∃ p ∈ P G x b, G.Adj z p := by
    obtain ⟨p,hp,zp,_⟩ := protect pure cap hz hb
    exact ⟨p,hp,zp⟩
  choose! p hit adj using chooseP
  have inj : Set.InjOn p ↑(Z G x) := by
    intro u hu v hv eq
    by_contra ne'
    have vp : G.Adj v (p u) := eq.symm ▸ adj v hv
    have clash := shared_contact h4 pure cap d hu hv ne' hb
      (row u hu).1 (row v hv).1 (hit u hu) (adj u hu) vp
    exact clash.2 (by rw [(row u hu).2,(row v hv).2])
  have q := card_le_card_of_injOn p hit inj
  rw [full_size pure cap hb,r,d,five] at q
  omega

theorem sum_without (hy : y ∈ S G x) (ha : a ∈ S G x)
    (ne : a ≠ y) (low : m G x y + m G x a = ∑ u ∈ S G x, m G x u) :
    (S G x).card ≤ (full G x).card + 2 := by
  let R := ((S G x).erase y).erase a
  have ah := mem_erase.mpr ⟨ne,ha⟩
  rw [← add_sum_erase _ _ hy,← add_sum_erase _ _ ah] at low
  have sub : R ⊆ full G x := by
    intro u hu
    have step := single_le_sum (f := m G x) (s := R) (fun _ _ => Nat.zero_le _) hu
    unfold R at step
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hu),by omega⟩
  have q := card_le_card sub
  unfold R at q
  rw [card_erase_of_mem ah,card_erase_of_mem hy] at q
  omega

end Small
open Erdos151.Order67.G11.PureAnchor.Small

theorem small_defect_five {G : SimpleGraph V} {x : V}
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (small : (Z G x).card ≤ 5) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 5 := by
  by_contra! bad
  have := full_plus_defect G x
  have all := cost_sum (G:=G) (x:=x)
    (fun z hz => A_nonempty spare pure cap (by omega) (by omega) hz)
  have first : ∃ y ∈ S G x, 2*m G x y < cost G x y := by
    by_contra! no
    have high := sum_le_sum no
    rw [← mul_sum] at high
    omega
  obtain ⟨y,hy,err⟩ := first
  obtain ⟨five,my,jy,cy⟩ := exceptional h4 pure cap small hy err
  have second : ∃ a ∈ (S G x).erase y, 2*m G x a < cost G x a := by
    by_contra! no
    have high := sum_le_sum no
    rw [← mul_sum] at high
    rw [← add_sum_erase _ _ hy] at all bad
    omega
  obtain ⟨a,ah,err'⟩ := second
  obtain ⟨ne,ha⟩ := mem_erase.mp ah
  obtain ⟨_,ma,ja,_⟩ := exceptional h4 pure cap small ha err'
  have eq : m G x y + m G x a = ∑ u ∈ S G x, m G x u := by
    rw [← add_sum_erase _ _ hy,← add_sum_erase _ _ ah] at bad ⊢
    omega
  have q := sum_without hy ha ne eq
  rw [card_S] at q
  exact uncovered h4 pure cap d five hy ha ne jy ja my (by omega)

#print axioms small_defect_five
end Erdos151.Order67.G11.PureAnchor
