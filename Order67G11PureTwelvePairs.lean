import Order67G11PureAnchorSupport

/-! Every pair of uncovered vertices at a pure degree-twelve root is
adjacent. A pair that is not bare consumes at least two units of defect
among the anchors supporting it. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x y a b : Fin 67}

private theorem pair_members {T : Finset (Fin 67)}
    (h : ∃ u ∈ ({a,b} : Finset (Fin 67)), ∃ v ∈ ({a,b} : Finset (Fin 67)),
      G.Adj u v ∧ u ∈ T ∧ v ∈ T) : G.Adj a b ∧ a ∈ T ∧ b ∈ T := by
  obtain ⟨u,hu,v,hv,uv,left,right⟩ := h
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (uv.ne rfl).elim
  · exact ⟨uv,left,right⟩
  · exact ⟨uv.symm,right,left⟩
  · exact (uv.ne rfl).elim

theorem twelve_pair_support (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 12)
    (ha : a ∈ Z G x) (hb : b ∈ Z G x) (ne : a ≠ b) (marked : ¬ Bare G a b) :
    G.Adj a b ∧ ∃ y ∈ S G x, a ∈ J G x y ∧ b ∈ J G x y := by
  let T : Finset (Fin 67) := {a,b}
  have num : T.card = 2 := card_eq_two.mpr ⟨a,b,ne,rfl⟩
  have sub : T ⊆ Z G x := insert_subset ha (singleton_subset_iff.mpr hb)
  have free : TriangleFree G T := by
    rintro u hu v hv w hw ⟨uv,uw,vw⟩
    have := two_lt_card_iff.mpr ⟨u,v,w,hu,hv,hw,uv.ne,uw.ne,vw.ne⟩
    omega
  have no : ∀ u ∈ T, ∀ v ∈ T, ¬ Bare G u v := by
    rintro u hu v hv ⟨uv,n⟩
    simp only [T,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact uv.ne rfl
    · exact marked ⟨uv,n⟩
    · exact marked ⟨uv.symm,fun ⟨w,p,q⟩ => n ⟨w,q,p⟩⟩
    · exact uv.ne rfl
  obtain ⟨y,hy,pair⟩ := support_Z pure cap sub (by rw [r,d,num]) free no
  obtain ⟨adj,ay,by'⟩ := pair_members pair
  exact ⟨adj,y,hy,ay,by'⟩

theorem twelve_adj (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 12)
    (ha : a ∈ Z G x) (hb : b ∈ Z G x) (ne : a ≠ b) : G.Adj a b := by
  by_cases h : Bare G a b
  · exact h.1
  exact (twelve_pair_support pure cap d ha hb ne h).1

private theorem sum_two {f : Fin 67 → Nat} {T : Finset (Fin 67)}
    (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) : f a + f b ≤ ∑ i ∈ T, f i := by
  have h := single_le_sum (f:=f) (s:=T.erase a) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne.symm,hb⟩)
  rw [← add_sum_erase T f ha]
  exact Nat.add_le_add_left h _

private noncomputable def pair_cost (G : SimpleGraph (Fin 67)) (x a b y : Fin 67) : Nat :=
  if a ∈ J G x y ∧ b ∈ J G x y then m G x y else 0

private theorem cost_le {y : Fin 67} :
    pair_cost G x a b y ≤ m G x y := by unfold pair_cost; split <;> omega

theorem defect_of_member (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ S G x) (ha : a ∈ J G x y) :
    1 ≤ m G x y := by
  by_contra! small
  have sub : ({a} : Finset (Fin 67)) ⊆ J G x y := singleton_subset_iff.mpr ha
  obtain ⟨_,_,u,hu,v,hv,adj,_⟩ := support_J h4 pure cap hy sub (by rw [card_singleton]; omega)
  exact adj.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)

private theorem pair_cost_two (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (ne : a ≠ b)
    (hy : y ∈ S G x) (ha : a ∈ J G x y) (hb : b ∈ J G x y) :
    2 ≤ ∑ i ∈ S G x, pair_cost G x a b i := by
  have pos := defect_of_member h4 pure cap hy ha
  have eq : pair_cost G x a b y = m G x y := if_pos ⟨ha,hb⟩
  by_cases full : 2 ≤ m G x y
  · rw [← eq] at full
    exact full.trans (single_le_sum (fun _ _ => Nat.zero_le _) hy)
  have sub : ({a,b} : Finset (Fin 67)) ⊆ J G x y := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨z,hz,pair⟩ := support_J h4 pure cap hy sub
    (by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩]; omega)
  obtain ⟨_,az,bz⟩ := pair_members pair
  obtain ⟨diff,member⟩ := mem_erase.mp hz
  have eq' : pair_cost G x a b z = m G x z := if_pos ⟨az,bz⟩
  have := defect_of_member h4 pure cap member az
  apply le_trans _ (sum_two (f:=pair_cost G x a b) member hy diff)
  omega

theorem two_supported (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (ne : a ≠ b)
    (ha : ∃ y ∈ S G x, a ∈ J G x y) (hb : ∃ y ∈ S G x, b ∈ J G x y) :
    2 ≤ ∑ y ∈ S G x, m G x y := by
  obtain ⟨y,hy,ay⟩ := ha
  obtain ⟨z,hz,bz⟩ := hb
  by_cases eq : y = z
  · subst z
    exact (pair_cost_two h4 pure cap ne hy ay bz).trans (sum_le_sum fun _ _ => cost_le)
  have := defect_of_member h4 pure cap hy ay
  have := defect_of_member h4 pure cap hz bz
  exact le_trans (by omega) (sum_two (f:=m G x) hy hz eq)

theorem twelve_three (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 12) (size : (Z G x).card = 3) :
    6 ≤ ∑ y ∈ S G x, m G x y := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < (Z G x).card by omega)
  have e := twelve_adj pure cap d ha hb ab
  have f := twelve_adj pure cap d ha hc ac
  have g := twelve_adj pure cap d hb hc bc
  have cost {p q w} (hp : p ∈ Z G x) (hq : q ∈ Z G x) (pq : p ≠ q)
      (wp : G.Adj w p) (wq : G.Adj w q) : 2 ≤ ∑ y ∈ S G x, pair_cost G x p q y := by
    obtain ⟨i,hi,pi,qi⟩ :=
      (twelve_pair_support pure cap d hp hq pq (fun h => h.2 ⟨w,wp,wq⟩)).2
    exact pair_cost_two h4 pure cap pq hi pi qi
  have bound (i) :
      pair_cost G x a b i + pair_cost G x a c i + pair_cost G x b c i ≤ m G x i := by
    have no (aa : a ∈ J G x i) (bb : b ∈ J G x i) (cc : c ∈ J G x i) :=
      free_J G x i h4 a aa b bb c cc ⟨e,f,g⟩
    unfold pair_cost
    by_cases aa : a ∈ J G x i
    · by_cases bb : b ∈ J G x i
      · have nc : c ∉ J G x i := no aa bb
        simp [aa,bb,nc]
      · simp [aa,bb]; split <;> omega
    · simp [aa]; split <;> omega
  have all := sum_le_sum (s:=S G x) fun i _ => bound i
  rw [sum_add_distrib,sum_add_distrib] at all
  have := cost ha hb ab f.symm g.symm
  have := cost ha hc ac e.symm g
  have := cost hb hc bc e f
  omega

#print axioms two_supported
#print axioms twelve_three
end Erdos151.Order67.G11.PureAnchor
