import FifthTrial
import SixthProfile177

/-! Six distinct adaptive deletions. Count bare edges within the first five
    before using their residual budgets at vertex six. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.PriceCheck.Paired.Live.Second
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T P : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

namespace Trial
open Erdos151.PriceCheck.Paired.Live

def sextuple (t : Trial n) (x y u v g o : Fin n) :=
  t.quintuple x y u v g ∧ o ∈ t.pre ∧ o ≠ x ∧ o ≠ y ∧ o ≠ u ∧ o ≠ v ∧ o ≠ g ∧
    Sixth.compatible (t.row x) (t.state y) (t.state u) (t.state v) (t.state g) (t.state o) ∧
    ∀ i ∈ t.pre, i ≠ x → i ≠ y → i ≠ u → i ≠ v → i ≠ g → (t.state i).score ≤ (t.state o).score

private theorem initial_live (i : Fin n) :
    (cutRow G i).live = true ↔ i ∈ liveSet G univ := by
  rw [root_live,mem_activeSet]
  exact decide_eq_true_iff

private theorem at_root (i : Fin n) (h : i ∈ liveSet G univ) :
    extraAt G univ i = (cutRow G i).excess ∧
    into (bare G) univ i = (cutRow G i).b := by
  rw [CutRow.excess,if_pos ((initial_live i).mpr h),extraAt,root_live,into_card,into_card]
  exact ⟨rfl,rfl⟩

private theorem score_eq (C : ℕ) (P : Finset (Fin n)) (i : Fin n) :
    adaptiveScore C G P i = 2*((C:ℤ)-8) -
      (3*extraAt G P i + 2*into (bare G) P i) := by
  unfold adaptiveScore gapAt shortfall deficit extraAt
  ring

private theorem swap_bare (x y : Fin n) :
    incidence (bare G) x y = incidence (bare G) y x := by
  by_cases h : (bare G).Adj x y
  · simp [incidence,h,h.symm]
  · have hn : ¬(bare G).Adj y x := fun e => h e.symm
    simp [incidence,h,hn]

private theorem capacity6 (x y u v g o : Fin n) (hy : y ∈ liveSet G univ)
    (hu : u ∈ liveSet G univ) (hv : v ∈ liveSet G univ) (hg : g ∈ liveSet G univ) (ho : o ∈ liveSet G univ)
    (uy : u ≠ y) (vy : v ≠ y) (vu : v ≠ u) (gy : g ≠ y) (gu : g ≠ u) (gv : g ≠ v)
    (oy : o ≠ y) (ou : o ≠ u) (ov : o ≠ v) (og : o ≠ g) :
    incidence (bare G) o x ≤ min 1 ((cutRow G x).a - incidence (bare G) x y -
      incidence (bare G) x u - incidence (bare G) x v - incidence (bare G) x g) := by
  have eq : ((cutRow G x).a:ℤ) = into (bare G) (activeSet G) x := by rw [into_card]; rfl
  rw [eq,swap_bare,into,← sum_erase_add _ _ (mem_inter.mp (live_in_active hy)).2,
    ← sum_erase_add _ _ (mem_erase.mpr ⟨uy,(mem_inter.mp (live_in_active hu)).2⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨vu,mem_erase.mpr ⟨vy,(mem_inter.mp (live_in_active hv)).2⟩⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨gv,mem_erase.mpr ⟨gu,mem_erase.mpr
      ⟨gy,(mem_inter.mp (live_in_active hg)).2⟩⟩⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨og,mem_erase.mpr ⟨ov,mem_erase.mpr
      ⟨ou,mem_erase.mpr ⟨oy,(mem_inter.mp (live_in_active ho)).2⟩⟩⟩⟩)]
  have h : 0 ≤ ∑ j ∈ (((((activeSet G).erase y).erase u).erase v).erase g).erase o, incidence (bare G) x j :=
    sum_nonneg (fun i _ => by unfold incidence; split <;> decide)
  exact le_min (by unfold incidence; split <;> decide) (by omega)

set_option maxHeartbeats 2000000

private theorem sixth_bare (x y u v g o : Fin n) (hx : x ∈ liveSet G univ)
    (hy : y ∈ liveSet G univ) (hu : u ∈ liveSet G univ) (hv : v ∈ liveSet G univ)
    (hg : g ∈ liveSet G univ) (ho : o ∈ liveSet G univ)
    (yx : y ≠ x) (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) (vu : v ≠ u)
    (gx : g ≠ x) (gy : g ≠ y) (gu : g ≠ u) (gv : g ≠ v)
    (ox : o ≠ x) (oy : o ≠ y) (ou : o ≠ u) (ov : o ≠ v) (og : o ≠ g) :
    let z := cutRow G x
    let two : State := ⟨cutRow G y,extraAt G (univ.erase x) y,into (bare G) (univ.erase x) y⟩
    let three := (univ.erase x).erase y
    let third : State := ⟨cutRow G u,extraAt G three u,into (bare G) three u⟩
    let fourth : State := ⟨cutRow G v,extraAt G (three.erase u) v,into (bare G) (three.erase u) v⟩
    let five := (three.erase u).erase v
    let fifth : State := ⟨cutRow G g,extraAt G five g,into (bare G) five g⟩
    let six := five.erase g
    let sixth : State := ⟨cutRow G o,extraAt G six o,into (bare G) six o⟩
    ∃ i p q a b c : Fin 2, Sixth.contacts z two third fourth fifth sixth i.val p.val q.val a.val b.val c.val := by
  have h1 := capacity6 x y u v g o hy hu hv hg ho uy vy vu gy gu gv oy ou ov og
  have h2 := capacity6 y x u v g o hx hu hv hg ho ux vx vu gx gu gv ox ou ov og
  have h3 := capacity6 u x y v g o hx hy hv hg ho yx vx vy gx gy gv ox oy ov og
  have h4 := capacity6 v x y u g o hx hy hu hg ho yx ux uy gx gy gu ox oy ou og
  have h5 := capacity6 g x y u v o hx hy hu hv ho yx ux uy vx vy vu ox oy ou ov
  have bit (a b : Fin n) : ∃ i : Fin 2, (i.val:ℤ) = incidence (bare G) a b := by
    unfold incidence
    split
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  obtain ⟨i,ei⟩ := bit u x
  obtain ⟨p,ep⟩ := bit v x
  obtain ⟨q,eq⟩ := bit v y
  obtain ⟨a,ea⟩ := bit g x
  obtain ⟨b,eb⟩ := bit g y
  obtain ⟨c,ec⟩ := bit g u
  have loss (x i : Fin n) (P : Finset (Fin n)) (h : x ∈ P) :
      into (bare G) P i = into (bare G) (P.erase x) i + incidence (bare G) i x :=
    (sum_erase_add _ _ h).symm
  have pair := mem_erase.mpr ⟨yx,mem_univ y⟩
  have triple := mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,mem_univ u⟩⟩
  have quad := mem_erase.mpr ⟨vu,mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,mem_univ v⟩⟩⟩
  have quint := mem_erase.mpr ⟨gv,mem_erase.mpr ⟨gu,mem_erase.mpr ⟨gy,mem_erase.mpr ⟨gx,mem_univ g⟩⟩⟩⟩
  rw [swap_bare x y,swap_bare x u,swap_bare x v,swap_bare x g] at h1
  rw [swap_bare y u,swap_bare y v,swap_bare y g] at h2
  rw [swap_bare u v,swap_bare u g] at h3
  rw [swap_bare v g] at h4
  simp only [le_min_iff] at h1 h2 h3 h4 h5
  have bits (a b : Fin n) : 0 ≤ incidence (bare G) a b ∧ incidence (bare G) a b ≤ 1 := by
    unfold incidence
    split <;> decide
  have e1 := bits y x
  have e2 := bits u y
  have e3 := bits v u
  have e4 := bits g v
  have n1 := (bits o x).1
  have n2 := (bits o y).1
  have n3 := (bits o u).1
  have n4 := (bits o v).1
  have n5 := (bits o g).1
  dsimp only
  refine ⟨i,p,q,a,b,c,?_⟩
  simp only [Sixth.contacts,← (at_root y hy).2,← (at_root u hu).2,
    ← (at_root v hv).2,← (at_root g hg).2,← (at_root o ho).2,loss x y _ (mem_univ _),
    loss x u _ (mem_univ _),loss y u _ pair,loss x v _ (mem_univ _),loss y v _ pair,
    loss u v _ triple,loss x g _ (mem_univ _),loss y g _ pair,loss u g _ triple,loss v g _ quad,
    loss x o _ (mem_univ _),loss y o _ pair,loss u o _ triple,loss v o _ quad,loss g o _ quint,
    ei,ep,eq,ea,eb,ec]
  simp only [add_min,min_add,le_min_iff]
  omega

theorem sextuple_record (s : Series C q β G T z D univ k p) (six : 6 ≤ k)
    (d : Bool → Fin n → ℕ) : ∃ x y u v g o, (record G T z D d).sextuple x y u v g o := by
  obtain ⟨x,_,_,px,lx,ex,least,_,s₂⟩ := next_record s (by omega) d
  obtain ⟨y,_,my,py,ly,ey,_,top₂,s₃⟩ := next_record s₂ (by omega) d
  obtain ⟨u,_,mu,pu,lu,eu,_,top₃,s₄⟩ := next_record s₃ (by omega) d
  obtain ⟨v,_,mv,pv,lv,ev,_,top₄,s₅⟩ := next_record s₄ (by omega) d
  obtain ⟨g,_,mg,pg,lg,eg,_,top₅,s₆⟩ := next_record s₅ (by omega) d
  obtain ⟨o,_,mo,po,lo,eo,_,top₆,_⟩ := next_record s₆ (by omega) d
  simp only [mem_erase,mem_univ,and_true] at my mu mv mg mo
  obtain ⟨uy,ux⟩ := mu
  obtain ⟨vu,vy,vx⟩ := mv
  obtain ⟨gv,gu,gy,gx⟩ := mg
  obtain ⟨og,ov,ou,oy,ox⟩ := mo
  have start (i) (hi : i ∈ liveSet G univ) : initial (cutRow G i) ≤ initial (cutRow G x) := by
    have h := least i hi
    rw [score_eq,score_eq,(at_root x lx).1,(at_root x lx).2,
      (at_root i hi).1,(at_root i hi).2] at h
    unfold initial
    omega
  have bare := prefix_bare x y u v g lx ly lu lv lg my ux uy vx vy vu gx gy gu gv
  obtain ⟨a,b,c,h4,h5⟩ := bare
  refine ⟨x,y,u,v,g,o,⟨⟨⟨⟨px,py,my,?_,?_,fun i h => start i ((initial_live i).mp h),
    ⟨?_,?_,?_⟩,?_⟩,pu,ux,uy,⟨?_,?_⟩,?_⟩,pv,vx,vy,vu,⟨?_,?_⟩,?_⟩,pg,gx,gy,gu,gv,⟨?_,?_⟩,?_⟩,po,ox,oy,ou,ov,og,⟨?_,?_⟩,?_⟩
  · simp only [record,ex]; exact (at_root x lx).1
  · simp only [record,ex]; exact (at_root x lx).2
  · simp only [record,state,ey]; exact a
  · simp only [record,state,ey]; exact b
  · have h := (least y ly).trans (score_mono (erase_subset x univ) C G y)
    rw [score_eq,score_eq,(at_root x lx).1,(at_root x lx).2] at h
    simp only [record,state,State.score,initial,ey]
    omega
  · exact fun i hi nx => top₂ i hi (by simp [nx])
  · exact top₂ u pu (by simp [ux])
  · simp only [record,state,ey,eu]; exact c
  · exact fun i hi nx ny => top₃ i hi (by simp [nx,ny])
  · exact top₃ v pv (by simp [vx,vy])
  · simp only [record,state,ey,eu,ev]; exact h4
  · exact fun i hi nx ny nu => top₄ i hi (by simp [nx,ny,nu])
  · exact top₄ g pg (by simp [gx,gy,gu])
  · simp only [record,state,ey,eu,ev,eg]; exact h5
  · exact fun i hi nx ny nu nv => top₅ i hi (by simp [nx,ny,nu,nv])
  · exact top₅ o po (by simp [ox,oy,ou,ov])
  · simp only [record,state,ey,eu,ev,eg,eo]
    exact sixth_bare x y u v g o lx ly lu lv lg lo my ux uy vx vy vu gx gy gu gv ox oy ou ov og
  · exact fun i hi nx ny nu nv ng => top₆ i hi (by simp [nx,ny,nu,nv,ng])

#print axioms sextuple_record
end Trial
end
end Erdos151.Adaptive
