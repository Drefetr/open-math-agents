import FourthTrial
import FifthProfile177

/-! The first five distinct preliminary vertices of the adaptive series.
    Account for the six possible bare edges in the earlier quadruple
    before using its remaining bare degrees for the fifth vertex. -/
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

def quintuple (t : Trial n) (x y u v g : Fin n) :=
  t.quadruple x y u v ∧ g ∈ t.pre ∧ g ≠ x ∧ g ≠ y ∧ g ≠ u ∧ g ≠ v ∧
    Fifth.compatible (t.row x) (t.state y) (t.state u) (t.state v) (t.state g) ∧
    ∀ i ∈ t.pre, i ≠ x → i ≠ y → i ≠ u → i ≠ v → (t.state i).score ≤ (t.state g).score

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

/-- Extract the next preliminary vertex at any stage. Its recorded score
    bounds every still available preliminary record, even across ties. -/
theorem next_record (s : Series C q β G T z D P k p) (pos : 0 < k)
    (d : Bool → Fin n → ℕ) :
    let t := record G T z D d
    ∃ x p', x ∈ P ∧ x ∈ t.pre ∧ x ∈ liveSet G univ ∧ D x = P ∧
      (∀ i ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P i) ∧
      (∀ i ∈ t.pre, i ∈ P → (t.state i).score ≤ (t.state x).score) ∧
      Series C q β G T z D (P.erase x) (k-1) p' := by
  cases s with
  | stop => omega
  | @step _ _ x _ hx least eq next =>
    refine ⟨x,_,hx.mem,mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_erase.mp (next.last.1 h)).1 rfl⟩,
      liveSet_subset (subset_univ _) (mem_filter.mpr ⟨hx.mem,hx⟩),eq,least,?_,next⟩
    intro i hi mem
    by_cases ne : i = x
    · exact ne ▸ le_rfl
    have later : i ∈ P.erase x \ T :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem⟩,(mem_sdiff.mp hi).2⟩
    have sub := (next.pre_subset later).trans (erase_subset ..)
    have live := (next.pre later).2.1
    have h := (least i (liveSet_subset sub (mem_filter.mpr ⟨live.mem,live⟩))).trans
      (score_mono sub C G i)
    rw [score_eq,score_eq] at h
    simp only [record,state,State.score,eq]
    omega

private theorem capacity5 (x y u v g : Fin n) (hy : y ∈ liveSet G univ)
    (hu : u ∈ liveSet G univ) (hv : v ∈ liveSet G univ) (hg : g ∈ liveSet G univ)
    (uy : u ≠ y) (vy : v ≠ y) (vu : v ≠ u) (gy : g ≠ y) (gu : g ≠ u) (gv : g ≠ v) :
    incidence (bare G) g x ≤ min 1 ((cutRow G x).a - incidence (bare G) x y -
      incidence (bare G) x u - incidence (bare G) x v) := by
  have eq : ((cutRow G x).a:ℤ) = into (bare G) (activeSet G) x := by rw [into_card]; rfl
  rw [eq,swap_bare,into,← sum_erase_add _ _ (mem_inter.mp (live_in_active hy)).2,
    ← sum_erase_add _ _ (mem_erase.mpr ⟨uy,(mem_inter.mp (live_in_active hu)).2⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨vu,mem_erase.mpr ⟨vy,(mem_inter.mp (live_in_active hv)).2⟩⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨gv,mem_erase.mpr ⟨gu,mem_erase.mpr
      ⟨gy,(mem_inter.mp (live_in_active hg)).2⟩⟩⟩)]
  have h : 0 ≤ ∑ j ∈ ((((activeSet G).erase y).erase u).erase v).erase g, incidence (bare G) x j :=
    sum_nonneg (fun i _ => by unfold incidence; split <;> decide)
  exact le_min (by unfold incidence; split <;> decide) (by omega)

set_option maxHeartbeats 2000000

private theorem prefix_bare (x y u v g : Fin n) (hx : x ∈ liveSet G univ)
    (hy : y ∈ liveSet G univ) (hu : u ∈ liveSet G univ) (hv : v ∈ liveSet G univ)
    (hg : g ∈ liveSet G univ)
    (yx : y ≠ x) (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) (vu : v ≠ u)
    (gx : g ≠ x) (gy : g ≠ y) (gu : g ≠ u) (gv : g ≠ v) :
    let z := cutRow G x
    let two : State := ⟨cutRow G y,extraAt G (univ.erase x) y,into (bare G) (univ.erase x) y⟩
    let three := (univ.erase x).erase y
    let third : State := ⟨cutRow G u,extraAt G three u,into (bare G) three u⟩
    let fourth : State := ⟨cutRow G v,extraAt G (three.erase u) v,into (bare G) (three.erase u) v⟩
    let five := (three.erase u).erase v
    let fifth : State := ⟨cutRow G g,extraAt G five g,into (bare G) five g⟩
    two.x.b ≤ two.B + 1 ∧ two.x.b ≤ two.B + z.a ∧
    (third.x.b:ℤ) ≤ third.B + min 1 ((z.a:ℤ)-((two.x.b:ℤ)-two.B)) +
        min 1 ((two.x.a:ℤ)-((two.x.b:ℤ)-two.B)) ∧
    (Fourth.contact z two third fourth 0 ∨ Fourth.contact z two third fourth 1) ∧
    ∃ i p q : Fin 2, Fifth.contacts z two third fourth fifth i.val p.val q.val := by
  have h1 := capacity5 x y u v g hy hu hv hg uy vy vu gy gu gv
  have h2 := capacity5 y x u v g hx hu hv hg ux vx vu gx gu gv
  have h3 := capacity5 u x y v g hx hy hv hg yx vx vy gx gy gv
  have h4 := capacity5 v x y u g hx hy hu hg yx ux uy gx gy gu
  have bit (a b : Fin n) : ∃ i : Fin 2, (i.val:ℤ) = incidence (bare G) a b := by
    unfold incidence
    split
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  obtain ⟨i,ei⟩ := bit u x
  obtain ⟨p,ep⟩ := bit v x
  obtain ⟨q,eq⟩ := bit v y
  have loss (x i : Fin n) (P : Finset (Fin n)) (h : x ∈ P) :
      into (bare G) P i = into (bare G) (P.erase x) i + incidence (bare G) i x :=
    (sum_erase_add _ _ h).symm
  have pair := mem_erase.mpr ⟨yx,mem_univ y⟩
  have triple := mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,mem_univ u⟩⟩
  have quad := mem_erase.mpr ⟨vu,mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,mem_univ v⟩⟩⟩
  rw [swap_bare x y,swap_bare x u,swap_bare x v] at h1
  rw [swap_bare y u,swap_bare y v] at h2
  rw [swap_bare u v] at h3
  simp only [le_min_iff] at h1 h2 h3 h4
  have bits (a b : Fin n) : 0 ≤ incidence (bare G) a b ∧ incidence (bare G) a b ≤ 1 := by
    unfold incidence
    split <;> decide
  have e1 := bits y x
  have e2 := bits u y
  have e3 := bits v u
  have n1 := (bits g x).1
  have n2 := (bits g y).1
  have n3 := (bits g u).1
  have n4 := (bits g v).1
  dsimp only
  refine ⟨?_,?_,?_,?_,i,p,q,?_⟩
  all_goals
    simp only [Fourth.contact,Fifth.contacts,← (at_root y hy).2,← (at_root u hu).2,
      ← (at_root v hv).2,← (at_root g hg).2,loss x y _ (mem_univ _),
      loss x u _ (mem_univ _),loss y u _ pair,loss x v _ (mem_univ _),loss y v _ pair,
      loss u v _ triple,loss x g _ (mem_univ _),loss y g _ pair,loss u g _ triple,loss v g _ quad]
    try simp only [add_min,min_add,le_min_iff]
    omega

theorem quintuple_record (s : Series C q β G T z D univ k p) (five : 5 ≤ k)
    (d : Bool → Fin n → ℕ) : ∃ x y u v g, (record G T z D d).quintuple x y u v g := by
  obtain ⟨x,_,_,px,lx,ex,least,_,s₂⟩ := next_record s (by omega) d
  obtain ⟨y,_,my,py,ly,ey,_,top₂,s₃⟩ := next_record s₂ (by omega) d
  obtain ⟨u,_,mu,pu,lu,eu,_,top₃,s₄⟩ := next_record s₃ (by omega) d
  obtain ⟨v,_,mv,pv,lv,ev,_,top₄,s₅⟩ := next_record s₄ (by omega) d
  obtain ⟨g,_,mg,pg,lg,eg,_,top₅,_⟩ := next_record s₅ (by omega) d
  simp only [mem_erase,mem_univ,and_true] at my mu mv mg
  obtain ⟨uy,ux⟩ := mu
  obtain ⟨vu,vy,vx⟩ := mv
  obtain ⟨gv,gu,gy,gx⟩ := mg
  have start (i) (hi : i ∈ liveSet G univ) : initial (cutRow G i) ≤ initial (cutRow G x) := by
    have h := least i hi
    rw [score_eq,score_eq,(at_root x lx).1,(at_root x lx).2,
      (at_root i hi).1,(at_root i hi).2] at h
    unfold initial
    omega
  have bare := prefix_bare x y u v g lx ly lu lv lg my ux uy vx vy vu gx gy gu gv
  obtain ⟨a,b,c,h4,h5⟩ := bare
  refine ⟨x,y,u,v,g,⟨⟨⟨px,py,my,?_,?_,fun i h => start i ((initial_live i).mp h),
    ⟨?_,?_,?_⟩,?_⟩,pu,ux,uy,⟨?_,?_⟩,?_⟩,pv,vx,vy,vu,⟨?_,?_⟩,?_⟩,pg,gx,gy,gu,gv,⟨?_,?_⟩,?_⟩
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

#print axioms next_record
#print axioms quintuple_record
end Trial
end
end Erdos151.Adaptive
