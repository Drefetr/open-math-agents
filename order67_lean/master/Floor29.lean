import order67_lean.master.FloorCycle

/-! Each four adjacent to a three also sees the unique five.
Consequently a four adjacent to one end of a path of threes keeps
all of its neighbours after deleting the other end and its neighbours. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P : Set67} {x y z u : V}

theorem low_no_five (h : Small F P) (hx : lows F P x) (e : F.adj x u) (hu : P u) :
    into F P u ≠ 5 := by
  intro d
  have f : link F (highs F P) x u := ⟨⟨hu,d⟩,e⟩
  have pos : 0 < into F (highs F P) x := contains _ _ f
  rw [(low_exact h hx).2.2] at pos
  omega

theorem low_four (h : Small F P) (hx : lows F P x) :
    ∃ u, P u ∧ F.adj x u ∧ into F P u = 4 := by
  apply Classical.byContradiction
  intro miss
  have l : into F P x ≤ into F (lows F P) x := by
    apply count_mono
    intro u p
    have d := local29 h p.1
    have a := low_no_five h hx p.2 p.1
    have b : into F P u ≠ 4 := fun t => miss ⟨u,p.1,p.2,t⟩
    exact ⟨⟨p.1,by omega⟩,p.2⟩
  have := hx.2
  have := (low_exact h hx).1
  omega

theorem four_adj (h : Small F P) (hx : lows F P x) (hu : P u)
    (e : F.adj x u) (d : into F P u = 4) :
    count (link F (lows F P) u) ≤ 1 ∧ ∃ v, highs F P v ∧ F.adj u v := by
  have f : link F (lows F P) u x := ⟨hx,F.symm e⟩
  have pos : 0 < into F (lows F P) u := contains _ _ f
  have one := has_five h
  have a := high_all h one hu (by omega)
  rw [d] at a
  have g := local_split h u
  have lim : into F (highs F P) u ≤ count (highs F P) := count_mono fun _ p => p.1
  have q : into F (lows F P) u ≤ 1 := by omega
  obtain ⟨v,p⟩ := member (P := link F (highs F P) u)
    (show 0 < into F (highs F P) u by omega)
  exact ⟨q,v,p.1,p.2⟩

theorem intact (h : Small F P) (hx : lows F P x) (hz : lows F P z) (ne : x ≠ z) (xz : ¬ F.adj x z)
    (hu : P u) (e : F.adj z u) (d : into F P u = 4) :
    far F P x u ∧ into F (far F P x) u = 4 := by
  obtain ⟨cnt,v,hv,uv⟩ := four_adj h hz hu e d
  have only {i} (l : lows F P i) (a : F.adj u i) : i = z :=
    unique cnt ⟨l,a⟩ ⟨hz,F.symm e⟩
  have f : far F P x u := ⟨hu,fun b => by have := hx.2; subst u; omega,
    fun a => ne (only hx (F.symm a))⟩
  have zero : into F (link F P x) u = 0 := by
    apply count_empty
    intro i p
    obtain ⟨⟨pi,xi⟩,ui⟩ := p
    rcases local29 h pi with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩
    · have := only ⟨pi,t⟩ ui
      subst i
      exact xz xi
    · obtain ⟨_,w,hw,iw⟩ := four_adj h hx pi xi t
      have vw := unique (high_small h) hv hw
      subst w
      exact h.triangleFree u i v ⟨ui,iw,F.symm uv⟩
    exact low_no_five h hx xi pi t
  exact ⟨f,by have := far_degree f; omega⟩

theorem order29 (h : Small F P) : False := by
  obtain ⟨x,y,z,hx,_,hz,xy,yz,ne⟩ := has_path h
  have xz : ¬ F.adj x z := fun a => h.triangleFree x y z ⟨xy,yz,F.symm a⟩
  have f : far F P x z := ⟨hz.1,Ne.symm ne,xz⟩
  obtain ⟨u,hu,e,d⟩ := low_four h hz
  obtain ⟨fu,du⟩ := intact h hx hz ne xz hu e d
  have pos : 0 < into F (link F P x) z := contains _ y
    ⟨⟨(h.onSet _ _ xy).2,xy⟩,F.symm yz⟩
  have a := far_degree f
  have b := far_two h hx f
  have dz := hz.2
  have deg : into F (far F P x) z = 2 := by omega
  let R := far F P x
  let S := link F R z
  have q : S u := ⟨fu,e⟩
  have ge : (count S : Int)*2 + (count (fun i => i = u) : Int)*2 ≤ mass F S R := by
    rw [←total_keep,←total_keep,←total_add]
    apply total_le
    intro i
    by_cases iu : i = u
    · subst i
      change into F R u = 4 at du
      simp [keep,q,du]
    by_cases si : S i
    · have := far_two h hx si.1
      simp only [keep,if_neg iu,if_pos si,R]
      omega
    simp [keep,iu,si]
  rw [count_singleton,show count S = 2 from deg] at ge
  have c := h.common _ hx.1 _ f
  rw [hx.2,deg,(low_exact h hx).2.1] at c
  change 10 + mass F S R + (41 : Int) ≤ 56 at c
  omega

end Erdos151.Order67.Master.Sparse
