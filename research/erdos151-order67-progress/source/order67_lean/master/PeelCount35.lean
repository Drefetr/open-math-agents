import order67_lean.master.PeelLinks35

/-! The defect can be turned at each endpoint on at most six
positions, so four distinct positions are exterior in this case.
On seven positions the exceptional edge already gives two. -/
namespace Erdos151.Order67.Master.Peel
open Reduction Exterior41 Selection32
open scoped Classical

variable {G : Host} {S T : Set67} {v : V}

private theorem small_links {L : Set67}
    (tf : WitnessCore.TriangleFreeOn G L)
    (nb : ¬ Link.Bip G L)
    (outside : ∀ {p i j}, Link.Defect G L p i j → ¬ S i ∧ ¬ S j)
    (small : count L ≤ 7) :
    9 ≤ count L + count (fun i => ¬ S i ∧ L i) := by
  let O : Set67 := fun i => ¬ S i ∧ L i
  by_cases six : count L ≤ 6
  · obtain ⟨p,i,j,d,_,a,b⟩ := Link.compressed tf six nb
    obtain ⟨x,dx⟩ := d.turn nb a
    obtain ⟨y,dy⟩ := d.symm.turn nb b
    have xi : x ≠ i := fun eq => G.loopless _ (eq ▸ dx.edge)
    have yj : y ≠ j := fun eq => G.loopless _ (eq ▸ dy.edge)
    have xp : p x = false := by simpa [Link.move,xi] using dx.pj'
    have yp : p y = false := by simpa [Link.move,yj] using dy.pj'
    have xy : x ≠ y := by
      intro eq
      subst y
      exact tf i j x d.left d.right dx.right ⟨d.edge,dy.edge,G.symm dx.edge⟩
    have first : 2 ≤ count (fun u => O u ∧ p u = true) :=
      two_vertices (y := i) (z := j) ⟨⟨(outside d).1,d.left⟩,d.pi'⟩
        ⟨⟨(outside d).2,d.right⟩,d.pj'⟩ (fun eq => G.loopless _ (eq ▸ d.edge))
    have second : 2 ≤ count (fun u => O u ∧ p u = false) :=
      two_vertices (y := x) (z := y) ⟨⟨(outside dx).2,dx.right⟩,xp⟩
        ⟨⟨(outside dy).2,dy.right⟩,yp⟩ xy
    have both : count (fun u => O u ∧ p u = true) + count (fun u => O u ∧ p u = false) ≤
        count O := count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
          (fun _ h k => Bool.noConfusion (h.2.symm.trans k.2))
    have := d.three tf nb
    have := d.two tf nb
    have := Link.partition L p
    change 9 ≤ count L + count O
    omega
  obtain ⟨p,i,j,d⟩ := Link.defect tf small nb
  have pair : 2 ≤ count O :=
    two_vertices (y := i) (z := j) ⟨(outside d).1,d.left⟩
      ⟨(outside d).2,d.right⟩ (fun eq => G.loopless _ (eq ▸ d.edge))
  change 9 ≤ count L + count O
  omega

noncomputable def charge (G : Host) (v : V) : Int := if high G v then 9 else 8

theorem vertex (k : K4Free G) (cap : Cap G) (bad : ¬ possible G S T) (sv : S v)
    (earlier : possible G S (drop T v)) :
    charge G v ≤ (into (marked G) (kept S T) v : Int) +
      into (marked G) (complement S) v := by
  have h : count (near G S T v) = into (marked G) (kept S T) v := rfl
  have le : count (near G S T v) ≤ degree (marked G) v := count_mono fun _ e => e.2
  by_cases small : count (near G S T v) ≤ 7
  · obtain ⟨nb,outside⟩ := local_forcing bad sv earlier
    have four := k.mono (marked_sub G)
    have tf : WitnessCore.TriangleFreeOn (marked G) (near G S T v) :=
      fun x y z a b c => four v x y z a.2 b.2 c.2
    have bound := small_links tf nb outside small
    have dst : count (fun i => ¬ S i ∧ near G S T v i) ≤
        into (marked G) (complement S) v := count_mono fun _ e => ⟨e.1,e.2.2⟩
    unfold charge
    split <;> omega
  have := degree_le k cap v
  have := degree_split G v
  unfold charge high
  split <;> omega

end Erdos151.Order67.Master.Peel
