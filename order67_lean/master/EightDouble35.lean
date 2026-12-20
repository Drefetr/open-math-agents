import order67_lean.master.EightDoubleTable35
import order67_lean.master.BusyLinks35
import order67_lean.master.SparseRange35

namespace Erdos151.Order67.Master.EightDouble
open Reduction Exterior41 LowerPrices Lower33 LowerDensity
open private incident_link from order67_lean.master.LinkLower
open private zero_adj triple from order67_lean.master.PureTwelve
open scoped Classical
variable {G : Host} {x y z : V}

noncomputable def row (G : Host) (x : V) : Profile :=
  ⟨degree G x,Reduction.bareDegree G x,highBare G x⟩

theorem listed (f : Facts G) (a : active G x) (lo : highBare G x + 12 ≤ degree G x) :
    row G x ∈ profiles := by
  have := degree_le f.free f.cap x
  have l := WitnessCore.active_low f.free f.cap a
  have := highBare_le G x
  refine List.mem_flatMap.mpr ⟨Reduction.bareDegree G x,List.mem_range.mpr (by omega),?_⟩
  by_cases b : 0 < Reduction.bareDegree G x
  · simp [row,b]; omega
  simp [row,b]; omega

theorem marked_size (G : Host) (v : V) : h (row G v) = degree (marked G) v := by
  have := degree_split G v
  simp only [row,h]
  omega

theorem upper (f : Facts G) (p : Spend35.Exterior G) (tri : Reduction.Tri G x y z)
    (w : Witness G (marked G)) :
    (h (row G x) : Int) ≤ linkEdges (marked G) x ∧
    linkEdges (marked G) x ≤ cap (row G x) (row G y) (row G z) := by
  have lb := incident_link w x
  have ub := triangle_supply35 f p tri
  have eq : linkPairs (marked G) x = 2 * linkEdges (marked G) x := twice_edges _
  rw [cap,marked_size]
  simp only [r,loss,row]
  omega

theorem price (w : Witness G (marked G)) (f : Facts G) (tri : Reduction.Tri G x y z)
    (a : 10 ≤ h (row G x)) (b : 10 ≤ h (row G y)) (c : 10 ≤ h (row G z))
    {k : Int} (bound : linkEdges (marked G) x ≤ k) :
    charge (row G x) k ≤ LowerDensity.slack (marked G) x := by
  rw [marked_size] at a b c
  obtain ⟨p,q,s⟩ := triangle_point35 w f tri a (by omega) (by omega)
  have eq : linkPairs (marked G) x = 2 * linkEdges (marked G) x := twice_edges _
  rw [charge,marked_size]
  omega

private theorem three (f : Facts G) (tri : Reduction.Tri G x y z)
    (ax : active G x) (ay : active G y) (az : active G z)
    (u : shortfall G (active G) ≤ 2) : 37 ≤ degree G x + degree G y + degree G z := by
  let q := fun i => 13 - (degree G i : Int)
  have le : Exterior41.total (fun i =>
      keep (i=x) (q x) + keep (i=y) (q y) + keep (i=z) (q z)) ≤
      shortfall G (active G) := by
    apply Exterior41.total_le
    intro i
    have xy : x ≠ y := fun e => G.loopless _ (e ▸ tri.1)
    have yz : y ≠ z := fun e => G.loopless _ (e ▸ tri.2.1)
    have xz : x ≠ z := fun e => G.loopless _ (e ▸ tri.2.2)
    by_cases ix : i=x
    · simp [keep,ix,xy,xz,ax,q]
    by_cases iy : i=y
    · simp [keep,iy,Ne.symm xy,yz,ay,q]
    by_cases iz : i=z
    · simp [keep,iz,Ne.symm xz,Ne.symm yz,az,q]
    have := degree_le f.free f.cap i
    simp only [keep,if_neg ix,if_neg iy,if_neg iz]
    split <;> omega
  rw [total_add,total_add,total_keep,total_keep,total_keep,count_singleton,count_singleton,
    count_singleton] at le
  unfold q at le
  omega

theorem no_eight (a : Local) (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    (e : exc (J G) = 22) (u : shortfall G (active G) ≤ 2) : ¬ Spend35.busyRoot35 G 8 := by
  rintro ⟨v,hv,hd,many⟩
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := triple (S := Pure.zeros G v) (Nat.le_of_eq hd.symm)
  have tri : Reduction.Tri G x y z :=
    ⟨zero_adj f.cap hv hx hy xy,zero_adj f.cap hv hy hz yz,zero_adj f.cap hv hz hx xz.symm⟩
  have pos (i j k : V) (tr : Reduction.Tri G i j k) : active G i := by
    have edge : (J G).adj i j := by rw [p.exactMarks]; exact tr.mark
    exact edge.2.1
  have ax := pos _ _ _ tri
  have ay := pos _ _ _ tri.rotate
  have az := pos _ _ _ tri.rotate.rotate
  have deg (i : V) (h : Pure.zeros G v i) : highBare G i + 12 ≤ degree G i := by
    have := busy_degree35 f done p hv i h
    rw [hd,if_pos rfl] at this
    omega
  have a1 := List.all_eq_true.mp checked _ (listed f ax (deg _ hx))
  have a2 := List.all_eq_true.mp a1 _ (listed f ay (deg _ hy))
  have a3 := List.all_eq_true.mp a2 _ (listed f az (deg _ hz))
  simp only [test,decide_eq_true_eq] at a3
  obtain ⟨sum,w⟩ := triangle_slack35 a f p e tri
  obtain ⟨ix,ux⟩ := upper f p tri w
  obtain ⟨iy,uy⟩ := upper f p tri.rotate w
  obtain ⟨iz,uz⟩ := upper f p tri.rotate.rotate w
  have pass := a3 (three f tri ax ay az u) (ix.trans ux) (iy.trans uy) (iz.trans uz)
  obtain ⟨lx,ly,lz,bad⟩ := pass (by
    have := busy_links35 f hv hx hy hz tri
    unfold r
    change 49 ≤ _ + ((Reduction.bareDegree G x : Int) - highBare G x) +
      ((Reduction.bareDegree G y : Int) - highBare G y) + ((Reduction.bareDegree G z : Int) - highBare G z)
    omega)
  have := price w f tri lx ly lz ux
  have := price w f tri.rotate ly lz lx uy
  have := price w f tri.rotate.rotate lz lx ly uz
  omega

end Erdos151.Order67.Master.EightDouble
