import order67_lean.master.LightEleven
import order67_lean.pathrank.LightEdges

/-! Consequences of the pair-degree and light-diamond restrictions. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank PathRank.Eleven
open scoped Classical
open private pick zero from order67_lean.pathrank.Eleven
open private sector from order67_lean.pathrank.LightEdges
open private meet from order67_lean.master.LightEleven

theorem pair_light {Q : Host} {i : V} (k : K4Free Q) (eight : MinEight Q) (pd : PairDegree Q)
    (d : degree Q i = 8) (S : Set67) (sub : ∀ j, S j → Q.adj i j) :
    let L := fun j => S j ∧ degree Q j = 8
    let H := fun j => S j ∧ ¬ degree Q j = 8
    count H = 2 → mass Q L H ≤ (count L : Int) + 2 ∧
      (0 < edges (cut Q H) → mass Q L H ≤ count L) := by
  intro L H two
  obtain ⟨x,U,q,us,off,n,a,b,_⟩ := pick Q H L (by omega)
  obtain ⟨y,W,r,_,_,n',a',b',p⟩ := pick Q U L (by omega)
  obtain ⟨w,z,u⟩ := zero Q W L (by omega)
  rw [u] at a'
  rw [p,u] at a
  have hi (v : V) (t : H v) : 9 ≤ degree Q v := by
    have := eight v ⟨i,Q.symm (sub v t.1)⟩
    have := t.2
    omega
  have joint := meet (L := L) k pd (fun v h => sub _ h.1) (fun _ h => h.2) d
    (hi x q) (hi y (us _ r)) (sub _ q.1) (sub _ (us _ r).1) (fun e => off (e.symm ▸ r))
  rw [mass_symm,b,b',z]
  by_cases xy : Q.adj x y <;> simp only [xy,if_neg,if_pos,not_false_eq_true] at a joint <;> omega

theorem no_tri_L {Q : Host} {L : Set67} (diamond : LightDiamond Q)
    (light : ∀ i, L i → degree Q i = 8) (n : count L = 8)
    (heavy : 15 < edges (cut Q L)) : ∀ i j k, ¬ Tri (cut Q L) i j k := by
  intro i j k tri
  obtain ⟨A,sub,size,bd⟩ := sector diamond light tri
  have a : count A = 5 := by omega
  have b := light_edges (P := A) diamond (fun i h => light i (sub i h)) (by omega)
  rw [mass_eq,mass_eq] at bd
  rw [a] at b
  omega

#print axioms pair_light
#print axioms no_tri_L
end Erdos151.Order67.Master
