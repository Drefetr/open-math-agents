import Witness16.LightData
import Witness16.Encoding
import order67_lean.master.PairFrontier

/-!
Move between a labelled link and the original vertices. Both views of
a shared set are in exactly the order requested by the other endpoint.
Neither the ambient cap nor witness order is used in this argument.
-/
namespace Erdos151.Witness16

open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open scoped Classical

variable {Q : Host} {v x y : V} {r : List Nat}

/-- The common neighbours of two vertices other than a third vertex. -/
def CommonList (Q : Host) (x y v : V) (L : List V) : Prop :=
  L.Nodup ∧ ∀ z, z ∈ L ↔ Q.adj x z ∧ Q.adj y z ∧ z ≠ v

theorem CommonList.flip {L : List V} (h : CommonList Q x y v L) :
    CommonList Q y x v L :=
  ⟨h.1,fun z => (h.2 z).trans ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,
    fun p => ⟨p.2.1,p.1,p.2.2⟩⟩⟩

theorem of_frame (a : Frame Q v r) (i j : Site r) :
    CommonList Q v (a.f i) (a.f j) ((neighbours r i j).map a.f) := by
  have n : (neighbours r i j).Nodup :=
    (List.nodup_finRange _).sublist List.filter_sublist
  refine ⟨n.map (fun _ _ h => a.inj h),?_⟩
  intro z
  rw [List.mem_map]
  constructor
  · rintro ⟨h,mem,rfl⟩
    obtain ⟨ne,b⟩ := in_neighbours.mp mem
    exact ⟨a.adj h,(a.row _ _).mp b,fun e => ne (a.inj e)⟩
  · rintro ⟨e,b,ne⟩
    obtain ⟨h,rfl⟩ := a.onto _ e
    exact ⟨h,in_neighbours.mpr ⟨fun eq => ne (congrArg a.f eq),(a.row _ _).mpr b⟩,rfl⟩

private theorem index_list (a : Frame Q v r) {L : List V}
    (edges : ∀ z ∈ L, Q.adj v z) :
    ∃ A : List (Site r), A.map a.f = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons h l ih =>
    obtain ⟨i,hi⟩ := a.onto _ (edges h (List.mem_cons_self ..))
    obtain ⟨A,hA⟩ := ih (fun z hz => edges z (List.mem_cons_of_mem _ hz))
    exact ⟨i::A,by simp only [List.map_cons,hi,hA]⟩

theorem CommonList.index (a : Frame Q v r) (i j : Site r) {L : List V}
    (seen : CommonList Q v (a.f i) (a.f j) L) :
    ∃ A : List (Site r), A.map a.f = L ∧ A.Nodup ∧
      A ⊆ neighbours r i j ∧ A.length = (neighbours r i j).length := by
  obtain ⟨A,hA⟩ := index_list a fun z hz => ((seen.2 z).mp hz).1
  have ref := of_frame a i j
  have rel : L.Perm ((neighbours r i j).map a.f) :=
    (List.perm_ext_iff_of_nodup seen.1 ref.1).mpr fun z =>
      (seen.2 z).trans (ref.2 z).symm
  have len := rel.length_eq
  have nd := seen.1
  rw [← hA] at nd len
  rw [List.length_map,List.length_map] at len
  refine ⟨A,hA,List.Nodup.of_map _ nd,?_,len⟩
  intro h mem
  have e : a.f h ∈ L := hA ▸ List.mem_map.mpr ⟨h,mem,rfl⟩
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp (rel.subset e)
  exact a.inj eq ▸ hu

private theorem light_coverage :
    book.all (fun g => g.rows.length != 8 || lightLinks.contains g.rows) = true := by
  decide +kernel

theorem light_frame (k : K4Free Q) (m : Minimal Q) (dx : degree Q x = 8)
    (hx : support Q x) :
    ∃ r, lightTest forms r = true ∧ Nonempty (Frame Q x r) := by
  obtain ⟨_,⟨p,hp,rfl⟩,⟨a⟩⟩ := PathRank.number k (R13.root_strong k m hx)
    (fun _ e => m.two_triangles e) (by omega) Master.path_census
  have len := (a.chart (fun _ => False) [] []).size.trans dx
  have ok := List.all_eq_true.mp light_coverage p hp
  simp only [len,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at ok
  exact ⟨_,List.all_eq_true.mp light_checked _ ok,⟨a⟩⟩

def pull (a : Frame Q v r) (c : Paint) (e : Cell r.length) := c (a.f e.1) (a.f e.2)

theorem cells (a : Frame Q v r) {i j : Site r} (e : Q.adj (a.f i) (a.f j)) :
    (i,j) ∈ board r ∨ (j,i) ∈ board r := by
  have ne : i ≠ j := fun h => Q.loopless _ (by rwa [h] at e)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact .inl (in_board.mpr ⟨lt,(a.row _ _).mpr e⟩)
  exact .inr (in_board.mpr ⟨gt,(a.row _ _).mpr (Q.symm e)⟩)

private theorem actual_star (a : Frame Q x r) (i j : Site r) {c : Paint}
    (sym : ∀ a b, c a b = c b a) {s : Nat}
    (ok : ∀ e ∈ rim r i j, ¬(readBit s e.1 = pull a c e ∧ pull a c e = readBit s e.2)) :
    ∃ f, R13.Sieve.Star Q (a.f i) x (a.f j) c f ∧
      ∀ t : Site r, f (a.f t) = readBit s t := by
  let f := fun z => decide (∃ u, a.f u = z ∧ readBit s u = true)
  have val (t) : f (a.f t) = readBit s t := by
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans
      ⟨fun ⟨_,h,bit⟩ => a.inj h ▸ bit,fun bit => ⟨t,rfl,bit⟩⟩
  refine ⟨f,?_,val⟩
  rintro z w xz xw zw zj wj ⟨l,u⟩
  obtain ⟨z,rfl⟩ := a.onto _ xz.1
  obtain ⟨w,rfl⟩ := a.onto _ xw.1
  rw [val] at l u
  have nz : z ≠ i := fun e => zw.2.1 (congrArg a.f e)
  have nw : w ≠ i := fun e => zw.2.2 (congrArg a.f e)
  have oz : z ≠ j := fun e => zj (congrArg a.f e)
  have ow : w ≠ j := fun e => wj (congrArg a.f e)
  rcases cells a zw.1 with pos|neg
  · exact ok (z,w) (List.mem_filter.mpr ⟨pos,by simp [nz,nw,oz,ow]⟩) ⟨l,u⟩
  rw [sym] at l u
  exact ok (w,z) (List.mem_filter.mpr ⟨neg,by simp [nz,nw,oz,ow]⟩) ⟨u.symm,l.symm⟩

/-- For one legal exterior colouring, find a whole family of responses.
Each response uses that same exterior. -/
theorem light_responses (k : K4Free Q) (m : Minimal Q) (dx : degree Q x = 8)
    (vx : Q.adj v x) (vy : Q.adj v y) (xy : Q.adj x y)
    {A B : List V} (ha : CommonList Q x v y A) (hb : CommonList Q x y v B)
    (sa : 1 ≤ A.length ∧ A.length ≤ 3) (sb : 1 ≤ B.length ∧ B.length ≤ 2)
    {c : Paint} (sym : ∀ a b, c a b = c b a) :
    ∃ F ∈ forms A.length B.length, ∀ z ∈ F,
      ∃ f, R13.Sieve.Star Q v x y c f ∧ encode f (A++B) = z := by
  obtain ⟨r,ok,⟨a⟩⟩ := light_frame k m dx ⟨y,xy⟩
  obtain ⟨i,rfl⟩ := a.onto _ (Q.symm vx)
  obtain ⟨j,rfl⟩ := a.onto _ xy
  obtain ⟨P,rfl,dp,sp,np⟩ := ha.index a i j
  obtain ⟨T,rfl,dt,st,nt⟩ := hb.index a j i
  rw [List.length_map] at sa sb
  have pair : (r.get i).testBit j.val = true := (a.row _ _).mpr vy
  obtain ⟨F,hF,H⟩ := projected ok i j pair P T dp dt sp st np nt sa sb (pull a c)
  rw [List.length_map,List.length_map]
  refine ⟨F,hF,fun z hz => ?_⟩
  obtain ⟨s,eq,legal⟩ := H z hz
  obtain ⟨f,star,val⟩ := actual_star a i j sym legal
  refine ⟨f,star,?_⟩
  rw [← List.map_append,encode_map]
  exact (encode_congr (fun t _ => val t)).trans eq

end Erdos151.Witness16
