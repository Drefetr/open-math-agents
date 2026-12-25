import Witness16.Project
import Witness16.ProgramChecks

/-!
Soundness of whole-block elimination. Once the two exterior stars have
been chosen, every compatible pair of their responses gives an actual
good colouring of the graph with the centre deleted.
-/
namespace Erdos151.Witness16

open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open scoped Classical

variable {Q : Host} {v x y : V} {r : List Nat}

/-- Common neighbours of the two light positions, excluding the centre. -/
theorem hidden (k : K4Free Q) (m : Minimal Q) (vx : Q.adj v x) (vy : Q.adj v y)
    (xy : Q.adj x y) (dx : degree Q x = 8) (dy : degree Q y = 8) :
    ∃ B, CommonList Q x y v B ∧ (1 ≤ B.length ∧ B.length ≤ 2) := by
  let R := fun z => Q.adj x z ∧ Q.adj y z ∧ z ≠ v
  let B := (List.finRange 67).filter fun z => @decide (R z) (Classical.propDecidable _)
  have hb : CommonList Q x y v B :=
    ⟨(List.nodup_finRange _).sublist List.filter_sublist,fun z => by simp [B,R]⟩
  have size : count R < count (fun z => Q.adj x z ∧ Q.adj y z) :=
    count_lt (fun _ t => ⟨t.1,t.2.1⟩) ⟨Q.symm vx,Q.symm vy⟩ (fun h => h.2.2 rfl)
  have high := R13.light_codegree k m xy dx dy
  change B.length < _ at size
  refine ⟨B,hb,?_,by omega⟩
  obtain ⟨u,w,ne,xu,yu,xw,yw⟩ := m.two_triangles xy
  have non : ∃ t, t ∈ B := by
    by_cases e : u = v
    · exact ⟨w,(hb.2 _).mpr ⟨xw,yw,fun eq => ne (e.trans eq.symm)⟩⟩
    exact ⟨u,(hb.2 _).mpr ⟨xu,yu,e⟩⟩
  exact List.length_pos_of_mem non.choose_spec

private theorem actual_legal {B A C : List V} {z w : Nat} {d : Bool} {f g : V → Bool}
    (hb : CommonList Q x y v B)
    (hz : encode f (A++B) = z) (hw : encode g (C++B) = w)
    (ok : compatible A.length B.length C.length z w d = true) :
    R13.Sieve.Legal Q v x y f g d := by
  intro i xz yz bad
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp ((hb.2 i).mpr ⟨xz.1,yz.1,xz.2.2⟩)
  have fail := List.all_eq_true.mp ok j (List.mem_range.mpr lt)
  simp only [encode_back hz _ lt,encode_back hw _ lt,bad.1,bad.2,beq_self_eq_true,
    Bool.and_self,Bool.not_true,Bool.false_eq_true] at fail

private theorem moved_word (a : Frame Q v r) {i j : Site r} {B : List V}
    {c d : Paint} {f g : V → Bool} {b : Bool} {z w : Nat}
    (sym : ∀ x y, d x y = d y x) (xy : Q.adj (a.f i) (a.f j))
    (hz : encode f (((neighbours r i j).map a.f)++B) = z)
    (hw : encode g (((neighbours r j i).map a.f)++B) = w)
    (edge : d (a.f i) (a.f j) = b)
    (star : ∀ t, t ≠ a.f i → t ≠ a.f j → d (a.f i) t = f t ∧ d (a.f j) t = g t)
    (rest : ∀ s t, s ≠ a.f i → s ≠ a.f j → t ≠ a.f i → t ≠ a.f j → d s t = c s t) :
    agrees (patch r i j) (board r) (pull a c) (pull a d)
      (glue (neighbours r i j).length (neighbours r j i).length z w b) := by
  let A := neighbours r i j
  let C := neighbours r j i
  let out := fun x y => d (a.f x) (a.f y)
  have l : encode (out i) A = z % 2^A.length := by
    have l := encode_mod hz
    rw [List.length_map,encode_map] at l
    refine (encode_congr ?_).trans l.symm
    intro t ht
    obtain ⟨ne,e⟩ := in_neighbours.mp ht
    exact (star _ (fun h => Q.loopless _ (by have := (a.row _ _).mp e; rwa [h] at this))
      (fun h => ne (a.inj h))).1
  have u : encode (out j) C = w % 2^C.length := by
    have u := encode_mod hw
    rw [List.length_map,encode_map] at u
    refine (encode_congr ?_).trans u.symm
    intro t ht
    obtain ⟨ne,e⟩ := in_neighbours.mp ht
    exact (star _ (fun h => ne (a.inj h))
      (fun h => Q.loopless _ (by have := (a.row _ _).mp e; rwa [h] at this))).2
  have pk : packet r i j out = glue A.length C.length z w b := by
    change glue A.length C.length (encode (out i) A) (encode (out j) C) (d (a.f i) (a.f j)) = _
    rw [l,u,edge]
    simp [glue]
  rw [← pk]
  apply packet_agrees (x := i) (y := j) (d := out) (c := fun x y => c (a.f x) (a.f y))
    (fun h => Q.loopless _ (by rwa [h] at xy))
  · exact fun s t e => (a.row _ _).mpr (Q.symm ((a.row _ _).mp e))
  · exact fun s t => sym _ _
  exact fun s t si ti sj tj => rest _ _ (fun e => si (a.inj e)) (fun e => sj (a.inj e))
    (fun e => ti (a.inj e)) (fun e => tj (a.inj e))

def Survive (a : Frame Q v r) (S : Nat) : Prop :=
  ∀ c, Good (minus Q v) c → S.testBit (encode (pull a c) (board r)) = true

theorem initial (m : Minimal Q) (a : Frame Q v r) : Survive a (blocked (board r)) := by
  intro c old
  have hit : R13.Sieve.Blocking Q v c :=
    R13.Sieve.actual_blocking m.1 ⟨old.1,c,old,fun _ _ _ _ _ => rfl⟩
  apply mem_blocked
  intro s
  let f := fun x => decide (∃ i, a.f i = x ∧ readBit s i = true)
  have val (i) : f (a.f i) = readBit s i := by
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans
      ⟨fun ⟨_,e,h⟩ => a.inj e ▸ h,fun h => ⟨i,rfl,h⟩⟩
  obtain ⟨x,y,vx,vy,xy,h,g⟩ := hit.2 f
  obtain ⟨i,rfl⟩ := a.onto _ vx
  obtain ⟨j,rfl⟩ := a.onto _ vy
  rw [val] at h g
  rcases cells a xy with left|right
  · exact ⟨(i,j),left,h,g⟩
  rw [old.1] at h g
  exact ⟨(j,i),right,g.symm,h.symm⟩

/-- One update can remove no word which is realised in the exterior.
The two families are obtained from the same old colouring. -/
theorem survive_step (k : K4Free Q) (m : Minimal Q) (a : Frame Q v r) {S : Nat}
    (surv : Survive a S) {i j : Site r} (ok : allowed r (i,j) = true)
    (di : degree Q (a.f i) = 8) (dj : degree Q (a.f j) = 8) :
    Survive a (play moves r S (i,j)) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨adj,dims⟩ := ok
  have xy := (a.row _ _).mp adj
  have sizes : (1 ≤ (neighbours r i j).length ∧ (neighbours r i j).length ≤ 3) ∧
      (1 ≤ (neighbours r j i).length ∧ (neighbours r j i).length ≤ 3) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dims
    omega
  intro c old
  apply shift_ok (surv c old)
  · let orig := fun u w => c (a.f u) (a.f w)
    refine ⟨packet r i j orig,glue_lt ..,?_⟩
    exact packet_agrees (x := i) (y := j) (c := orig) (d := orig)
      (fun h => Q.loopless _ (by rwa [h] at xy))
      (fun s t e => (a.row _ _).mpr (Q.symm ((a.row _ _).mp e)))
      (fun s t => old.1 _ _) (fun _ _ _ _ _ _ => rfl)
  obtain ⟨B,hB,sb⟩ := hidden k m (a.adj i) (a.adj j) xy di dj
  obtain ⟨F,hF,responses⟩ := light_responses k m di (a.adj i) (a.adj j) xy
    (of_frame a i j).flip hB (by simpa only [List.length_map] using sizes.1) sb old.1
  obtain ⟨H,hH,answers⟩ := light_responses k m dj (a.adj j) (a.adj i) (Q.symm xy)
    (of_frame a j i).flip hB.flip (by simpa only [List.length_map] using sizes.2) sb old.1
  rw [List.length_map] at hF hH
  obtain ⟨t,ht,moves⟩ := projected_pair (pairs_checked dims) sb hF hH
  refine ⟨t,ht,fun u hu => ?_⟩
  obtain ⟨z,hz,w,hw,b,valid,rfl⟩ := moves u hu
  obtain ⟨f,starF,left⟩ := responses _ hz
  obtain ⟨g,starH,right⟩ := answers _ hw
  have good := actual_legal hB left right (d := b) (by simpa only [List.length_map] using valid)
  obtain ⟨d,gd,edge,stars,rest⟩ := R13.Sieve.recolour old xy starF starH good
  exact ⟨pull a d,moved_word a gd.1 xy left right edge stars rest,surv d gd⟩

theorem survive_plan (k : K4Free Q) (m : Minimal Q) (a : Frame Q v r)
    {plan : List (Cell r.length)} {S : Nat} (surv : Survive a S)
    (valid : plan.all (allowed r) = true)
    (light : ∀ p ∈ plan, degree Q (a.f p.1) = 8 ∧ degree Q (a.f p.2) = 8) :
    Survive a (plan.foldl (play moves r) S) := by
  induction plan generalizing S with
  | nil => exact surv
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨h,hs⟩ := valid
    have low := light p (List.mem_cons_self ..)
    exact ih (survive_step k m a surv h low.1 low.2) hs
      (fun t ht => light t (List.mem_cons_of_mem _ ht))

theorem query_has_heavy (k : K4Free Q) (m : Minimal Q) (a : Frame Q v r)
    (pos : 0 < r.length) {q : Query} (win : checkQuery r q = true) :
    ∃ i : Site r, i.val ∈ q.sites ∧ 9 ≤ degree Q (a.f i) := by
  unfold checkQuery at win
  cases eq : q.mapM (number r.length) with
  | none => simp [eq] at win
  | some plan =>
    simp only [eq,wins,Bool.and_eq_true,beq_iff_eq] at win
    by_contra no
    have low (i : Site r) (mem : i.val ∈ q.sites) : degree Q (a.f i) = 8 := by
      have := WitnessCore.minimum_degree k m ⟨v,Q.symm (a.adj i)⟩
      have small : ¬ 9 ≤ degree Q (a.f i) := fun h => no ⟨i,mem,h⟩
      omega
    have surv := survive_plan k m a (initial m a) win.1 fun p hp =>
      ⟨low _ (numbered_sites eq hp).1,low _ (numbered_sites eq hp).2⟩
    obtain ⟨c,good⟩ := unrestricted m (Q.symm (a.adj ⟨0,pos⟩))
    have := surv c good
    simp [win.2] at this

theorem newClauses (k : K4Free Q) (m : Minimal Q) (a : Frame Q v r)
    (pos : 0 < r.length) :
    (clausesOn programs r).all (Master.PairGame.meets (a.mask (fun _ => False))) = true := by
  apply List.all_eq_true.mpr
  intro L mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,hp,hpq⟩ := List.mem_flatMap.mp hq
  obtain ⟨ok,eq⟩ := List.mem_filter.mp hp
  obtain rfl := beq_iff_eq.mp eq
  have hp := List.all_eq_true.mp programs_checked p ok
  obtain ⟨i,mem,heavy⟩ := query_has_heavy k m a pos (List.all_eq_true.mp hp q hpq)
  exact List.any_eq_true.mpr ⟨_,mem,((a.chart (fun _ => False) [] []).heavy i).mpr heavy⟩

end Erdos151.Witness16
