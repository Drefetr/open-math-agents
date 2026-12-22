import order67_lean.selection32.Six
import order67_lean.selection32.Single

/-! Narrow the optional order-ten start. The estimates here use only the
    ambient marked graph on the proposed ten positions. -/

namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Small
open WitnessCore (TriangleFreeOn)
open scoped Classical

namespace Small
variable {G : Host} {Y A : Set67}

def FourOn (F : Host) (Y : Set67) : Prop :=
  ∃ c : V → Fin 4, ∀ x y, Y x → Y y → F.adj x y → c x ≠ c y

theorem four_iff : Four G Y ↔ FourOn (marked G) Y :=
  ⟨fun ⟨c,h⟩ => ⟨c,fun _ _ hx hy xy => h _ _ ⟨xy,hx,hy⟩⟩,
   fun ⟨c,h⟩ => ⟨c,fun _ _ e => h _ _ e.2.1 e.2.2 e.1⟩⟩

theorem plus (ind : Independent G A) (three : Three G (Minus Y A)) : FourOn G Y := by
  obtain ⟨c,ok⟩ := three
  refine ⟨fun x => if A x then 3 else (c x).castSucc,?_⟩
  intro x y hx hy e eq
  have ne : ∀ i : Fin 3, (3 : Fin 4) ≠ i.castSucc := by decide +kernel
  by_cases ax : A x <;> by_cases ay : A y
  · exact ind x y ax ay e
  · exact ne _ (by simpa only [ax,ay,if_true,if_false] using eq)
  · exact ne _ (by simpa only [ax,ay,if_true,if_false] using eq.symm)
  · simp only [ax,ay,if_false] at eq
    exact ok _ _ ⟨hx,ax⟩ ⟨hy,ay⟩ e (Fin.ext (congrArg (@Fin.val 4) eq))

theorem low_extension {v : V} (low : count (Nbr G Y v) ≤ 3)
    (before : FourOn G (fun x => Y x ∧ x ≠ v)) : FourOn G Y := by
  obtain ⟨c,hc⟩ := before
  have free : ∃ a, ∀ x, Nbr G Y v x → c x ≠ a := by
    apply Classical.byContradiction
    intro none
    have hit (i : Fin 4) : ∃ x, Nbr G Y v x ∧ c x = i :=
      Classical.byContradiction fun miss => none ⟨i,fun x hx e => miss ⟨x,hx,e⟩⟩
    obtain ⟨x,hx,a⟩ := hit 0
    obtain ⟨y,hy,b⟩ := hit 1
    obtain ⟨z,hz,d⟩ := hit 2
    obtain ⟨w,hw,f⟩ := hit 3
    let S := fun t => Nbr G Y v t ∧ t ≠ w
    have lt : count S < count (Nbr G Y v) := count_lt (fun _ h => h.1) hw (fun h => h.2 rfl)
    have m := triple_size (Y := S) (x := x) (y := y) (z := z)
      ⟨hx,by rintro rfl; omega⟩ ⟨hy,by rintro rfl; omega⟩ ⟨hz,by rintro rfl; omega⟩
      (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
    omega
  obtain ⟨a,ha⟩ := free
  refine ⟨fun t => if t = v then a else c t,?_⟩
  intro x y hx hy xy eq
  by_cases xv : x = v <;> by_cases yv : y = v
  · exact ne_edge xy (xv.trans yv.symm)
  · exact ha y ⟨hy,xv ▸ xy⟩ (by simpa [xv,yv] using eq.symm)
  · exact ha x ⟨hx,yv ▸ G.symm xy⟩ (by simpa [xv,yv] using eq)
  · exact hc _ _ ⟨hx,xv⟩ ⟨hy,yv⟩ xy (by simpa [xv,yv] using eq)

/-- In minimum degree four, an independent set leaving six positions always
    extends. If three colours fail on the rest, its universal pivot has no
    neighbour in the removed set, so the pivot may join the fourth class. -/
theorem leave_six (hk : K4Free G) (deg : ∀ v, Y v → 4 ≤ count (Nbr G Y v))
    (sa : ∀ x, A x → Y x) (ind : Independent G A) (six : count (Minus Y A) ≤ 6) :
    FourOn G Y := by
  rcases classify hk six with three|⟨v,hv,n,alpha⟩
  · exact plus ind three
  have miss (a) (ha : A a) : ¬ G.adj v a := by
    intro va
    let T := fun x => Nbr G Y a x ∧ x ≠ v
    have sub (x) (h : T x) := universal six hv n x
      ⟨h.1.1,fun ax => ind _ _ ha ax h.1.2⟩ h.2
    have two := alpha T sub (fun i j hi hj e => hk v a i j va (sub _ hi).2 (sub _ hj).2
      ⟨hi.1.2,e,G.symm hj.1.2⟩)
    have cover := count_cover_le (U := Nbr G Y a) (S := T) (T := fun x => x = v)
      (fun x h => (Classical.em (x = v)).symm.imp_left (fun ne => ⟨h,ne⟩))
    rw [count_singleton] at cover
    have := deg a (sa a ha)
    omega
  let B := fun x => A x ∨ x = v
  have ib : Independent G B := by
    rintro _ _ (hx|rfl) (hy|rfl) e
    · exact ind _ _ hx hy e
    · exact miss _ hx (G.symm e)
    · exact miss _ hy e
    · exact G.loopless _ e
  have lt := count_lt (S := Minus Y B) (T := Minus Y A)
    (fun _ h => ⟨h.1,fun ax => h.2 (.inl ax)⟩) hv (fun h => h.2 (.inr rfl))
  exact plus ib (five_three hk (by omega))

/-- No independent triple forces an odd 5-regular graph on nine vertices. -/
theorem alpha_nine (hk : K4Free G) (n : count Y = 9) :
    ∃ A : Set67, (∀ x, A x → Y x) ∧ Independent G A ∧ 3 ≤ count A := by
  apply Classical.byContradiction
  intro none
  have alpha : AlphaTwo G Y := fun A sa ia =>
    Nat.le_of_not_gt fun big => none ⟨A,sa,ia,big⟩
  have regular (v) (hv : Y v) : count (Nbr G Y v) = 5 := by
    let N := Nbr G Y v
    have upper : count N ≤ 5 :=
      five (G := G) (Y := N) (fun i j k hi hj hp => hk v i j k hi.2 hj.2 hp.2)
        (fun A sa ia => alpha A (fun t h => (sa t h).1) ia)
    have nr := size_diff (A := N) (Y := Y) (fun _ h => h.1)
    let R := Minus (Minus Y N) (fun t => t = v)
    have vr : Minus Y N v := ⟨hv,fun e => G.loopless _ e.2⟩
    have er := size_diff (A := fun t => t = v) (Y := Minus Y N) (fun _ e => e.symm ▸ vr)
    rw [count_singleton] at er
    change count R + 1 = _ at er
    have clique (x y) (hx : R x) (hy : R y) (ne : x ≠ y) : G.adj x y := by
      apply Classical.byContradiction
      intro miss
      obtain ⟨A,sa,ia,ea⟩ := pair_set hx hy ne miss
      let B := fun t => A t ∨ t = v
      have lt := count_lt (S := A) (T := B) (fun _ h => .inl h) (v := v) (.inr rfl)
        (fun h => (sa _ h).2 rfl)
      have le := alpha B (fun _ h => h.elim (fun hx => (sa _ hx).1.1) (fun e => e.symm ▸ hv)) (by
        rintro _ _ (ht|rfl) (hu|rfl) e
        · exact ia _ _ ht hu e
        · exact (sa _ ht).1.2 ⟨(sa _ ht).1.1,G.symm e⟩
        · exact (sa _ hu).1.2 ⟨(sa _ hu).1.1,e⟩
        · exact G.loopless _ e)
      omega
    change count N = _
    by_cases big : 4 ≤ count R
    · obtain ⟨u,hu⟩ := exists_mem (Y := R) (by omega)
      have ex := size_diff (A := fun t => t = u) (Y := R) (fun _ e => e.symm ▸ hu)
      rw [count_singleton] at ex
      obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ :=
        find_three (Y := Minus R (fun t => t = u)) (by omega)
      exact (hk u x y z (clique _ _ hu hx.1 (Ne.symm hx.2)) (clique _ _ hu hy.1 (Ne.symm hy.2))
        (clique _ _ hu hz.1 (Ne.symm hz.2)) ⟨clique _ _ hx.1 hy.1 xy,clique _ _ hy.1 hz.1 yz,
        clique _ _ hz.1 hx.1 (Ne.symm xz)⟩).elim
    omega
  have odd : twice (cut G Y) = total (fun x => keep (Y x) 5) := by
    rw [← sum_degree]
    apply total_congr
    intro x
    by_cases hx : Y x
    · have eq : (cut G Y).adj x = Nbr G Y x := by
        funext y
        exact propext ⟨fun e => ⟨e.2.2,e.1⟩,fun e => ⟨e.2,hx,e.1⟩⟩
      simp [keep,hx,degree,eq,regular _ hx]
    have zero : degree (cut G Y) x = 0 := count_empty fun _ h => hx h.2.1
    simp [keep,hx,zero]
  rw [total_keep,n,twice_edges] at odd
  omega

end Small

theorem four_nine {G : Host} {Y : Set67} (hk : K4Free G) (n : count Y = 9) : Four G Y := by
  apply four_iff.mpr
  have k := hk.mono (marked_sub G)
  by_cases low : ∃ v, Y v ∧ count (Nbr (marked G) Y v) ≤ 3
  · obtain ⟨v,hv,d⟩ := low
    have lt := count_lt (S := fun x => Y x ∧ x ≠ v) (T := Y) (fun _ h => h.1) hv (fun h => h.2 rfl)
    rw [n] at lt
    exact low_extension d (four_iff.mp (four_eight hk (Nat.le_of_lt_succ lt)))
  obtain ⟨A,sa,ind,na⟩ := alpha_nine k n
  have := size_diff sa
  exact leave_six k (fun v hv => Nat.lt_of_not_ge fun d => low ⟨v,hv,d⟩) sa ind (by omega)

def TenCore (F : Host) (Y : Set67) : Prop :=
  count Y = 10 ∧ (∀ v, Y v → 4 ≤ count (Nbr F Y v)) ∧
  (∀ A : Set67, (∀ t, A t → Y t) → Independent F A → count A ≤ 3) ∧
  (∀ u v, Y u → Y v → u ≠ v → ¬ F.adj u v →
    ∃ t, Y t ∧ F.adj u t ∧ ¬ F.adj v t)

theorem ten_core {G : Host} {Y : Set67} (hk : K4Free G) (n : count Y = 10)
    (no : ¬ Four G Y) : TenCore (marked G) Y := by
  have k := hk.mono (marked_sub G)
  have sub (v) (hv : Y v) : FourOn (marked G) (fun t => Y t ∧ t ≠ v) := by
    have := size_diff (Y := Y) (A := fun t => t = v) (fun _ e => e.symm ▸ hv)
    rw [count_singleton] at this
    exact four_iff.mp (four_nine hk (Y := Minus Y (fun t => t = v)) (by omega))
  have deg (v) (hv : Y v) : 4 ≤ count (Nbr (marked G) Y v) :=
    Nat.lt_of_not_ge fun d => no (four_iff.mpr (low_extension d (sub v hv)))
  refine ⟨n,deg,?_,?_⟩
  · intro A sa ia
    have := size_diff sa
    exact Nat.le_of_not_gt fun big => no (four_iff.mpr (leave_six k deg sa ia (by omega)))
  intro u v hu hv uv _
  obtain ⟨c,ok⟩ := sub u hu
  apply Classical.byContradiction
  intro miss
  have neq (t) (ht : Y t) (e : (marked G).adj u t) : c v ≠ c t := by
    have vt : (marked G).adj v t := Classical.byContradiction fun no => miss ⟨t,ht,e,no⟩
    exact ok v t ⟨hv,Ne.symm uv⟩ ⟨ht,Ne.symm (ne_edge e)⟩ vt
  apply no
  refine ⟨fun x => if x = u then c v else c x,?_⟩
  intro x y e eq
  by_cases xu : x = u <;> by_cases yu : y = u
  · exact ne_edge e.1 (xu.trans yu.symm)
  · exact neq y e.2.2 (xu ▸ e.1) (by simpa [xu,yu] using eq)
  · exact neq x e.2.1 (yu ▸ (marked G).symm e.1) (by simpa [xu,yu] using eq.symm)
  · exact ok x y ⟨e.2.1,xu⟩ ⟨e.2.2,yu⟩ e.1 (by simpa [xu,yu] using eq)


namespace Small
variable {F : Host} {Y : Set67}

/-- R(3,4) in its other orientation, via the same parity argument. -/
theorem tf_eight (tf : TriangleFreeOn F Y)
    (alpha : ∀ A : Set67, (∀ x, A x → Y x) → Independent F A → count A ≤ 3) :
    count Y ≤ 8 := by
  by_cases high : 9 ≤ count Y
  case neg => omega
  obtain ⟨U,sub,n⟩ := select high
  have reg (v) (hv : U v) : count (Nbr F U v) = 3 := by
    let N := Nbr F U v
    have vn : Minus U N v := ⟨hv,fun h => F.loopless _ h.2⟩
    let A := Minus (Minus U N) (fun x => x = v)
    have small : count A ≤ 5 := by
      apply five (G := F) (fun x y z hx hy hz =>
        tf x y z (sub _ hx.1.1) (sub _ hy.1.1) (sub _ hz.1.1))
      intro B sb ib
      let C := fun x => B x ∨ x = v
      have lt := count_lt (S := B) (T := C) (fun _ h => .inl h) (v := v) (.inr rfl)
        (fun h => (sb _ h).2 rfl)
      have le := alpha C (fun _ h => h.elim (fun hx => sub _ (sb _ hx).1.1)
        (fun e => e.symm ▸ sub _ hv)) (by
        rintro _ _ (ht|rfl) (hu|rfl) e
        · exact ib _ _ ht hu e
        · exact (sb _ ht).1.2 ⟨(sb _ ht).1.1,F.symm e⟩
        · exact (sb _ hu).1.2 ⟨(sb _ hu).1.1,e⟩
        · exact F.loopless _ e)
      omega
    have size := size_diff (A := N) (Y := U) (fun _ h => h.1)
    have del := size_diff (Y := Minus U N) (A := fun x => x = v) (fun _ e => e.symm ▸ vn)
    rw [count_singleton] at del
    change count A + 1 = _ at del
    have cap := alpha N (fun _ h => sub _ h.1) (fun x y hx hy e =>
      tf v x y (sub _ hv) (sub _ hx.1) (sub _ hy.1) ⟨hx.2,e,F.symm hy.2⟩)
    change count N = 3
    omega
  have odd : twice (cut F U) = total (fun x => keep (U x) 3) := by
    rw [← sum_degree]
    apply total_congr
    intro x
    by_cases hx : U x
    · have eq : (cut F U).adj x = Nbr F U x := by
        funext y
        exact propext ⟨fun e => ⟨e.2.2,e.1⟩,fun e => ⟨e.2,hx,e.1⟩⟩
      simp [keep,hx,degree,eq,reg _ hx]
    have zero : degree (cut F U) x = 0 := count_empty fun _ h => hx h.2.1
    simp [keep,hx,zero]
  rw [total_keep,n,twice_edges] at odd
  omega

theorem seven_pivot (k : K4Free F) (core : TenCore F Y) {v} (hv : Y v)
    (hi : 7 ≤ count (Nbr F Y v)) : FourOn F Y := by
  let N := Nbr F Y v
  let R := Minus (Minus Y N) (fun t => t = v)
  have tf : TriangleFreeOn F N := fun x y z hx hy hz => k v x y z hx.2 hy.2 hz.2
  have size := size_diff (A := N) (Y := Y) (fun _ h => h.1)
  have vn : Minus Y N v := ⟨hv,fun e => F.loopless _ e.2⟩
  have nr := size_diff (A := fun t => t = v) (Y := Minus Y N) (fun _ e => e.symm ▸ vn)
  rw [count_singleton] at nr
  change count R + 1 = _ at nr
  change 7 ≤ count N at hi
  have n := core.1
  have bound := tf_eight tf (fun A sa => core.2.2.1 A (fun x h => (sa x h).1))
  obtain ⟨x,hx⟩ := exists_mem (Y := R) (by omega)
  obtain ⟨y,hy,xy,vy⟩ := core.2.2.2 x v hx.1.1 hv hx.2 (fun e => hx.1.2 ⟨hx.1.1,F.symm e⟩)
  have ry : R y := ⟨⟨hy,fun e => vy e.2⟩,fun eq => by subst y; exact hx.1.2 ⟨hx.1.1,F.symm xy⟩⟩
  have low := pair_size hx ry (ne_edge xy)
  have sx : count N ≤ 7 := by omega
  obtain ⟨b,one⟩ := WitnessCore.split_of_le_seven tf sx
  have outside (t) (ht : Y t) (off : ¬ N t) : t = v ∨ t = x ∨ t = y := by
    by_cases tv : t = v
    · exact .inl tv
    by_cases tx : t = x
    · exact .inr (.inl tx)
    right; right
    apply Classical.byContradiction
    intro ty
    have := triple_size (Y := R) ⟨⟨ht,off⟩,tv⟩ hx ry tx ty (ne_edge xy)
    omega
  have off (a) (ha : R a) : ¬ F.adj v a := fun e => ha.1.2 ⟨ha.1.1,e⟩
  have choice : ∃ u w, R u ∧ R w ∧ (u = x ∧ w = y ∨ u = y ∧ w = x) ∧
      ∃ D : Set67, (∀ i, D i → N i) ∧ Independent F D ∧ (∀ i, D i → ¬ F.adj u i) ∧
        ∀ i j, N i → N j → F.adj i j → b i = b j → D i ∨ D j := by
    by_cases conflict : ∃ i j, N i ∧ N j ∧ F.adj i j ∧ b i = b j
    case neg =>
      exact ⟨x,y,hx,ry,.inl ⟨rfl,rfl⟩,fun _ => False,fun _ h => h.elim,
        fun _ _ h => h.elim,fun _ h => h.elim,fun i j hi hj e eq =>
        (conflict ⟨i,j,hi,hj,e,eq⟩).elim⟩
    obtain ⟨i,j,hi,hj,ij,eq⟩ := conflict
    have p : ∃ u w, R u ∧ R w ∧ (u = x ∧ w = y ∨ u = y ∧ w = x) ∧
        ∃ t, (t = i ∨ t = j) ∧ ¬ F.adj u t := by
      by_cases xi : F.adj x i
      case neg => exact ⟨x,y,hx,ry,.inl ⟨rfl,rfl⟩,i,.inl rfl,xi⟩
      by_cases xj : F.adj x j
      case neg => exact ⟨x,y,hx,ry,.inl ⟨rfl,rfl⟩,j,.inr rfl,xj⟩
      by_cases yi : F.adj y i
      case neg => exact ⟨y,x,ry,hx,.inr ⟨rfl,rfl⟩,i,.inl rfl,yi⟩
      exact ⟨y,x,ry,hx,.inr ⟨rfl,rfl⟩,j,.inr rfl,fun yj =>
        k x y i j xy xi xj ⟨yi,ij,F.symm yj⟩⟩
    obtain ⟨u,w,hu,hw,ord,t,h,ut⟩ := p
    refine ⟨u,w,hu,hw,ord,fun z => z = t,?_,?_,fun _ e => e.symm ▸ ut,?_⟩
    · intro z e
      subst z
      rcases h with rfl|rfl <;> assumption
    · rintro _ _ rfl rfl e
      exact F.loopless _ e
    intro l r hl hr lr ee
    rcases one hl hr lr ee hi hj ij eq with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases h with rfl|rfl <;> first | exact .inl h1 | exact .inr h2
  obtain ⟨u,w,hu,hw,ord,D,sd,id',ud,hit⟩ := choice
  let B := fun t => t = v ∨ t = w
  have ib : Independent F B := by
    rintro _ _ (rfl|rfl) (rfl|rfl) e
    · exact F.loopless _ e
    · exact off _ hw e
    · exact off _ hw (F.symm e)
    · exact F.loopless _ e
  apply plus ib
  let A := fun t => D t ∨ t = u
  have ia : Independent F A := by
    rintro _ _ (ht|rfl) (hz|rfl) e
    · exact id' _ _ ht hz e
    · exact ud _ ht (F.symm e)
    · exact ud _ hz e
    · exact F.loopless _ e
  have rest (t) (ht : Minus Y B t) (na : ¬ A t) : N t := by
    apply Classical.byContradiction
    intro no
    have tv : t ≠ v := fun h => ht.2 (.inl h)
    have tw : t ≠ w := fun h => ht.2 (.inr h)
    have tu : t ≠ u := fun h => na (.inr h)
    rcases ord with ⟨ux,wy⟩|⟨uy,wx⟩ <;> rcases (outside _ ht.1 no).resolve_left tv with h|h
    · exact tu (h.trans ux.symm)
    · exact tw (h.trans wy.symm)
    · exact tw (h.trans wx.symm)
    · exact tu (h.trans uy.symm)
  refine ⟨fun z => if A z then 2 else if b z then 1 else 0,?_⟩
  intro i j hi hj e eq
  by_cases ai : A i <;> by_cases aj : A j
  · exact ia _ _ ai aj e
  · cases bj : b j <;> simp [ai,aj,bj] at eq
  · cases bi : b i <;> simp [ai,aj,bi] at eq
  · have same : b i = b j := by
      cases bi : b i <;> cases bj : b j <;> first | rfl | simp [ai,aj,bi,bj] at eq
    exact (hit i j (rest _ hi ai) (rest _ hj aj) e same).elim
      (fun h => ai (.inl h)) (fun h => aj (.inl h))
end Small

namespace Small
variable {F : Host} {Y A : Set67}

theorem four_two (tf : TriangleFreeOn F Y) (four : count Y ≤ 4) : Link.Bip F Y := by
  by_cases h : 3 ≤ count Y
  · obtain ⟨A,sa,ia,na⟩ := pair_triangleFree tf h
    exact two tf ia (by have := size_diff sa; omega)
  exact two (A := fun _ => False) tf (fun _ _ h => h.elim)
    (Nat.le_trans (count_mono fun _ h => h.1) (by omega))

theorem regular_five (tf : TriangleFreeOn F Y) (n : count Y = 5)
    (nb : ¬ Link.Bip F Y) (v : V) (hv : Y v) : count (Nbr F Y v) = 2 := by
  have a : AlphaTwo F Y := by
    intro A sa ia
    have := size_diff sa
    exact Nat.le_of_not_gt fun big => nb (two tf ia (by omega))
  let N := Nbr F Y v
  let R := Minus (Minus Y N) (fun t => t = v)
  have n2 := a N (fun _ h => h.1) (fun x y hx hy xy => tf v x y hv hx.1 hy.1
    ⟨hx.2,xy,F.symm hy.2⟩)
  have s := size_diff (A := N) (Y := Y) (fun _ h => h.1)
  have vm : Minus Y N v := ⟨hv,fun e => F.loopless _ e.2⟩
  have del := size_diff (A := fun t => t = v) (Y := Minus Y N) (fun _ e => e.symm ▸ vm)
  rw [count_singleton] at del
  change count R + 1 = _ at del
  change count N = _
  by_cases big : 3 ≤ count R
  case neg => omega
  obtain ⟨A,sa,ind,na⟩ := pair_triangleFree
    (G := F) (fun x y z hx hy hz => tf x y z hx.1.1 hy.1.1 hz.1.1) big
  let B := fun t => A t ∨ t = v
  have lt := count_lt (S := A) (T := B) (fun _ h => .inl h) (v := v) (.inr rfl)
    (fun h => (sa _ h).2 rfl)
  have le := a B (fun _ h => h.elim (fun hx => (sa _ hx).1.1) (fun e => e.symm ▸ hv)) (by
    rintro _ _ (ht|rfl) (hu|rfl) e
    · exact ind _ _ ht hu e
    · exact (sa _ ht).1.2 ⟨(sa _ ht).1.1,F.symm e⟩
    · exact (sa _ hu).1.2 ⟨(sa _ hu).1.1,e⟩
    · exact F.loopless _ e)
  omega

/-- Deleting either endpoint of an edge cannot leave two odd five-cycles
in a triangle-free six-set. -/
theorem odd_deletion (tf : TriangleFreeOn F Y) (n : count Y = 6)
    {x y} (hx : Y x) (hy : Y y) (xy : F.adj x y) :
    Link.Bip F (fun t => Y t ∧ t ≠ x) ∨ Link.Bip F (fun t => Y t ∧ t ≠ y) := by
  apply Classical.byContradiction
  intro no
  let B := fun i t => Y t ∧ t ≠ i
  have reg (i) (hi : Y i) (fail : ¬ Link.Bip F (B i)) (v) (hv : B i v) :
      count (Nbr F (B i) v) = 2 := by
    have eq := size_diff (A := fun t => t = i) (Y := Y) (fun _ e => e.symm ▸ hi)
    rw [count_singleton] at eq
    exact regular_five (Y := Minus Y (fun t => t = i))
      (fun x y z hx hy hz => tf x y z hx.1 hy.1 hz.1) (by omega) fail v hv
  have rx := reg x hx (fun b => no (.inl b))
  have ry := reg y hy (fun b => no (.inr b))
  obtain ⟨t,ht⟩ := exists_mem (Y := Nbr F (B x) y) (by rw [rx _ ⟨hy,Ne.symm (ne_edge xy)⟩]; decide)
  have miss : ¬ F.adj t x := fun e => tf x y t hx hy ht.1.1 ⟨xy,ht.2,e⟩
  have lt : count (Nbr F (B y) t) < count (Nbr F (B x) t) :=
    count_lt (fun _ h => ⟨⟨h.1.1,fun e => miss (e ▸ h.2)⟩,h.2⟩)
      (v := y) ⟨⟨hy,Ne.symm (ne_edge xy)⟩,F.symm ht.2⟩ (fun h => h.1.2 rfl)
  rw [ry _ ⟨ht.1.1,Ne.symm (ne_edge ht.2)⟩,rx _ ht.1] at lt
  omega

theorem apex_three (tf : TriangleFreeOn F Y) (n : count Y = 6) {a}
    (few : count (Nbr F Y a) ≤ 4) : Three F (fun t => Y t ∨ t = a) := by
  let R := Minus Y (Nbr F Y a)
  obtain ⟨D,sub,ind,bip⟩ : ∃ D : Set67, (∀ x, D x → R x) ∧ Independent F D ∧
      Link.Bip F (Minus Y D) := by
    by_cases edge : ∃ x y, R x ∧ R y ∧ F.adj x y
    · obtain ⟨x,y,hx,hy,xy⟩ := edge
      rcases odd_deletion tf n hx.1 hy.1 xy with bx|by'
      · exact ⟨fun t => t = x,fun _ e => e.symm ▸ hx,by rintro _ _ rfl rfl e; exact F.loopless _ e,bx⟩
      · exact ⟨fun t => t = y,fun _ e => e.symm ▸ hy,by rintro _ _ rfl rfl e; exact F.loopless _ e,by'⟩
    refine ⟨R,fun _ h => h,fun x y hx hy e => edge ⟨x,y,hx,hy,e⟩,?_⟩
    exact four_two (fun x y z hx hy hz => tf x y z hx.1 hy.1 hz.1)
      (Nat.le_trans (count_mono fun _ h => Classical.byContradiction fun m => h.2 ⟨h.1,m⟩) few)
  obtain ⟨p,hp⟩ := bip
  let C := fun t => D t ∨ t = a
  have ic : Independent F C := by
    rintro _ _ (hx|rfl) (hy|rfl) e
    · exact ind _ _ hx hy e
    · exact (sub _ hx).2 ⟨(sub _ hx).1,F.symm e⟩
    · exact (sub _ hy).2 ⟨(sub _ hy).1,e⟩
    · exact F.loopless _ e
  have rest (x) (hx : Y x ∨ x = a) (no : ¬ C x) : Minus Y D x :=
    ⟨hx.resolve_right (fun e => no (.inr e)),fun d => no (.inl d)⟩
  refine ⟨fun t => if C t then 2 else if p t then 1 else 0,?_⟩
  intro i j hi hj e eq
  by_cases ai : C i <;> by_cases aj : C j
  · exact ic _ _ ai aj e
  · cases bj : p j <;> simp [ai,aj,bj] at eq
  · cases bi : p i <;> simp [ai,aj,bi] at eq
  · apply hp _ _ (rest _ hi ai) (rest _ hj aj) e
    cases bi : p i <;> cases bj : p j <;> first | rfl | simp [ai,aj,bi,bj] at eq

def Away (F : Host) (Y : Set67) (v : V) : Set67 :=
  Minus (Minus Y (Nbr F Y v)) (fun t => t = v)

/-- At a six-neighbour pivot in a putative counterexample, the three
    nonneighbours form a triangle. Otherwise one position may join N(v)
    at cost three colours and all remaining vertices are independent. -/
theorem six_pivot (k : K4Free F) (core : TenCore F Y) (no : ¬ FourOn F Y)
    {v} (hv : Y v) (six : count (Nbr F Y v) = 6) :
    ∀ x y, Away F Y v x → Away F Y v y → x ≠ y → F.adj x y := by
  let N := Nbr F Y v
  let R := Away F Y v
  have tf : TriangleFreeOn F N := fun x y z hx hy hz => k v x y z hx.2 hy.2 hz.2
  have off (x) (h : R x) : ¬ F.adj v x := fun e => h.1.2 ⟨h.1.1,e⟩
  have n3 : count R = 3 := by
    have sz := size_diff (A := N) (Y := Y) (fun _ h => h.1)
    have vn : Minus Y N v := ⟨hv,fun e => F.loopless _ e.2⟩
    have nr := size_diff (A := fun t => t = v) (Y := Minus Y N) (fun _ e => e.symm ▸ vn)
    rw [count_singleton] at nr
    change count R + 1 = _ at nr
    have := core.1
    change count N = _ at six
    omega
  intro x y hx hy ne
  apply Classical.byContradiction
  intro miss
  obtain ⟨z,hz,xz⟩ := core.2.2.2 x v hx.1.1 hv hx.2 (fun e => off x hx (F.symm e))
  obtain ⟨t,ht,yt⟩ := core.2.2.2 y v hy.1.1 hv hy.2 (fun e => off y hy (F.symm e))
  have arm {u w : V} (hu : R u) (hw : Y w) (e : F.adj u w ∧ ¬ F.adj v w) : R w :=
    ⟨⟨hw,fun a => e.2 a.2⟩,fun eq => by subst w; exact off _ hu (F.symm e.1)⟩
  have rz := arm hx hz xz
  have rt := arm hy ht yt
  have zx := Ne.symm (ne_edge xz.1)
  have zy : z ≠ y := fun e => miss (e ▸ xz.1)
  have only (w) (hw : R w) (xw : w ≠ x) (yw : w ≠ y) : w = z := by
    apply Classical.byContradiction
    intro zw
    let U := fun a => R a ∧ a ≠ w
    have lt := count_lt (S := U) (T := R) (fun _ h => h.1) hw (fun h => h.2 rfl)
    have := triple_size (Y := U) ⟨hx,Ne.symm xw⟩ ⟨hy,Ne.symm yw⟩
      ⟨rz,Ne.symm zw⟩ ne (Ne.symm zx) (Ne.symm zy)
    omega
  have tz := only t rt (fun e => miss (e ▸ F.symm yt.1)) (Ne.symm (ne_edge yt.1))
  subst t
  have few : count (Nbr F N z) ≤ 4 := by
    have max : count (Nbr F Y z) ≤ 6 :=
      Nat.le_of_not_gt fun d => no (seven_pivot k core hz d)
    let A := fun w => w = x ∨ w = y
    have lo := pair_size (Y := A) (.inl rfl) (.inr rfl) ne
    have plus' := count_disjoint_le (S := Nbr F N z) (T := A) (U := Nbr F Y z)
      (fun _ h => ⟨h.1.1,h.2⟩)
      (by rintro _ (rfl|rfl); exact ⟨hx.1.1,F.symm xz.1⟩; exact ⟨hy.1.1,F.symm yt.1⟩)
      (by rintro _ h (rfl|rfl); exact hx.1.2 h.1; exact hy.1.2 h.1)
    omega
  let D := fun w => w = v ∨ w = x ∨ w = y
  have id' : Independent F D := by
    rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) e <;>
      first | exact F.loopless _ e | exact off _ hx e | exact off _ hx (F.symm e)
            | exact off _ hy e | exact off _ hy (F.symm e) | exact miss e | exact miss (F.symm e)
  obtain ⟨c,hc⟩ := apex_three tf six few
  have incl (a) (ha : Minus Y D a) : N a ∨ a = z := by
    by_cases h : N a
    · exact .inl h
    exact .inr (only a ⟨⟨ha.1,h⟩,fun e => ha.2 (.inl e)⟩
      (fun e => ha.2 (.inr (.inl e))) (fun e => ha.2 (.inr (.inr e))))
  exact no (plus id' ⟨c,fun _ _ a b => hc _ _ (incl _ a) (incl _ b)⟩)
end Small

def TightTen (F : Host) (Y : Set67) : Prop :=
  TenCore F Y ∧ (∀ v, Y v → count (Nbr F Y v) ≤ 6) ∧
    ∀ v, Y v → count (Nbr F Y v) = 6 →
      ∀ x y, Away F Y v x → Away F Y v y → x ≠ y → F.adj x y

theorem ten_start {G : Host} (hk : K4Free G)
    (remaining : ∀ Y, TightTen (marked G) Y → Four G Y) :
    ∀ Y : Set67, count Y = 10 → Four G Y := by
  intro Y n
  apply Classical.byContradiction
  intro no
  have k := hk.mono (marked_sub G)
  have core := ten_core hk n no
  have fail : ¬ FourOn (marked G) Y := fun h => no (four_iff.mpr h)
  exact no (remaining Y ⟨core,fun _ hv => Nat.le_of_not_gt fun seven =>
    fail (seven_pivot k core hv seven),fun _ hv six => six_pivot k core fail hv six⟩)

end Erdos151.Order67.Selection32
