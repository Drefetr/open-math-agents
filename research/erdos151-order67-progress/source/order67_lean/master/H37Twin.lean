import order67_lean.master.H37Frame

/-! The two extra incidences from users seeing both anchors strengthen the
lower bound at a saturated zero. -/
namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
variable {G : Host} {x a b c p q r i : V}

theorem Frame.pay (h : Frame G x a b c p q r) :
    (count (double35 G x) : Int) + 2 ≤ mass G (users G x a) (anchors G x a) +
      ((Reduction.bareDegree G a:Int) - highBare G a) := by
  have many := many_users h.f.cap h.d h.ha
  apply Int.le_trans (Int.add_le_add (Int.ofNat_le.mpr many)
    (show (2 : Int) ≤ count (twin G a q r) from Int.ofNat_le.mpr h.spread.2))
  change _ ≤ _ + ((count (Reduction.Bare G a):Int) -
    count (fun i => Reduction.Bare G a i ∧ high G i))
  unfold mass
  rw [← indicator,← indicator,← indicator,← indicator,← total_sub,← total_add,← total_add]
  apply Exterior41.total_le
  intro i
  by_cases t : twin G a q r i
  · have u := h.twinUser t
    have m : count (fun j => j=q) + count (fun j => j=r) ≤ into G (anchors G x a) i :=
      count_disjoint_le (fun _ he => he.symm ▸ And.intro ⟨h.xq,G.symm h.qa⟩ t.2.1)
        (fun _ he => he.symm ▸ And.intro ⟨h.xr,G.symm h.ra⟩ t.2.2)
        (fun _ e w => h.diff (e.symm.trans w))
    rw [count_singleton,count_singleton] at m
    have nb : ¬ Reduction.Bare G a i := fun e => e.2 t.1.2
    simp [keep,u,t,nb]
    omega
  rw [show keep (twin G a q r i) 1 = 0 by simp [keep,t],Int.add_zero]
  by_cases u : users G x a i
  · have low := (user_off u).1
    rcases u.1.2 with bare|⟨j,z,e⟩
    · simp [keep,u,low,bare]
    have pay := first_hit z e
    simp only [keep,if_pos u,low,and_false,if_false]
    split <;> omega
  by_cases v : Reduction.Bare G a i <;> by_cases w : high G i <;> simp [keep,v,w,u]

theorem frame_of (f : Facts G) (d : Reduction.bareDegree G x = 12)
    (k : 8 ≤ count (double35 G x)) (ha : zeros G x a) (hb : zeros G x b)
    (hc : zeros G x c) (tri : Reduction.Tri G a b c) (act : active G a)
    (sat : degree G a ≤ highBare G a + count (double35 G x) + 4) : ∃ p q r, Frame G x a b c p q r := by
  obtain ⟨p,hp,hcp⟩ := Busy35.contacts f.cap d hb hc tri.rotate
  obtain ⟨q,hq,haq⟩ := Busy35.contacts f.cap d hc ha tri.rotate.rotate
  obtain ⟨r,hr,hbr⟩ := Busy35.contacts f.cap d ha hb tri
  exact ⟨p,q,r,f,act,d,k,ha,hb,hc,tri,sat,hp.1,hq.1,hr.1,G.symm hp.2,G.symm hcp,
    G.symm hq.2,G.symm haq,G.symm hr.2,G.symm hbr⟩

theorem degree_lb (f : Facts G) (d : Reduction.bareDegree G x = 12)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c)
    (tri : Reduction.Tri G a b c) :
    highBare G a + count (double35 G x) + 4 ≤ degree G a := by
  obtain ⟨q,hq,haq⟩ := Busy35.contacts f.cap d hc ha tri.rotate.rotate
  obtain ⟨r,hr,hbr⟩ := Busy35.contacts f.cap d ha hb tri
  have diff : q ≠ r := fun e => f.free q a b c (G.symm haq) (e.symm ▸ G.symm hbr)
    (G.symm hq.2) tri
  let H := fun i => Reduction.Bare G a i ∧ high G i
  let U := fun i => users G x a i ∨ core b c q r i
  have cnt : count (core b c q r) = 4 := by
    have bc : b ≠ c := fun e => G.loopless _ (e ▸ tri.2.1)
    have dis : ∀ i, pair b c i → ¬ pair q r i := by
      rintro _ (rfl|rfl) (rfl|rfl)
      · exact hb.2.1 hq.1.1
      · exact hb.2.1 hr.1.1
      · exact hc.2.1 hq.1.1
      exact hc.2.1 hr.1.1
    unfold core
    rw [sumOr dis,pairCount bc,pairCount diff]
  have du : count U = count (users G x a) + 4 := by
    have dis : ∀ i, users G x a i → ¬ core b c q r i := by
      rintro i u ((rfl|rfl)|(rfl|rfl))
      · exact (user_off u).2.2 hb
      · exact (user_off u).2.2 hc
      · exact (user_off u).2.1 hq.1.1
      exact (user_off u).2.1 hr.1.1
    unfold U
    rw [sumOr dis,cnt]
  have cm (i) (h : core b c q r i) : (marked G).adj a i := by
    rcases h with (rfl|rfl)|(rfl|rfl)
    · exact tri.mark
    · exact (marked G).symm tri.rotate.rotate.mark
    · exact ⟨haq,c,tri.2.2,hq.2⟩
    exact ⟨hr.2,b,G.symm tri.1,hbr⟩
  have le : highBare G a + count U ≤ degree G a := by
    apply count_disjoint_le (fun _ h => h.1.1) (fun i h => h.elim (fun u => u.1.1) (fun e => (cm i e).1))
    rintro i hi (u|e)
    · exact (user_off u).1 hi.2
    exact hi.1.2 (cm i e).2
  have := many_users f.cap d ha
  omega

end Erdos151.Order67.Master.H37
