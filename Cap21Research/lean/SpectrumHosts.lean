import SpectrumAttach

/-! The merged lists preserve every weighted sample sum. The first host
    is common to the summands, so its full mass and ceiling are retained. -/
namespace Erdos151.Cap21.Limit.Spectrum
open Erdos151.Adaptive Erdos151.Adaptive.Trial
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open LiveCell Role

variable {L R : Profile} {U V : Entries} {n : ℕ} {D E : ℤ} {z : CutRow}

theorem sum_append (L R : Profile) (f : Sample → ℤ) :
    ws (L++R) f = ws L f + ws R f := by simp [ws]

theorem side_sum (L R : Profile) (U V : Entries) (i : Bool) (f : Sample → ℤ) :
    ws (terminalSide (L++R) (tags (join L U V)) i) f =
      ws (terminalSide L (tags U) i) f + ws (terminalSide R (tags V) i) f := by
  simp [terminalSide,tags_join,ws,Function.comp_def,shift,Tag.degree]
  ring

theorem host_sum (L R : Profile) (U V : Entries) (f : Sample → ℤ) :
    ws (withTags (L++R) (tags (join L U V))) f =
      ws (withTags L (tags U)) f + ws (withTags R (tags V)) f := by
  simp only [withTags,sum_append,side_sum,List.filter_append]
  ring

theorem host_all (L R : Profile) (U V : Entries) (p : ℕ × Sample → Bool)
    (a : (withTags L (tags U)).all p) (b : (withTags R (tags V)).all p) :
    (withTags (L++R) (tags (join L U V))).all p := by
  simp [withTags,terminalSide,tags_join,Function.comp_def,shift,Tag.degree] at a b ⊢
  grind

theorem feasible_join
    (a : feasible n D (withTags L (tags U))) (b : feasible n E (withTags R (tags V))) :
    feasible n (D+E) (withTags (L++R) (tags (join L U V))) := by
  simp only [feasible,count,host_sum,mul_add,List.all_eq_true,decide_eq_true_eq] at a b ⊢
  obtain ⟨da,va,sa,pa,la,ia,xa,ya,ba,ma,ua,za,aa,ca,fa,ga,ha,ra,ea,ta,ka⟩ := a
  obtain ⟨db,vb,sb,pb,lb,ib,xb,yb,bb,mb,ub,zb,ab,cb,fb,gb,hb,rb,eb,tb,kb⟩ := b
  refine ⟨add_pos da db,?_,congrArg₂ (·+·) sa sb,congrArg₂ (·+·) pa pb,congrArg₂ (·+·) la lb,
    congrArg₂ (·+·) ia ib,congrArg₂ (·+·) xa xb,congrArg₂ (·+·) ya yb,by rw [ba,bb,add_zero],
    by rw [ma,mb,add_zero],by rw [ua,ub,add_zero],add_nonneg za zb,add_nonneg aa ab,
    add_nonneg ca cb,add_le_add fa fb,add_nonneg ga gb,add_nonneg ha hb,
    add_le_add ra rb,add_le_add ea eb,add_le_add ta tb,?_⟩
  · have ok := host_all L R U V (fun x => decide x.2.ok)
      (List.all_eq_true.mpr (fun u hu => decide_eq_true (va u hu)))
      (List.all_eq_true.mpr (fun u hu => decide_eq_true (vb u hu)))
    exact fun u hu => of_decide_eq_true (List.all_eq_true.mp ok u hu)
  · intro r hr
    obtain ⟨c,t,s,w⟩ := ka r hr
    obtain ⟨c',t',s',w'⟩ := kb r hr
    simp only [cut,host_sum,mul_add]
    exact ⟨add_le_add c c',add_le_add t t',add_le_add s s',add_le_add w w'⟩

theorem side_join {i : Bool}
    (a : jointSide n D (terminalSide L (tags U) i))
    (b : jointSide n E (terminalSide R (tags V) i)) :
    jointSide n (D+E) (terminalSide (L++R) (tags (join L U V)) i) := by
  simp only [jointSide,count,side_sum,mul_add] at a b ⊢
  exact ⟨congrArg₂ (·+·) a.1 b.1,congrArg₂ (·+·) a.2.1 b.2.1,
    dvd_add a.2.2.1 b.2.2.1,add_nonneg a.2.2.2 b.2.2.2⟩

theorem first_append (a : firstUnit D L z) (b : firstUnit E R z) :
    firstUnit (D+E) (L++R) z := by
  simp only [firstUnit,firstMass,sum_append,List.all_append,Bool.and_eq_true] at a b ⊢
  exact ⟨add_le_add a.1 b.1,a.2,b.2⟩

theorem joint_join (a : joint n D L (tags U)) (b : joint n E R (tags V))
    (first : firstUnit (D+E) (L++R) z) :
    joint n (D+E) (L++R) (tags (join L U V)) := by
  obtain ⟨al,fl,tl,pl,_,l,r⟩ := a
  obtain ⟨ar,fr,tr,pr,_,l',r'⟩ := b
  refine ⟨?_,feasible_join fl fr,?_,?_,first.initialMax (add_pos fl.1 fr.1),
    side_join l l',side_join r r'⟩
  · exact (List.all_append ..).trans (Bool.and_eq_true_iff.mpr ⟨al,ar⟩)
  · change attached (stayRows (L++R)) _
    rw [tags_join,stay_append]
    exact attached_append (A:=stayRows L) (B:=stayRows R) tl tr
  · simp only [Trial.parity,hostSum,sum_append] at pl pr ⊢
    obtain ⟨a,b,c,d,e,f⟩ := pl
    obtain ⟨g,h,i,j,k,l⟩ := pr
    exact ⟨dvd_add a g,dvd_add b h,dvd_add c i,dvd_add d j,dvd_add e k,dvd_add f l⟩

#print axioms feasible_join
#print axioms first_append
#print axioms joint_join
end Erdos151.Cap21.Limit.Spectrum
