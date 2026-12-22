import Order67G11ActiveFourPay
import Order67Generalisation12LinkReach

/-! A maximal price at a marked edge from an active vertex forces both
common core neighbours to have at least nine marked neighbours. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds G11 G12
open scoped Classical

variable {n s : Nat} {G Q : SimpleGraph (Fin n)} {v y z : Fin n}

def Critical.mapCore (core : Critical G Q) (v : Fin n) (x : Q.neighborSet v) :
    {i // i ∈ markedNbrs G v} :=
  ⟨x.val,mem_filter.mpr ⟨mem_univ _,core.sub x.property⟩⟩

theorem Critical.link_mono (core : Critical G Q) (v : Fin n) (X : SharedRoot G v s)
    (x : Q.neighborSet v) :
    (Q.induce (Q.neighborSet v)).degree x ≤ X.link.degree (core.mapCore v x) := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn (core.mapCore v)
  · intro i hi
    apply (X.link.mem_neighborFinset _ _).mpr
    exact X.extendsG _ _ (core.sub (((Q.induce (Q.neighborSet v)).mem_neighborFinset _ _).mp hi)).1
  · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun a : {i // i ∈ markedNbrs G v} => a.val) h)

theorem Critical.transverse (core : Critical G Q) (v : Fin n) (x : Q.neighborSet v)
    (X : SharedRoot G x.val s) :
    (Q.induce (Q.neighborSet v)).degree x ≤
      X.link.degree (core.mapCore x.val ⟨v, (show Q.Adj v x.val from x.property).symm⟩) := by
  let N := (Q.induce (Q.neighborSet v)).neighborFinset x
  let Y := X.link.neighborFinset (core.mapCore x.val ⟨v,(show Q.Adj v x.val from x.property).symm⟩)
  have s1 : N.image Subtype.val ⊆ Y.image Subtype.val := by
    intro w hw
    obtain ⟨i,mi,rfl⟩ := mem_image.mp hw
    have xi : Q.Adj x.val i.val := ((Q.induce (Q.neighborSet v)).mem_neighborFinset _ _).mp mi
    exact mem_image.mpr ⟨core.mapCore x.val ⟨i.val,xi⟩,
      (X.link.mem_neighborFinset _ _).mpr (X.extendsG _ _ (core.sub i.property).1),rfl⟩
  have h := (card_le_card s1).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective] at h
  simpa [N,Y] using h

theorem Critical.link_lower (core : Critical G Q) (v : Fin n) (x : Q.neighborSet v) :
    2 ≤ (Q.induce (Q.neighborSet v)).degree x := by
  obtain ⟨a,b,ne,va,xa,vb,xb⟩ := core.triangles _ _ x.property
  rw [← card_neighborFinset_eq_degree]
  exact one_lt_card.mpr ⟨⟨a,va⟩,(SimpleGraph.mem_neighborFinset _ _ _).mpr xa,
    ⟨b,vb⟩,(SimpleGraph.mem_neighborFinset _ _ _).mpr xb,
    fun e => ne (congrArg Subtype.val e)⟩

theorem Critical.great_price (core : Critical G Q) (X : ∀ v, SharedRoot G v s)
    (hd : ∀ x, G.degree x ≤ 13) (vy : Q.Adj v y) (vz : Q.Adj v z) (yz : Q.Adj y z)
    (big : markedPrice G X v y = 15) : 9 ≤ G.degree z - bareDegree G z := by
  let R := X v
  let u : Q.neighborSet v := ⟨y,vy⟩
  let a := core.mapCore v u
  have hm : y ∈ markedNbrs G v := a.property
  rw [markedPrice,dif_pos hm] at big
  change 2 * bareDegree G v + ((markedNbrs G v).card - 1 - R.link.degree a) = 15 at big
  have min := (core.link_lower v u).trans (core.link_mono v R u)
  change 2 ≤ R.link.degree a at min
  have hv := active_of_adj vy.symm
  have cap := hd v
  have part := original_partition G v
  have pos := core.positive _ hv
  have bound := core.degree_le v
  have h : G.degree v - bareDegree G v = 8 := by omega
  have degree : R.link.degree a = 2 := by omega
  have q : Q.degree v = 8 := by omega
  let f := fun w => R.iso (core.mapCore v w)
  have inj : Function.Injective f := by
    intro b c e
    exact Subtype.ext (congrArg (fun i : {r // r ∈ markedNbrs G v} => i.val) (R.iso.injective e))
  have sub (b c : Q.neighborSet v) (e : Q.Adj b.val c.val) : R.F.Adj (f b) (f c) :=
    R.iso.map_adj_iff.mpr (R.extendsG _ _ (core.sub e).1)
  have bad : ¬DegreeEight.NearBipartite R.F := by
    rintro ⟨c,b,d,mono⟩
    have sur : Function.Surjective f := by
      refine ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,?_⟩).2
      rw [Q.card_neighborSet_eq_degree,q,Fintype.card_fin,marked_degree_eq,h]
    obtain ⟨b,rfl⟩ := sur b
    obtain ⟨d,rfl⟩ := sur d
    refine core.not_near hv ⟨c ∘ f,b,d,?_⟩
    intro i j e same
    rcases mono _ _ (sub _ _ e) same with ⟨w,t⟩|⟨w,t⟩
    · exact Or.inl ⟨inj w,inj t⟩
    exact Or.inr ⟨inj w,inj t⟩
  have d2 : R.F.degree (f u) = 2 := (R.iso.degree_eq a).trans degree
  have size : Fintype.card (Fin (markedDegree (labelOriginal G) v)) = 8 := by
    rw [Fintype.card_fin,marked_degree_eq,h]
  have nr : (R.F.neighborFinset (f u)).card = 2 := by
    rw [card_neighborFinset_eq_degree,d2]
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp nr
  have row (w) : R.F.Adj (f u) w ↔ w=i ∨ w=j := by
    rw [← mem_neighborFinset,eq];simp
  obtain ⟨large,sees⟩ := degree_two_sees size R.tri
    (diameter_two_of_maximal R.tri R.sat) bad ij row
  have len : R.I.card = 4 := by
    have upper := core.cover_ge_four hv R
    have bnd := triangle_free_link_degrees R.F R.tri R.mx i
    have eqi : R.I.card = R.A.card := by rw [R.image_eq,card_map]
    omega
  obtain ⟨b,c,ne,db,dc⟩ := core.degree_four_pair hv R h len
  have sees' (t : Q.neighborSet v) (dt : 4 ≤ (Q.induce (Q.neighborSet v)).degree t) :
      f t ∈ R.F.neighborFinset (f u) := by
    rw [mem_neighborFinset]
    apply sees
    unfold f
    rw [R.iso.degree_eq]
    exact dt.trans (core.link_mono v R t)
  have all : ({f b,f c} : Finset _) = R.F.neighborFinset (f u) := by
    refine eq_of_subset_of_card_le (insert_subset (sees' b db) (singleton_subset_iff.mpr (sees' c dc))) ?_
    rw [nr];simp [inj.ne ne]
  let w : Q.neighborSet v := ⟨z,vz⟩
  have wz : f w ∈ R.F.neighborFinset (f u) := (R.F.mem_neighborFinset _ _).mpr (sub u w yz)
  rw [← all,mem_insert,mem_singleton] at wz
  change 9 ≤ G.degree w.val - bareDegree G w.val
  rcases wz with e|e
  · rw [inj e]; exact core.link_heavy q b db
  rw [inj e];exact core.link_heavy q c dc

#print axioms Critical.great_price
end Erdos151.Order67.G11Core
