import FixedReduction
import Attached
namespace Seven.Reduction.Mark
open Packet Gaussian Quint.Rows7
def start (k : Nat) (p : Rows) := (p.rank-(k:Int)+6)/7
theorem iff_start (k : Nat) (p : Rows) (v : Int) :
    start k p ≤ v ↔ p.rank ≤ (k:Int)+7*v := by unfold start; omega

abbrev threshold (k : Nat) : Packet :=
  {diagrams 5 with ch := fun x => start k x.val}
abbrev tail (k : Nat) : Packet where
  Obj := Nat × (threshold k).Obj × inverseEuler.Obj
  wt x := (threshold k).wt x.2.1 + inverseEuler.wt x.2.2
  sign _ := false
  ch x := x.1 + start k x.2.1.val

def rebase (k : Nat) : Iso ((values k).times inverseEuler) (tail k) := by
  let f (x : ((values k).times inverseEuler).Obj) : (tail k).Obj :=
    (((values k).ch x.1-start k (part k x.1)).toNat,⟨part k x.1,(eligible _ _).1⟩,x.2)
  let g (y : (tail k).Obj) : ((values k).times inverseEuler).Obj :=
    (locate k (y.1+start k y.2.1.val) y.2.1.val
      ⟨y.2.1.property,(iff_start _ _ _).mp (by omega)⟩,y.2.2)
  have val (x : (values k).Obj) :
      (((values k).ch x-start k (part k x)).toNat:Int)+start k (part k x)=(values k).ch x := by
    have := (iff_start _ _ _).mpr (eligible k x).2
    omega
  have spec (y : (tail k).Obj) :
      (values k).ch (g y).1 = y.1+start k y.2.1.val ∧ part k (g y).1=y.2.1.val :=
    found k (y.1+start k y.2.1.val) y.2.1.val ⟨y.2.1.property,(iff_start _ _ _).mp (by omega)⟩
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · intro x
    exact Prod.ext (uniqueSlot _ _ _ ((spec (f x)).1.trans (val x.1)) (spec (f x)).2) rfl
  · intro y
    refine Prod.ext ?_ (Prod.ext (Subtype.ext (spec y).2) rfl)
    change ((values k).ch (g y).1-start k (part k (g y).1)).toNat=y.1
    rw [(spec y).1,(spec y).2]; omega
  · rintro ⟨x|x,z⟩ <;> rfl
  · rintro ⟨x|x,z⟩ <;> rfl
  · intro x
    change (values k).ch x.1 + 0 = _
    rw [Int.add_zero]; exact (val _).symm

abbrev raw (k : Nat) := ProductJ.J.times (tail k)
noncomputable def jacobiStep (k : Nat) : Rel (Wsource k) (raw k) :=
  Iso.transport ((Iso.idIso _).tensor (rebase k)) (Iso.idIso _)
    (timesRel (swapRel ProductJ.relation) _)

theorem jProper : Proper ProductJ.J.wt := by
  apply smaller (staircaseProper.add (staircaseProper.add staircaseProper)) id
    (fun _ _ h => h) 21
  rintro ⟨a,b,c⟩
  have h := gapLower 0 a
  have i := gapLower 0 b
  have j := gapLower 0 c
  change (a.n:Int)+a.rest.size+((b.n:Int)+b.rest.size+((c.n:Int)+c.rest.size)) ≤
    14*((Seven.total a.a a.n:Int)+Bit.size b+Bit.size c)+21
  unfold Bit.size; omega

theorem rawSlices (k : Nat) (w l : Int) : Listed (SlotAt (raw k) w l) := by
  let d := ProductJ.J.times ((diagrams 5).times inverseEuler)
  have h : Proper d.wt := jProper.add (Exit.Differential.Plan.dFinite5.add reciprocalProper)
  apply (h.slice w).emb (fun x => ⟨(x.val.1,x.val.2.2),x.property.1⟩)
  rintro ⟨⟨a,n,p,z⟩,_,c⟩ ⟨⟨b,m,q,u⟩,_,e⟩ g
  have eq : (a,p,z)=(b,q,u) := congrArg Subtype.val g
  cases eq
  change ProductJ.J.ch a+((n:Int)+start k p.val)=l at c
  change ProductJ.J.ch a+((m:Int)+start k p.val)=l at e
  have r : n=m := by omega
  subst m; rfl
end Seven.Reduction.Mark
