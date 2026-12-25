import ActualNodes
import StripDerivative
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Concrete
variable {p q r s : Packet}

def beside (p q : Packet) (h : ∀ x, q.ch x=0) :
    Iso (p.times q).marked (p.marked.times q) where
  f x := (⟨x.1.1,⟨x.2.val,by
    have t := x.2.isLt
    change x.2.val < (p.ch x.1.1+q.ch x.1.2).natAbs at t
    rw [h,Int.add_zero] at t; exact t⟩⟩,x.1.2)
  g y := ⟨(y.1.1,y.2),⟨y.1.2.val,by
    change y.1.2.val < (p.ch y.1.1+q.ch y.2).natAbs
    rw [h,Int.add_zero]; exact y.1.2.isLt⟩⟩
  gf _ := rfl
  fg _ := rfl
  color := by
    rintro ⟨⟨x,y⟩,i⟩
    change xor (xor (p.sign x) (q.sign y)) (decide (p.ch x+q.ch y<0)) =
      xor (xor (p.sign x) (decide (p.ch x<0))) (q.sign y)
    rw [h,Int.add_zero]
    cases p.sign x <;> cases q.sign y <;> cases decide (p.ch x<0) <;> rfl
  cost _ := rfl
  deg x := by change (0:Int)=0+q.ch x.1.2; rw [h]; rfl

def fourWay (p q r s : Packet) :
    Iso ((p.plus q).times (r.times s)) ((p.times (r.times s)).plus (q.times (r.times s))) :=
  ((commute _ _).thenIso (distribute _ _ _)).thenIso ((commute _ _).join (commute _ _))

noncomputable def trim {u v : Packet} (m : Rel p r) (b : Rel q one)
    (hp : Proper p.wt) (hq : Proper q.wt) (hr : Proper r.wt)
    (e : Iso u (q.times p)) (d : Iso v r) : Rel u v :=
  transport e d (through (transport (idIso _) (unit _).rev (timesRel b p)) m (hq.add hp) hp hr)

structure LogTerm (p : Packet) (a : UnitMatch (passive p)) (r : Packet) where
  finite : Proper r.wt
  link : Rel (p.marked.times a.inv) r

namespace LogTerm
variable {a : UnitMatch (passive p)} {b : UnitMatch (passive q)}
noncomputable def prod (x : LogTerm p a r) (y : LogTerm q b s) :
    LogTerm (p.times q) (a.prod b) (r.plus s) := by
  have hp := markedProper (p:=p) a.finiteP
  have hq := markedProper (p:=q) b.finiteP
  let e := UnitMatch.reorder p.marked (passive q) a.inv b.inv
  let f := UnitMatch.reorder (passive p) q.marked a.inv b.inv
  have l := trim x.link b.rel (hp.add a.finite) (b.finiteP.add b.finite) x.finite
    (e.thenIso (commute _ _)) (idIso _)
  have m := trim y.link a.rel (hq.add b.finite) (a.finiteP.add a.finite) y.finite f (idIso _)
  let i := a.inv.times b.inv
  have hi := a.finite.add b.finite
  have hf : Proper (factors p q).wt := (hp.add b.finiteP).union (a.finiteP.add hq)
  have hr := x.finite.union y.finite
  exact ⟨hr,through (timesRel (swapRel (leibniz p q)) i)
    (transport (fourWay _ _ _ _) (idIso _) (parallelRel l m))
    ((markedProper (p:=p.times q) (a.finiteP.add b.finiteP)).add hi) (hf.add hi) hr⟩
end LogTerm

theorem outsideFinite (k j : Nat) : Proper (Spec.outside (k:=k) (j:=j)).wt :=
  (valueProper k j).offset _
def sector (k j i : Nat) (hi : i<7) (e : ((i:Int)+Shift.eta k j)%7=5) :
    Iso (Spec.outside (k:=k) (j:=j)) (Quint.Rows7.diagrams i) := by
  have h (p : Rows) : (2*(p.size:Int)+Shift.pent j+2*k*j)%14=10 ↔ p.size%7=i := by
    rw [sectionOf]
    have u := Int.emod_add_mul_ediv ((i:Int)+Shift.eta k j) 7
    have v := Int.emod_add_mul_ediv ((p.size:Int)+Shift.eta k j) 7
    constructor
    · intro g
      have z : (p.size:Int) = i+7*(((p.size:Int)+Shift.eta k j)/7-((i:Int)+Shift.eta k j)/7) := by omega
      omega
    · intro g
      have z : (p.size:Int)+Shift.eta k j =
          5+7*((p.size:Int)/7+((i:Int)+Shift.eta k j)/7) := by omega
      omega
  exact ⟨fun x => ⟨x.val,(h x.val).mp x.property⟩,fun y => ⟨y.val,(h y.val).mpr y.property⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,Spec.outsideWeight,fun _ => rfl⟩

noncomputable def moveOut {k j : Nat} (t : Spec k j) (i : Nat)
    (hi : i<7) (e : ((i:Int)+Shift.eta k j)%7=5) :
    Iso t.summand.marked ((Quint.Rows7.diagrams i).times (t.numerator.marked.times t.denom.inv)) :=
  (((beside _ _ t.staticZero).thenIso (assoc _ _ _).rev).thenIso (commute _ _)).thenIso
    ((sector k j i hi e).tensor (idIso _))
end Seven.Reduction.Kernel
