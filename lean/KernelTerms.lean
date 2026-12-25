import KernelUnits
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian
structure Spec (k j : Nat) where
  a : Int
  c : Int
  d : Int
  e : Int
  sum : a+c+d+e=11+k
  units : valid (a-j) ∧ valid (c-j) ∧ valid (d-j) ∧ valid (e-j)

namespace Spec
variable {k j : Nat} (s : Spec k j)
abbrev numerator := V s.a s.c s.d s.e
abbrev atNode (b : Int) := L s.a s.c s.d s.e b
noncomputable def denom := unitL s.a s.c s.d s.e j s.units
abbrev outside := offset (value k j) (adjust k j)
noncomputable abbrev staticPart := s.denom.inv.times (outside (k:=k) (j:=j))
noncomputable abbrev summand := s.numerator.times s.staticPart

theorem outsideWeight (x : (value k j).Obj) :
    (outside (k:=k) (j:=j)).wt x = 2*(x.val.size:Int) := by
  change 2*((x.val.size:Int)+Shift.eta k j)+adjust k j=_
  unfold Shift.eta adjust; grind
theorem staticZero (x : s.staticPart.Obj) : s.staticPart.ch x=0 := by
  change s.denom.inv.ch x.1+0=0
  rw [s.denom.zero]; rfl

noncomputable def acts : FourAction k s.summand :=
  (action k _ _ _ _ s.sum).right (s.denom.finite.add ((valueProper _ _).offset _)) s.staticZero

noncomputable def layer (b : Int) :
    Iso (s.summand.eval (14*b)) (offset ((s.atNode b).times s.staticPart) (-(adjust k b))) where
  f := id
  g := id
  gf _ := rfl
  fg _ := rfl
  color _ := rfl
  cost x := by
    have t := (sampleIso k _ _ _ _ s.sum b).cost x.1
    change s.numerator.wt x.1-14*b*s.numerator.ch x.1 =
      (s.atNode b).wt x.1+ -(adjust k b) at t
    change s.numerator.wt x.1+s.staticPart.wt x.2-14*b*(s.numerator.ch x.1+s.staticPart.ch x.2) =
      (s.atNode b).wt x.1+s.staticPart.wt x.2+ -(adjust k b)
    rw [s.staticZero,Int.add_zero]; omega
  deg x := by
    change (0:Int)=0+s.staticPart.ch x.2
    rw [s.staticZero]; rfl

noncomputable def diagonal : Rel (s.summand.eval (14*j)) (value k j) := by
  let p := s.atNode j
  let q := s.denom.inv
  let v := value k j
  let a := (s.layer j)
  let w := ((p.times q).times v)
  have f : Iso (s.summand.eval (14*j)) w := by
    apply a.thenIso
    refine ⟨fun x => ((x.1,x.2.1),x.2.2),fun x => (x.1.1,x.1.2,x.2),fun _ => rfl,
      fun _ => rfl,fun _ => (Bool.xor_assoc _ _ _).symm,?_,fun _ => (Int.add_assoc _ _ _).symm⟩
    intro x
    change p.wt x.1+(q.wt x.2.1+(v.wt x.2.2+adjust k j))+ -(adjust k j) =
      p.wt x.1+q.wt x.2.1+v.wt x.2.2
    omega
  exact transport f (unit v).rev (timesRel s.denom.rel v)

noncomputable def away (b : Int) (h : b=s.a ∨ b=s.c ∨ b=s.d ∨ b=s.e) :
    Cancel (s.summand.eval (14*b)) := by
  let m := spectator (vanish _ _ _ _ _ h) s.staticPart
  apply (s.layer b).pull
  exact ⟨m.toMatch,fun x => congrArg (·+ -(adjust k b)) (m.weight x),m.charge⟩
end Spec
end Seven.Reduction.Kernel
