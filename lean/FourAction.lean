import FoldAction
namespace Seven.Reduction
open Packet Gaussian

def total (k : Nat) (p : Packet) (b : Int) (x : p.Obj) :=
  p.wt x - 14*b*p.ch x + adjust k b

structure FourAction (k : Nat) (p : Packet) where
  up : Int → p.Obj → p.Obj
  undo : ∀ h x, up (-h) (up h x) = x
  color : ∀ h x, p.sign (up h x) = p.sign x
  charge : ∀ h x, p.ch (up h x) = p.ch x + 4*h
  translate : ∀ b h x, total k p b (up h x) = total k p (b-7*h) x
  finite : ∀ b, Proper (total k p b)

def foldedAction (k : Nat) (hk : k ≤ 2) : FourAction k (Wfold k) where
  up := liftW k
  undo := liftBack k
  color _ _ := rfl
  charge _ _ := rfl
  translate := translateW k
  finite := energyFinite k hk

namespace FourAction
variable {k : Nat} {p q : Packet}
def neg (a : FourAction k p) : FourAction k p.neg :=
  ⟨a.up,a.undo,fun h x => congrArg Bool.not (a.color h x),a.charge,a.translate,a.finite⟩
def plus (a : FourAction k p) (c : FourAction k q) : FourAction k (p.plus q) where
  up h := Sum.map (a.up h) (c.up h)
  undo := by intro h x; cases x <;> simp [a.undo,c.undo]
  color := by intro h x; cases x with
    | inl x => exact a.color h x
    | inr x => exact c.color h x
  charge := by intro h x; cases x with
    | inl x => exact a.charge h x
    | inr x => exact c.charge h x
  translate := by intro b h x; cases x with
    | inl x => exact a.translate b h x
    | inr x => exact c.translate b h x
  finite := by
    intro b
    have e : total k (p.plus q) b = Sum.elim (total k p b) (total k q b) := by
      funext x; cases x <;> rfl
    rw [e]; exact (a.finite b).union (c.finite b)
def right (a : FourAction k p) (hq : Proper q.wt) (z : ∀ x, q.ch x = 0) :
    FourAction k (p.times q) := by
  have e (b : Int) (x : (p.times q).Obj) :
      total k (p.times q) b x = total k p b x.1 + q.wt x.2 := by
    unfold total
    change p.wt x.1+q.wt x.2-14*b*(p.ch x.1+q.ch x.2)+_ = _
    rw [z,Int.add_zero]; omega
  refine ⟨fun h x => (a.up h x.1,x.2),?_,?_,?_,?_,?_⟩
  · intro h x; rw [a.undo]
  · intro h x; exact congrArg (fun t => xor t (q.sign x.2)) (a.color h x.1)
  · intro h x
    change p.ch (a.up h x.1)+q.ch x.2=p.ch x.1+q.ch x.2+4*h
    rw [a.charge]; omega
  · intro b h x
    rw [e,e]
    exact congrArg (·+q.wt x.2) (a.translate b h x.1)
  · intro b
    rw [funext (e b)]
    exact (a.finite b).add hq

structure GridData (k : Nat) where
  u : Nodes
  m : u.M=7
  d : u.d=4
  H : u.H=11+(k:Int)
  bounded : ∀ i : Int, 0 ≤ i → i < u.d → u.potential i ≤ 100

noncomputable def asFamily (a : FourAction k p) (g : GridData k) : Gaussian.Family p.Obj where
  u := g.u
  M := g.m
  dpos := by rw [g.d]; decide
  col := p.sign
  l := p.ch
  e := total k p
  proper := a.finite
  low := Classical.choose (a.finite 0).1
  floor := Classical.choose_spec (a.finite 0).1
  affine := by
    intro b x
    rw [g.d,g.H]; unfold total adjust
    grind
  up := a.up
  undo := a.undo
  raise := by intro h x; rw [g.d]; exact a.charge h x
  translate := a.translate
  parity := by
    intro h x; rw [a.color,g.d]
    have e : decide (((4:Nat):Int)*h%2=1)=false := by simp; omega
    rw [e]; cases p.sign x <;> rfl
  cap := 100
  bounded := g.bounded
end FourAction
end Seven.Reduction
