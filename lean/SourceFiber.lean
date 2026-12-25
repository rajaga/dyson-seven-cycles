import WSource
import Iterate
namespace Seven.Reduction
open Packet Iso Four Gaussian Shift
abbrev fiber (p : Packet) (l : Int) : Packet :=
  ⟨{x : p.Obj // p.ch x=l},fun x => p.sign x.val,fun x => p.wt x.val,fun _ => 0⟩
abbrev point (k : Nat) (l : Int) := (W k l 0).times inverseEuler
abbrev values (k : Nat) := (belowZero k).plus (upper k)
def part (k : Nat) : (values k).Obj → Rows
  | .inl x => x.val.2
  | .inr x => x.2.val

theorem uniqueSlot (k : Nat) (x y : (values k).Obj) (e : (values k).ch x=(values k).ch y)
    (h : part k x=part k y) : x=y := by
  rcases x with ⟨⟨a,p⟩,t⟩|⟨a,⟨p,t⟩⟩ <;> rcases y with ⟨⟨b,q⟩,s⟩|⟨b,⟨q,s⟩⟩
  · change -((a:Int)+1)= -((b:Int)+1) at e
    change p=q at h
    have r : a=b := by omega
    subst b; subst q; rfl
  · change -((a:Int)+1)=(b:Int) at e; omega
  · change (a:Int)= -((b:Int)+1) at e; omega
  · change (a:Int)=(b:Int) at e
    change p=q at h
    have r : a=b := by omega
    subst b; subst q; rfl

theorem eligible (k : Nat) (x : (values k).Obj) :
    (part k x).size%7=5 ∧ (part k x).rank ≤ (k:Int)+7*(values k).ch x := by
  cases x with
  | inl x =>
    have t := x.property
    unfold Rays.lowSet at t
    change x.val.2.size%7=5 ∧ x.val.2.rank ≤ (k:Int)+7*(-((x.val.1:Int)+1))
    omega
  | inr x => exact x.2.property

def locate (k : Nat) (v : Int) (p : Rows)
    (h : p.size%7=5 ∧ p.rank ≤ (k:Int)+7*v) : (values k).Obj :=
  if t : v<0 then .inl ⟨((-v-1).toNat,p),by
    change p.size%7=5 ∧ p.rank ≤ (k:Int)-7*(((-v-1).toNat:Int)+1); omega⟩
  else .inr ⟨v.toNat,⟨p,by
    change p.size%7=5 ∧ p.rank ≤ (k:Int)+7*(v.toNat:Int); omega⟩⟩

theorem found (k : Nat) (v : Int) (p : Rows) (h) :
    (values k).ch (locate k v p h)=v ∧ part k (locate k v p h)=p := by
  unfold locate; split
  · exact ⟨show -(((-v-1).toNat:Int)+1)=v by omega,rfl⟩
  · exact ⟨show (v.toNat:Int)=v by omega,rfl⟩

def write (k : Nat) (l : Int) (x : (point k l).Obj) : (fiber (Wsource k) l).Obj :=
  ⟨(x.1.val.1,locate k (l-x.1.val.1) x.1.val.2 x.1.property,x.2),by
    change x.1.val.1 + ((values k).ch (locate k (l-x.1.val.1) x.1.val.2 x.1.property)+0)=l
    rw [(found _ _ _ _).1]; omega⟩
theorem solveCharge (j v l : Int) (e : j+(v+0)=l) : l-j=v := by omega

def read (k : Nat) (l : Int) (x : (fiber (Wsource k) l).Obj) : (point k l).Obj :=
  (⟨(x.val.1,part k x.val.2.1),by
    have g := eligible k x.val.2.1
    have h : x.val.1+((values k).ch x.val.2.1+0)=l := x.property
    change _ ∧ (part k x.val.2.1).rank ≤ (k:Int)+7*(l-x.val.1)
    rw [solveCharge _ _ _ h]
    exact g⟩,x.val.2.2)

def sourceIso (k : Nat) (l : Int) : Iso (fiber (Wsource k) l) (point k l) where
  f := read k l
  g := write k l
  gf := by
    rintro ⟨⟨j,y,z⟩,h⟩
    change j+((values k).ch y+0)=l at h
    have t := found k (l-j) (part k y) (read k l ⟨(j,y,z),h⟩).1.property
    have e := uniqueSlot k _ y (t.1.trans (solveCharge _ _ _ h)) t.2
    exact Subtype.ext (congrArg (fun u => (j,u,z)) e)
  fg := by
    rintro ⟨⟨⟨j,p⟩,h⟩,z⟩
    exact Prod.ext (Subtype.ext (Prod.ext rfl (found k (l-j) p h).2)) rfl
  color := by
    rintro ⟨⟨j,x|x,z⟩,h⟩ <;> rfl
  cost := by
    rintro ⟨⟨j,x|x,z⟩,h⟩
    · change 7*tri j+(2*(x.val.2.size:Int)+inverseEuler.wt z) =
        7*tri j+2*(x.val.2.size:Int)+0+inverseEuler.wt z
      omega
    · change 7*tri j+(2*(x.2.val.size:Int)+inverseEuler.wt z) =
        7*tri j+2*(x.2.val.size:Int)+0+inverseEuler.wt z
      omega
  deg _ := rfl
end Seven.Reduction
