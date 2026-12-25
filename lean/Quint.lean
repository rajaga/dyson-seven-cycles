import Packet
import Shift
namespace Seven.Quint
open Shift Packet
-- Doubled Q exponents. Inputs are the two Jacobi series indices.
abbrev input : Packet where
  Obj := Int × Int
  sign x := color (x.1+x.2)
  wt x := tri x.1+2*x.2*x.2
  ch x := x.1+2*x.2

abbrev short : Packet where
  Obj := Bool × Int
  sign x := x.1
  wt x := if x.1 then pent x.2 else pent (-x.2)
  ch x := 3*x.2+x.1.toNat
abbrev evenEuler : Packet := ⟨Int,color,fun j => 2*pent j,fun _ => 0⟩
abbrev output := short.times evenEuler
abbrev State := Sum input.Obj output.Obj
def pair (r v : Int) : input.Obj := (r-2*v,v)
def back (x : output.Obj) : input.Obj :=
  pair (short.ch x.1) (if x.1.1 then x.1.2-x.2 else x.1.2+x.2)

def forward (r v : Int) : State :=
  if r%3=0 then .inr ((false,r/3),v-r/3)
  else if r%3=1 then .inr ((true,r/3),r/3-v)
  else .inl (pair r (2*(r/3)+1-v))

def go : State → State
  | .inl x => forward (input.ch x) x.2
  | .inr x => .inl (back x)

theorem pairCharge (r v : Int) : input.ch (pair r v) = r := by
  change r-2*v+2*v=r; omega
theorem repack (x : input.Obj) : pair (input.ch x) x.2 = x := by
  rcases x with ⟨u,v⟩
  change (u+2*v-2*v,v) = (u,v)
  rw [Int.add_sub_cancel]

theorem backward (x : output.Obj) : go (.inl (back x)) = .inr x := by
  rcases x with ⟨⟨_|_,n⟩,m⟩ <;>
    simp [go,back,forward,short,pair] <;>
    (repeat first | split | omega | apply And.intro )

theorem invol (x : State) : go (go x) = x := by
  rcases x with x|x
  · let r := input.ch x
    let v := x.2
    change go (forward r v) = .inl x
    rw [← repack x]
    change go (forward r v) = .inl (pair r v)
    unfold forward
    split
    · rename_i h
      change Sum.inl (pair (3*(r/3)+0) (r/3+(v-r/3))) = _
      rw [show 3*(r/3)+0=r by omega,show r/3+(v-r/3)=v by omega]
    split
    · rename_i h
      change Sum.inl (pair (3*(r/3)+1) (r/3-(r/3-v))) = _
      rw [show 3*(r/3)+1=r by omega,show r/3-(r/3-v)=v by omega]
    · rename_i h g
      rw [go,pairCharge,forward,ite_eq_right h,ite_eq_right g]
      change Sum.inl (pair r (2*(r/3)+1-(2*(r/3)+1-v))) = _
      rw [show 2*(r/3)+1-(2*(r/3)+1-v)=v by omega]
  · exact backward x

abbrev board := input.plus output.neg
theorem paired (x : output.Obj) :
    input.sign (back x) = output.sign x ∧ input.wt (back x) = output.wt x ∧
    input.ch (back x) = output.ch x := by
  rcases x with ⟨⟨_|_,n⟩,m⟩ <;>
    simp [back,pair,evenEuler,tri,pent,color] <;>
    (repeat first | apply And.intro | omega | apply Bool.eq_iff_iff.mpr; simp <;> omega | grind)

theorem along (r v : Int) :
    board.sign (forward r v) = !(input.sign (pair r v)) ∧
    board.wt (forward r v) = input.wt (pair r v) ∧
    board.ch (forward r v) = r := by
  unfold forward
  split
  · have h : back ((false,r/3),v-r/3) = pair r v := by
      change pair (3*(r/3)+0) (r/3+(v-r/3)) = _
      rw [show 3*(r/3)+0=r by omega,show r/3+(v-r/3)=v by omega]
    have e := paired ((false,r/3),v-r/3)
    rw [h,pairCharge] at e
    exact ⟨congrArg Bool.not e.1.symm,e.2.1.symm,e.2.2.symm⟩
  split
  · have h : back ((true,r/3),r/3-v) = pair r v := by
      change pair (3*(r/3)+1) (r/3-(r/3-v)) = _
      rw [show 3*(r/3)+1=r by omega,show r/3-(r/3-v)=v by omega]
    have e := paired ((true,r/3),r/3-v)
    rw [h,pairCharge] at e
    exact ⟨congrArg Bool.not e.1.symm,e.2.1.symm,e.2.2.symm⟩
  · let u := 2*(r/3)+1-v
    refine ⟨?_,?_,pairCharge r u⟩
    · change color (r-2*u+u) = !(color (r-2*v+v))
      unfold color u; apply Bool.eq_iff_iff.mpr; simp; omega
    · change tri (r-2*u)+2*u*u = tri (r-2*v)+2*v*v
      have h : r=3*(r/3)+2 := by omega
      unfold tri u; grind

def quintuple : Rel input output where
  mate := go
  back := invol
  flip := by
    rintro (x|x)
    · have h := (along (input.ch x) x.2).1
      rw [repack] at h; exact h
    · exact (paired x).1.trans (Bool.not_not _).symm
  weight := by
    rintro (x|x)
    · have h := (along (input.ch x) x.2).2.1
      rw [repack] at h; exact h
    · exact (paired x).2.1
  charge := by
    rintro (x|x)
    · exact (along (input.ch x) x.2).2.2
    · exact (paired x).2.2
end Seven.Quint
