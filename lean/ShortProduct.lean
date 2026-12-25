import ProductJ
import Residual
import Direct
namespace Seven.Quint
open Packet
abbrev bulk := output.times P2
abbrev rhs := bulk.plus short.neg
abbrev extra := rest.times short

def expose : rhs.Obj → extra.Obj
  | .inl ((x,j),p) => (.inl (j,p),x)
  | .inr x => (.inr (),x)

def pack : extra.Obj → rhs.Obj
  | (.inl (j,p),x) => .inl ((x,j),p)
  | (.inr (),x) => .inr x

noncomputable def shorten : Rel bulk short := by
  apply pullCancel (p:=rhs) (spectator removeEven short) expose pack
  · intro x; cases x <;> rfl
  · rintro ⟨⟨j,p⟩|⟨⟩,x⟩ <;> rfl
  · rintro (⟨⟨x,j⟩,p⟩|x)
    · change xor (xor x.1 (Shift.color j)) false = xor (xor (Shift.color j) false) x.1
      cases x.1 <;> cases Shift.color j <;> rfl
    · change (!x.1) = xor true x.1
      cases x.1 <;> rfl
  · rintro (⟨⟨x,j⟩,p⟩|x)
    · change short.wt x + evenEuler.wt j + P2.wt p = evenEuler.wt j + P2.wt p + short.wt x
      omega
    · change short.wt x = 0+short.wt x
      omega
  · rintro (⟨⟨x,j⟩,p⟩|x)
    · change short.ch x+0+0=0+0+short.ch x
      omega
    · change short.ch x = 0+short.ch x
      omega

noncomputable def shortProduct : Rel (input.times P2) short :=
  Direct.compose (timesRel quintuple P2) (fun y => (back y.1,y.2)) (by intro y; rfl) shorten
end Seven.Quint
