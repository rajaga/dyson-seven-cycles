import Attached
namespace Seven.Exit.Concrete
open Packet Wiring Quint.Rows7
abbrev Actual (N : Nat) := live (B:=Marked N) N
abbrev actualSign (N : Nat) := Exit.paint N (hue N (markSign N))
abbrev Board (N : Nat) := Port (Actual N)
abbrev Wt (N : Nat) (p : Packet) := {x : p.Obj // p.wt x=2*(N:Int)}

structure Readout (N : Nat) (p : Packet) (t : Terms) where
  f : Board N t → Wt N p
  g : Wt N p → Board N t
  gf : ∀ x, g (f x)=x
  fg : ∀ x, f (g x)=x
  color : ∀ x, shade (actualSign N) t x=p.sign (f x).val
namespace Readout
variable {N : Nat} {p q : Packet} {t u : Terms}
def close (a : Readout N p t) (m : Cancel p) : Closed (actualSign N) t := by
  let r : Wt N p → Wt N p := fun x => ⟨m.mate x.val,(m.weight _).trans x.property⟩
  have back (x) : r (r x)=x := Subtype.ext (m.back x.val)
  refine ⟨fun x => a.g (r (a.f x)),?_,?_⟩
  · intro x; rw [a.fg,back,a.gf]
  · intro x; rw [a.color,a.color,a.fg]; exact m.flip _

def join (a : Readout N p t) (b : Readout N q u) : Readout N (p.plus q) (t++u) := by
  let d := p.plus q
  let X := Sum (Board N t) (Board N u)
  let f : X → Wt N d
    | .inl x => ⟨.inl (a.f x).val,(a.f x).property⟩
    | .inr x => ⟨.inr (b.f x).val,(b.f x).property⟩
  let g : Wt N d → X
    | ⟨.inl x,h⟩ => .inl (a.g ⟨x,h⟩)
    | ⟨.inr x,h⟩ => .inr (b.g ⟨x,h⟩)
  have gf (x) : g (f x)=x := by cases x <;> simp [g,f,a.gf,b.gf]
  have fg (x) : f (g x)=x := by
    rcases x with ⟨x|x,h⟩
    · exact congrArg (fun y : Wt N p => (⟨.inl y.val,y.property⟩ : Wt N d)) (a.fg ⟨x,h⟩)
    · exact congrArg (fun y : Wt N q => (⟨.inr y.val,y.property⟩ : Wt N d)) (b.fg ⟨x,h⟩)
  refine ⟨fun x => f (Split.g t u x),fun x => Split.f t u (g x),?_,?_,?_⟩
  · intro x; rw [gf,Split.fg]
  · intro x; rw [Split.gf,fg]
  · intro x
    have h := Split.color (actualSign N) t u (Split.g t u x)
    rw [Split.fg] at h
    rw [h]
    cases Split.g t u x with
    | inl y => exact a.color y
    | inr y => exact b.color y

def transport (a : Readout N p t) (e : Iso q p) : Readout N q t := by
  let v (x : Wt N p) : Wt N q := ⟨e.g x.val,(e.rev.cost x.val).symm.trans x.property⟩
  let w (x : Wt N q) : Wt N p := ⟨e.f x.val,(e.cost x.val).symm.trans x.property⟩
  have vw (x) : v (w x)=x := Subtype.ext (e.gf _)
  have wv (x) : w (v x)=x := Subtype.ext (e.fg _)
  refine ⟨fun x => v (a.f x),fun x => a.g (w x),?_,?_,?_⟩
  · intro x; rw [wv,a.gf]
  · intro x; rw [a.fg,vw]
  · intro x; exact (a.color x).trans (e.rev.color _)

def singleton (s : Bool) (k : Key) (f : Actual N k → Wt N p) (g : Wt N p → Actual N k)
    (gf : ∀ x, g (f x)=x) (fg : ∀ x, f (g x)=x)
    (color : ∀ x, xor s (actualSign N k x)=p.sign (f x).val) :
    Readout N p [(s,k)] := by
  have only (i : Fin [(s,k)].length) : i=0 := by
    have h : i.val < 1 := i.isLt; apply Fin.ext; change i.val=0; omega
  let F : Board N [(s,k)] → Wt N p := fun ⟨i,x⟩ => by
    have h := only i; subst i; exact f x
  refine ⟨F,fun x => ⟨0,g x⟩,?_,?_,?_⟩
  · rintro ⟨i,x⟩; have h := only i; subst i
    exact congrArg (fun y => (⟨0,y⟩ : Board N [(s,k)])) (gf x)
  · intro y; exact fg y
  · rintro ⟨i,x⟩; have h := only i; subst i; exact color x
end Readout
end Seven.Exit.Concrete
