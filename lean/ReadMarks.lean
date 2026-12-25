import Readout
import Bridge
namespace Seven.Exit.Concrete
open Packet Wiring Quint.Rows7
namespace Readout
variable (N : Nat)
abbrev keyAt (a : Nat) : Key := (a,0,0)
def markedIn (a : Nat) (h : 11 ≤ a ∧ a ≤ 13) (x : Marked N (keyAt a)) : Actual N (keyAt a) :=
  ⟨.inr (.inr ⟨x,by change 7 ≤ a; omega⟩),by change a ≠ 8 ∧ a < 20; omega⟩
def markedOut (a : Nat) (h : 11 ≤ a ∧ a ≤ 13) : Actual N (keyAt a) → Marked N (keyAt a)
  | ⟨.inl (p,t),g⟩ => False.elim (by change valid a p.rank t at g; unfold valid at g; omega)
  | ⟨.inr (.inl x),_⟩ => False.elim (by have b : a<7 := x.property; omega)
  | ⟨.inr (.inr x),_⟩ => x.val
theorem markBack (a : Nat) (h : 11 ≤ a ∧ a ≤ 13) (x : Actual N (keyAt a)) :
    markedIn N a h (markedOut N a h x)=x := by
  rcases x with ⟨⟨p,t⟩|x|x,g⟩
  · change valid a p.rank t at g; unfold valid at g; omega
  · have b : a<7 := x.property; omega
  · rfl

def tagged (a : Nat) (h : 11 ≤ a ∧ a ≤ 13) (s : Bool) :
    Readout N (Normalize.tint s (markedD (markIndex (keyAt a)))) (Wiring.atom s a) := by
  apply singleton (p:=Normalize.tint s (markedD (markIndex (keyAt a)))) s (keyAt a) (markedOut N a h) (markedIn N a h) (markBack N a h)
  · intro x; rfl
  · intro x; rw [← markBack N a h x]; rfl

def pos (a : Nat) (h : 11 ≤ a ∧ a ≤ 13) :
    Readout N (markedD (markIndex (keyAt a))) (Wiring.atom false a) :=
  (tagged N a h false).transport (Differential.Plan.falseTint _)
def neg (a : Nat) (h : 11 ≤ a ∧ a ≤ 13) :
    Readout N (markedD (markIndex (keyAt a))).neg (Wiring.atom true a) :=
  (tagged N a h true).transport (Differential.Plan.trueTint _)

def plainIn (p : Diagram N) : Actual N (keyAt 8) :=
  ⟨.inl (p,0),Or.inl ⟨rfl,rfl⟩⟩
def plainOut : Actual N (keyAt 8) → Diagram N
  | ⟨.inl (p,_),_⟩ => p
  | ⟨.inr _,g⟩ => False.elim (g.1 rfl)
theorem plainBack (x : Actual N (keyAt 8)) : plainIn N (plainOut N x)=x := by
  rcases x with ⟨⟨p,t⟩|x,g⟩
  · change valid 8 p.rank t at g
    have : t=0 := by unfold valid at g; omega
    subst t; rfl
  · exact (g.1 rfl).elim

def plain (h : N%7=5) : Readout N (diagrams 5) (Wiring.atom false 8) := by
  let f (x : Actual N (keyAt 8)) : Wt N (diagrams 5) :=
    let p := plainOut N x
    ⟨⟨p.rows,by rw [p.sizeRows,h]⟩,by change 2*(p.rows.size:Int)=_; rw [p.sizeRows]⟩
  have size (x : Wt N (diagrams 5)) : x.val.val.size=N := by
    have e : 2*(x.val.val.size:Int)=2*(N:Int) := x.property
    omega
  let g (x : Wt N (diagrams 5)) := plainIn N (x.val.val.diagram (size x))
  apply singleton false (keyAt 8) f g
  · intro x
    have b (p : Diagram N) : g (f (plainIn N p))=plainIn N p :=
      congrArg (plainIn N) (Diagram.roundtrip p)
    rw [← plainBack N x]; exact b _
  · intro x; exact Subtype.ext (Subtype.ext (Rows.roundtrip _ (size x)))
  · intro x; rw [← plainBack N x]; rfl

def small (t : Terms) (h : ∀ i : Fin t.length, (t.get i).2.1 < 7) :
    Readout N (Differential.Plan.scaledOut t) t := by
  let p := Differential.Plan.scaledOut t
  let f (x : Board N t) : Wt N p :=
    let y := low N _ (h x.1) x.2
    ⟨(⟨x.1,y.val.1⟩,y.val.2),y.property⟩
  let g (x : Wt N p) : Board N t :=
    ⟨x.val.1.1,includeLow N _ (h x.val.1.1) ⟨(x.val.1.2,x.val.2),x.property⟩⟩
  refine ⟨f,g,?_,fun _ => rfl,?_⟩
  · rintro ⟨i,x⟩
    exact congrArg (fun y => (⟨i,y⟩ : Board N t)) (includeLow_low N _ (h i) x)
  · intro x
    change xor (t.get x.1).1 (Exit.paint N (hue N (markSign N)) _ x.2) = _
    rw [colorLow N (markSign N) _ (h x.1)]
    exact (Bool.xor_assoc _ _ _).symm
end Readout
end Seven.Exit.Concrete
