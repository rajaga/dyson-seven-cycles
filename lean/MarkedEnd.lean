import Six
namespace Seven.Exit.Concrete
open Packet Wiring Quint.Rows7 Gaussian
abbrev ell (a : Quint.A) := (normalized a.val).marked.times (invX a)
abbrev markedD (a : Quint.A) := (diagrams 5).times (ell a)
theorem markedDFinite (a : Quint.A) : Proper (markedD a).wt := by
  have h : Proper (diagrams 5).wt := by
    apply Reduction.smaller Reduction.ordinaryProper (fun x => x.val) _ 0
    · intro x; change (x.val.size:Int) ≤ 2*(x.val.size:Int)+0; omega
    · intro x y g; exact Subtype.ext g
  exact h.add ((markedProper (p:=normalized a.val) (proper a.val)).add (invProper a))

def markIndex (k : Key) : Quint.A :=
  if k.1=11 then x1 else if k.1=12 then x2 else x3
abbrev Marked (N : Nat) (k : Key) :=
  {x : (markedD (markIndex k)).Obj // (markedD (markIndex k)).wt x=2*(N:Int)}
def markSign (N : Nat) (k : Key) (x : Marked N k) := (markedD (markIndex k)).sign x.val
theorem markListed (N : Nat) (k : Key) : Listed (Marked N k) :=
  (markedDFinite _).slice _

abbrev GoalRows (N : Nat) := RemainingSix (Exit.paint N (hue N (markSign N)))
noncomputable def finish {N : Nat} (m : GoalRows N) : Diagram.Remaining N :=
  assemble (certificate N (markSign N) (markListed N) m)

theorem seven {n : Nat} (m : GoalRows (7*n+5)) (p : Diagram (7*n+5)) :
    (Diagram.action (finish m) p 1).residue.val = (p.residue.val+1)%7 ∧
    ∀ k, Diagram.action (finish m) p k = p ↔ 7 ∣ k :=
  Diagram.seven _ _
end Seven.Exit.Concrete
