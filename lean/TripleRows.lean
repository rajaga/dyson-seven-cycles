import SectionRows
import ProductJ
namespace Seven.Quint.Rows7
open Packet Shift Cross
abbrev xyz := (X 1).times ((X 2).times (X 3))
abbrev triple (i : Fin 6) := (rowPacket i).times xyz
abbrev part (i : Fin 6) (t : Int) (s : Bool) : Packet :=
  ⟨{p : Rows // (t+2*(p.size:Int))%14=2*((i.val:Int)+1)},fun _ => s,
   fun p => 2*(p.val.size:Int),fun _ => 0⟩
abbrev mid (i : Fin 6) := ({largeE with wt := fun n => 4+largeE.wt n} : Packet).times
  ((part i 4 true).times xyz)
abbrev other (i : Fin 6) (a : A) :=
  (part i (off a.val) (color (a.val-1))).times
    ((X (next a.val)).times (X (next (next a.val))))
abbrev left (i : Fin 6) := (mid i).plus (family (fun a : A => (before a.val).times (other i a)))
abbrev right (i : Fin 6) := (mid i).plus (family (fun a : A => (afterX a.val).times (other i a)))

def convertRow (i : Fin 6) : Rel (left i) (right i) :=
  parallelRel (reflRel _) (familyRel (fun a : A => timesRel (sectionMatch a) (other i a)))

abbrev T := Int × Int × Int
def arrange (a : Int) (x : T) : T :=
  if a=1 then x else if a=2 then (x.2.2,x.1,x.2.1) else (x.2.1,x.2.2,x.1)
def arrangeBack (a : Int) (x : T) : T :=
  if a=1 then x else if a=2 then (x.2.1,x.2.2,x.1) else (x.2.2,x.1,x.2.1)
theorem fwd (a : Int) (x : T) : arrange a (arrangeBack a x)=x := by
  unfold arrange arrangeBack; split <;> first | rfl | split <;> rfl
theorem rev (a : Int) (x : T) : arrangeBack a (arrange a x)=x := by
  unfold arrange arrangeBack; split <;> first | rfl | split <;> rfl

theorem permWt (a : A) (j k l : Int) : xyz.wt (arrange a.val (j,k,l)) =
    (X a.val).wt j + ((X (next a.val)).wt k + (X (next (next a.val))).wt l) := by
  have h := a.property
  rcases show a.val=1 ∨ a.val=2 ∨ a.val=3 by omega with e|e|e <;> rw [e]
  · rfl
  · change (X 1).wt l+((X 2).wt j+(X 3).wt k) = (X 2).wt j+((X 3).wt k+(X 1).wt l)
    omega
  · change (X 1).wt k+((X 2).wt l+(X 3).wt j) = (X 3).wt j+((X 1).wt k+(X 2).wt l)
    omega
theorem permSign (a j k l : Int) : xyz.sign (arrange a (j,k,l)) =
    xor (color j) (xor (color k) (color l)) := by
  unfold arrange
  split
  · rfl
  split
  · change xor (color l) (xor (color j) (color k)) = _
    cases color j <;> cases color k <;> cases color l <;> rfl
  · change xor (color k) (xor (color l) (color j)) = _
    cases color j <;> cases color k <;> cases color l <;> rfl

def flatten (i : Fin 6) : (left i).Obj → (triple i).Obj
  | .inl (n,p,t) => (⟨(.inl n,p.val),p.property⟩,t)
  | .inr ⟨a,(v,j),p,k,l⟩ => (⟨(.inr (a,v),p.val),p.property⟩,arrange a.val (j,k,l))

def unflatten (i : Fin 6) : (triple i).Obj → (left i).Obj
  | (⟨(.inl n,p),h⟩,t) => .inl (n,⟨p,h⟩,t)
  | (⟨(.inr (a,v),p),h⟩,t) =>
    let u := arrangeBack a.val t
    .inr ⟨a,(v,u.1),⟨p,h⟩,u.2⟩

theorem unflat (i : Fin 6) (x : (left i).Obj) : unflatten i (flatten i x) = x := by
  rcases x with ⟨n,p,t⟩|⟨a,⟨v,j⟩,p,k,l⟩
  · rfl
  · simp only [flatten,unflatten,rev]
theorem flat (i : Fin 6) (x : (triple i).Obj) : flatten i (unflatten i x) = x := by
  rcases x with ⟨⟨⟨n|⟨a,v⟩,p⟩,h⟩,t⟩
  · rfl
  · exact congrArg (fun u => ((⟨(.inr (a,v),p),h⟩,u) : (triple i).Obj)) (fwd a.val t)

theorem sameWt (i : Fin 6) (x : (left i).Obj) :
    (left i).wt x = (triple i).wt (flatten i x) := by
  rcases x with ⟨n,p,t⟩|⟨a,⟨v,j⟩,p,k,l⟩
  · change 4+largeE.wt n+(2*(p.val.size:Int)+xyz.wt t) =
      4+largeE.wt n+2*(p.val.size:Int)+xyz.wt t
    omega
  · change off a.val+((V a.val).wt v+(X a.val).wt j)+
      (2*(p.val.size:Int)+((X (next a.val)).wt k+(X (next (next a.val))).wt l)) =
      off a.val+(V a.val).wt v+2*(p.val.size:Int)+xyz.wt (arrange a.val (j,k,l))
    rw [permWt]; omega
theorem sameSign (i : Fin 6) (x : (left i).Obj) :
    (left i).sign x = (triple i).sign (flatten i x) := by
  rcases x with ⟨n,p,t⟩|⟨a,⟨v,j⟩,p,k,l⟩
  · change xor (color n) (xor true (xyz.sign t)) = xor (xor (!(color n)) false) (xyz.sign t)
    cases color n <;> cases xyz.sign t <;> rfl
  · change xor (xor ((V a.val).sign v) (color j))
      (xor (color (a.val-1)) (xor (color k) (color l))) =
      xor (xor (xor (color (a.val-1)) ((V a.val).sign v)) false) (xyz.sign (arrange a.val (j,k,l)))
    rw [permSign]
    cases (V a.val).sign v <;> cases color j <;> cases color (a.val-1) <;>
      cases xor (color k) (color l) <;> rfl

noncomputable def inputCancel (i : Fin 6) : Cancel (left i) := by
  apply pullCancel (p:=left i) (spectator (rawCancel i) xyz) (flatten i) (unflatten i)
    (unflat i) (flat i) (sameSign i) (sameWt i)
  intro x; cases x <;> rfl
end Seven.Quint.Rows7
