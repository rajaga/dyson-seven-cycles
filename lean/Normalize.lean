import ExpandC
namespace Seven.Quint.Rows7
open Packet Shift Cross Gaussian
namespace Normalize
abbrev Token := Bool × A
abbrev atom (t : Token) : Packet := if t.1 then invX t.2 else X t.2.val
def readWord : List Token → Packet
  | [] => one
  | t::l => (atom t).times (readWord l)

theorem bounded (l : List Token) : Proper (readWord l).wt := by
  induction l with
  | nil => exact singleProper
  | cons t l ih =>
    have h : Proper (atom t).wt := by
      rcases t with ⟨_|_,a⟩
      · exact xFinite _
      · exact invProper _
    exact h.add ih

noncomputable def chain {l m n : List Token} (a : Rel (readWord l) (readWord m))
    (b : Rel (readWord m) (readWord n)) : Rel (readWord l) (readWord n) :=
  assemble (fun w k => Match.chain (endpoints a w k) (endpoints b w k)
    (listedSlot (bounded l) w k) (listedSlot (bounded m) w k) (listedSlot (bounded n) w k))

def exchange (p q r : Packet) : Rel (p.times (q.times r)) (q.times (p.times r)) where
  mate := Sum.elim (fun x => .inr (x.2.1,x.1,x.2.2)) (fun x => .inl (x.2.1,x.1,x.2.2))
  back := by intro x; cases x <;> rfl
  flip := by
    rintro (⟨x,y,z⟩|⟨y,x,z⟩) <;>
      change _ = _ <;>
      simp only [plus,neg,times,Sum.elim_inl,Sum.elim_inr] <;>
      cases p.sign x <;> cases q.sign y <;> cases r.sign z <;> rfl
  weight := by
    rintro (⟨x,y,z⟩|⟨y,x,z⟩) <;>
      change _ = _ <;> simp only [plus,neg,times,Sum.elim_inl,Sum.elim_inr] <;> omega
  charge := by
    rintro (⟨x,y,z⟩|⟨y,x,z⟩) <;>
      change _ = _ <;> simp only [plus,neg,times,Sum.elim_inl,Sum.elim_inr] <;> omega

def prepend {p q : Packet} (m : Rel p q) (r : Packet) : Rel (r.times p) (r.times q) := by
  let a := (r.times p).plus (r.times q).neg
  let b := (p.times r).plus (q.times r).neg
  let f : a.Obj → b.Obj := Sum.map Prod.swap Prod.swap
  let g : b.Obj → a.Obj := Sum.map Prod.swap Prod.swap
  apply pullCancel (p:=a) (timesRel m r) f g
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · rintro (⟨z,x⟩|⟨z,x⟩)
    · exact Bool.xor_comm _ _
    · exact congrArg Bool.not (Bool.xor_comm _ _)
  · intro x; cases x <;> exact Int.add_comm _ _
  · intro x; cases x <;> exact Int.add_comm _ _

noncomputable def erase (a : A) (r : Packet) : Rel ((X a.val).times ((invX a).times r)) r := by
  let p := ((X a.val).times ((invX a).times r)).plus r.neg
  let q := (((X a.val).times (invX a)).times r).plus (one.times r).neg
  let f : p.Obj → q.Obj := Sum.elim (fun x => .inl ((x.1,x.2.1),x.2.2)) (fun y => .inr ((),y))
  let g : q.Obj → p.Obj := Sum.elim (fun x => .inl (x.1.1,x.1.2,x.2)) (fun y => .inr y.2)
  apply pullCancel (p:=p) (timesRel (unitX a) r) f g
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · rintro (⟨x,y,z⟩|z)
    · exact (Bool.xor_assoc _ _ _).symm
    · change (!(r.sign z)) = !(xor false (r.sign z))
      cases r.sign z <;> rfl
  · rintro (x|x)
    · exact (Int.add_assoc _ _ _).symm
    · exact (Int.zero_add _).symm
  · rintro (x|x)
    · exact (Int.add_assoc _ _ _).symm
    · exact (Int.zero_add _).symm

def move : Nat → List Token → List Token
  | 0, (false,a)::(true,b)::l => if a=b then l else (true,b)::(false,a)::l
  | 0, a::b::l => b::a::l
  | n+1, t::l => t::move n l
  | _, l => l

noncomputable def localMove (n : Nat) (l : List Token) : Rel (readWord l) (readWord (move n l)) := by
  induction n generalizing l with
  | zero =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · exact reflRel _
    · rcases a with ⟨_|_,x⟩ <;> exact reflRel _
    rcases a with ⟨_|_,a⟩ <;> rcases b with ⟨_|_,b⟩
    · exact exchange _ _ _
    · rw [move]
      split
      · rename_i h; subst b; exact erase a _
      · exact exchange _ _ _
    · exact exchange _ _ _
    · exact exchange _ _ _
  | succ n ih =>
    cases l with
    | nil => exact reflRel _
    | cons t l => exact prepend (ih l) (atom t)

def run (l : List Token) : List Nat → List Token
  | [] => l
  | i::s => run (move i l) s

noncomputable def execute (l : List Token) (s : List Nat) :
    Rel (readWord l) (readWord (run l s)) := by
  induction s generalizing l with
  | nil => exact reflRel _
  | cons i s ih => exact chain (localMove i l) (ih (move i l))

noncomputable def compare (l r : List Token) (a b : List Nat) (h : run l a=run r b) :
    Rel (readWord l) (readWord r) := by
  have m := execute l a
  rw [h] at m
  exact chain m (swapRel (execute r b))
end Normalize
end Seven.Quint.Rows7
