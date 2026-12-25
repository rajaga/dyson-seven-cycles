import Ports
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Wiring
def tintRel {p q : Packet} (s : Bool) (m : Rel p q) : Rel (tint s p) (tint s q) where
  mate := m.mate
  back := m.back
  flip := by
    let a := (tint s p).plus (tint s q).neg
    let b := p.plus q.neg
    have h (x : a.Obj) : a.sign x = xor s (b.sign x) := by
      cases x with
      | inl x => rfl
      | inr y =>
        change (!(xor s (q.sign y))) = xor s (!(q.sign y))
        cases s <;> cases q.sign y <;> rfl
    intro x
    change a.sign (m.mate x) = !(a.sign x)
    erw [h (m.mate x),h x]
    have u : b.sign (m.mate x) = !(b.sign x) := m.flip x
    erw [u]; cases s <;> cases b.sign x <;> rfl
  weight := m.weight
  charge := m.charge

def tintSum (s : Bool) (p q : Packet) :
    Iso (tint s (p.plus q)) ((tint s p).plus (tint s q)) := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  all_goals intro x; cases x <;> rfl
def combine (s t : Bool) (p q r : Packet) :
    Iso ((tint s p).times (tint t (q.times r))) (tint (xor s t) ((p.times q).times r)) := by
  refine ⟨fun x => ((x.1,x.2.1),x.2.2),fun x => (x.1.1,x.1.2,x.2),fun _ => rfl,fun _ => rfl,
    ?_,fun _ => (Int.add_assoc _ _ _).symm,fun _ => (Int.add_assoc _ _ _).symm⟩
  intro x
  change xor (xor s (p.sign x.1)) (xor t (xor (q.sign x.2.1) (r.sign x.2.2))) =
    xor (xor s t) (xor (xor (p.sign x.1) (q.sign x.2.1)) (r.sign x.2.2))
  cases s <;> cases t <;> cases p.sign x.1 <;> cases q.sign x.2.1 <;> cases r.sign x.2.2 <;> rfl

noncomputable def words (l r : List A) : Iso ((word l).times (word r)) (word (l++r)) := by
  rw [← directWord,← directWord,← directWord,List.map_append]
  exact (separate _ _).rev

def swapBA : Iso (WB.times WA) (WA.times WB) := commute _ _
abbrev raw (s : Bool) (p q : Packet) (i : Nat) := tint s ((p.times q).times (z i))
def singletonIso {p : Packet} (h : Iso p (word (letters a b))) (s : Bool) (i : Nat) :
    Iso (tint s (p.times (z i))) (out [(s,i,a,b)]) :=
  (retint s (h.tensor (idIso _))).thenIso (single s (i,a,b))

def emitOne {p q : Packet} {a b : Nat} (h : Iso (p.times q) (word (letters a b))) (s : Bool) (i : Nat) :
    Rel (raw s p q i) (out [(s,i,a,b)]) :=
  transport (singletonIso h s i) (idIso _) (reflRel _)

def splitLast (p q r : Packet) :
    Iso ((p.plus q).times r) ((p.times r).plus (q.times r)) :=
  ((commute _ _).thenIso (distribute _ _ _)).thenIso ((commute _ _).join (commute _ _))

def emitTwo {p q u v : Packet} {a b c d : Nat}
    (m : Rel (p.times q) (u.plus v)) (h : Iso u (word (letters a b)))
    (g : Iso v (word (letters c d))) (s : Bool) (i : Nat) :
    Rel (raw s p q i) (out [(s,i,a,b),(s,i,c,d)]) := by
  let e := (((retint s (splitLast u v (z i))).thenIso (tintSum s _ _)).thenIso
    ((singletonIso h s i).join (singletonIso g s i))).thenIso (append _ _)
  exact transport (idIso _) e.rev (tintRel s (timesRel m (z i)))

noncomputable def withC (p : Packet) : Rel (p.times WC) ((p.times WB).plus (p.times WA)) :=
  transport (idIso _) (distribute _ _ _).rev (prepend expandC p)

noncomputable def fromC (p : Packet) : Rel (WC.times p) ((WB.times p).plus (WA.times p)) :=
  transport (idIso _) (splitLast _ _ _).rev (timesRel expandC p)
end Seven.Quint.Rows7.Normalize
