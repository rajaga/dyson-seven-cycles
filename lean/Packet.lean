import Paths
namespace Seven
-- Packets carry the q weight and x charge as separate coordinates.
structure Packet where
  Obj : Type
  sign : Obj → Bool
  wt : Obj → Int
  ch : Obj → Int

namespace Packet
structure Cancel (p : Packet) extends Match p.Obj p.sign where
  weight : ∀ a, p.wt (mate a) = p.wt a
  charge : ∀ a, p.ch (mate a) = p.ch a

abbrev plus (p q : Packet) : Packet :=
  ⟨Sum p.Obj q.Obj, Sum.elim p.sign q.sign, Sum.elim p.wt q.wt, Sum.elim p.ch q.ch⟩
abbrev neg (p : Packet) : Packet := {p with sign := fun a => !(p.sign a)}
abbrev times (p q : Packet) : Packet where
  Obj := p.Obj × q.Obj
  sign a := xor (p.sign a.1) (q.sign a.2)
  wt a := p.wt a.1 + q.wt a.2
  ch a := p.ch a.1 + q.ch a.2

abbrev one : Packet := ⟨Unit,fun _ => false,fun _ => 0,fun _ => 0⟩
abbrev Rel (p q : Packet) := Cancel (plus p (neg q))

def spectator {p : Packet} (m : Cancel p) (q : Packet) : Cancel (times p q) where
  mate a := (m.mate a.1,a.2)
  back a := by simp [m.back]
  flip a := by
    change xor (p.sign (m.mate a.1)) (q.sign a.2) = !(xor (p.sign a.1) (q.sign a.2))
    rw [m.flip]
    cases p.sign a.1 <;> cases q.sign a.2 <;> rfl
  weight a := congrArg (fun z => z + q.wt a.2) (m.weight a.1)
  charge a := congrArg (fun z => z + q.ch a.2) (m.charge a.1)

def slice {p : Packet} (m : Cancel p) (w l : Int) :
    Match {a : p.Obj // p.wt a = w ∧ p.ch a = l} (fun a => p.sign a.val) where
  mate a := ⟨m.mate a.val,(m.weight _).trans a.property.1,(m.charge _).trans a.property.2⟩
  back a := Subtype.ext (m.back a.val)
  flip a := m.flip a.val

abbrev eval (p : Packet) (b : Int) : Packet :=
  {p with wt := fun x => p.wt x - b*p.ch x, ch := fun _ => 0}
def atNode {p : Packet} (m : Cancel p) (b : Int) : Cancel (eval p b) where
  mate := m.mate
  back := m.back
  flip := m.flip
  weight x := by dsimp [eval]; rw [m.weight,m.charge]
  charge _ := rfl

abbrev marked (p : Packet) : Packet where
  Obj := (a : p.Obj) × Fin (p.ch a).natAbs
  sign x := xor (p.sign x.1) (decide (p.ch x.1 < 0))
  wt x := p.wt x.1
  ch _ := 0

def mark {p : Packet} (m : Cancel p) : Cancel p.marked where
  mate a := ⟨m.mate a.1,⟨a.2.val,by rw [m.charge]; exact a.2.isLt⟩⟩
  back := by
    rintro ⟨a,i⟩
    apply Sigma.ext (m.back a)
    have aux (n k : Nat) (e : n = k) (y : Fin k) (h : y.val < n) : HEq (⟨y.val,h⟩ : Fin n) y := by subst n; rfl
    have eq := congrArg (fun t => (p.ch t).natAbs) (m.back a)
    exact aux _ _ eq i (by rw [m.back]; exact i.isLt)
  flip := by
    rintro ⟨a,i⟩
    dsimp [marked]
    rw [m.flip,m.charge]
    cases p.sign a <;> cases decide (p.ch a < 0) <;> rfl
  weight a := m.weight a.1
  charge _ := rfl

def parity (p : Packet) : List p.Obj → Bool
  | [] => false
  | a::l => !(xor (p.sign a) (parity p l))
def cost {A : Type} (w : A → Int) : List A → Int
  | [] => 0
  | a::l => w a + cost w l

abbrev lists (p : Packet) : Packet := ⟨List p.Obj,parity p,cost p.wt,cost p.ch⟩
def transfer (p : Packet) :
    Sum (Sum Unit p.Obj × List p.Obj) Unit → Sum (Sum Unit p.Obj × List p.Obj) Unit
  | .inl (.inl _,[]) => .inr ()
  | .inr _ => .inl (.inl (),[])
  | .inl (.inl _,a::xs) => .inl (.inr a,xs)
  | .inl (.inr a,xs) => .inl (.inl (),a::xs)

def reciprocal (p : Packet) : Rel (times (plus one p) p.lists) one where
  mate := transfer p
  back := by
    rintro (⟨(_|a),xs⟩|u) <;> try cases xs
    all_goals rfl
  flip := by
    rintro (⟨(_|a),xs⟩|u) <;> try cases xs
    all_goals simp [Sum.elim,transfer,times,plus,one,neg,lists,parity]
  weight := by
    rintro (⟨(_|a),xs⟩|u) <;> try cases xs
    all_goals simp [Sum.elim,transfer,times,plus,one,neg,lists,cost]
  charge := by
    rintro (⟨(_|a),xs⟩|u) <;> try cases xs
    all_goals simp [Sum.elim,transfer,times,plus,one,neg,lists,cost]

theorem listBound (p : Packet) (hp : ∀ x, 1 ≤ p.wt x) (xs : List p.Obj) :
    (xs.length:Int) ≤ cost p.wt xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    rw [List.length_cons,cost]
    have := hp a
    omega
end Packet
end Seven
#print axioms Seven.Packet.reciprocal
#print axioms Seven.Packet.mark
