import Deletion
import ThetaPackets
import Tail
namespace Seven.Reduction
open Jacobi

-- A fixed Jacobi charge, with the section condition retained on the tail.
abbrev End (a : Nat) := Sum Rows.Tail (Rows.Low a)
def sgn (a : Nat) : End a → Bool := Sum.elim (fun z => decide (z.1%2=1)) (fun _ => true)
theorem parity (a : Nat) (x : End a) : sgn a (Rows.route a x) = !(sgn a x) := by
  have e := (Rows.unilateral a).flip x
  have s (p : End a) :
      (Packet.plus (Rows.series a) (Packet.neg (Rows.cutoff a))).sign p = sgn a p := by
    cases p <;> rfl
  change (Packet.plus (Rows.series a) (Packet.neg (Rows.cutoff a))).sign (Rows.route a x) =
      !( (Packet.plus (Rows.series a) (Packet.neg (Rows.cutoff a))).sign x) at e
  rwa [s,s] at e

abbrev E (k v : Nat) := {x : End (k+7*v) // Rows.cost (k+7*v) x % 7 = 5}
abbrev tailPacket (k v : Nat) : Packet where
  Obj := E k v
  sign x := sgn (k+7*v) x.val
  wt x := 2*(Rows.cost (k+7*v) x.val:Int)
  ch _ := v

noncomputable def expand (k v : Nat) : (tailPacket k v).Cancel where
  mate x := ⟨Rows.route _ x.val,by rw [Rows.costEq]; exact x.property⟩
  back x := Subtype.ext (Rows.routeBack _ _)
  flip x := parity _ _
  weight x := congrArg (fun n : Nat => 2*(n:Int)) (Rows.costEq _ _)
  charge _ := rfl

theorem term (k v n : Nat) (p : Rows) :
    2*(Rows.cost (k+7*v) (.inl (n,p)):Int) = 2*(p.size:Int)+Shift.term k v n := by
  change 2*((↑(p.size+Rows.shift (k+7*v) n)):Int) = _
  have e := congrArg (fun x : Nat => (x:Int)) (Rows.formula (k+7*v) n)
  simp only [Int.natCast_add,Int.natCast_mul] at e ⊢
  unfold Shift.term Shift.pent
  grind

theorem eligibility (k v n : Nat) (p : Rows) :
    Rows.cost (k+7*v) (.inl (n,p))%7=5 ↔
    (2*(p.size:Int)+Shift.pent n+2*k*n)%14=10 := by
  have u := Bit.sectionEq k n v p
  rw [← u,← term]
  omega

abbrev positive (k : Nat) : Packet where
  Obj := (v : Nat) × E k v
  sign x := (tailPacket k x.1).sign x.2
  wt x := (tailPacket k x.1).wt x.2
  ch x := x.1

noncomputable def positiveCancel (k : Nat) : (positive k).Cancel where
  mate x := ⟨x.1,(expand k x.1).mate x.2⟩
  back := by rintro ⟨v,x⟩; simp [Match.back]
  flip x := (expand k x.1).flip x.2
  weight x := (expand k x.1).weight x.2
  charge _ := rfl

-- Active factor n in J(x;t), with all independent factors kept.
abbrev Ordinary (k n : Nat) := {p : Rows // (2*(p.size:Int)+Shift.pent n+2*k*n)%14=10}
abbrev Focus (k n : Nat) := Ordinary k n × Strict 0 × Strict 0 × Rows × Rows × Rows
abbrev extra (k n : Nat) : Packet where
  Obj := Focus k n
  sign x := xor (Shift.color n) (xor (Shift.color x.2.1.n) (Shift.color x.2.2.1.n))
  ch x := -(x.2.1.n:Int)
  wt x := 2*(x.1.val.size:Int)+Shift.pent n+2*k*n +
    14*((total x.2.1.a x.2.1.n:Int)+x.2.1.n+total x.2.2.1.a x.2.2.1.n+x.2.2.1.n+
      x.2.2.2.1.size+x.2.2.2.2.1.size+x.2.2.2.2.2.size)

noncomputable def remove (k n : Nat) (w l : Int) := Bit.fixed n (extra k n) w l

theorem charge (k n v : Nat) (s : Strict 0) (x : Focus k n) :
    ((Bit.packet n).times (extra k n)).ch (.inl (v,s),x) =
      (v:Int)+s.n-x.2.1.n := by
  change (↑(v+s.n):Int) + -(x.2.1.n:Int) = _
  omega
theorem weight (k n v : Nat) (s : Strict 0) (x : Focus k n) :
    ((Bit.packet n).times (extra k n)).wt (.inl (v,s),x) =
      2*(x.1.val.size:Int)+Shift.term k v n+
      14*((total s.a s.n:Int)+total x.2.1.a x.2.1.n+x.2.1.n+total x.2.2.1.a x.2.2.1.n+x.2.2.1.n+
        x.2.2.2.1.size+x.2.2.2.2.1.size+x.2.2.2.2.2.size) := by
  simp only [Bit.cost,Int.natCast_add,Int.natCast_mul,Shift.term]
  grind
end Seven.Reduction
#print axioms Seven.Reduction.remove
#print axioms Seven.Reduction.positiveCancel
