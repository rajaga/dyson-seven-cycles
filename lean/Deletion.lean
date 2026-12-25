import Bit
import Shift
namespace Seven.Bit
open Jacobi

abbrev Raw := Nat × Strict 0
abbrev Ends (n : Nat) := Sum Raw (Gap n)
abbrev Split (n : Nat) := Sum (Nat × Bool × Gap n) (Gap n)

variable {n : Nat}

noncomputable def separate (n : Nat) : Ends n → Split n
  | .inl (v,s) => .inl (v,(splitBit n).f s)
  | .inr g => .inr g

def restore (n : Nat) : Split n → Ends n
  | .inl (v,t) => .inl (v,put n t)
  | .inr g => .inr g

theorem sepRest (x : Split n) : separate n (restore n x) = x := by
  rcases x with ⟨v,t⟩|g
  · change Sum.inl (v,(splitBit n).f ((splitBit n).g t)) = _
    rw [Pairing.fg]
  · rfl

theorem restSep (x : Ends n) : restore n (separate n x) = x := by
  rcases x with ⟨v,s⟩|g
  · change Sum.inl (v,(splitBit n).g ((splitBit n).f s)) = _
    rw [Pairing.gf]
  · rfl

def trade : Split n → Split n
  | .inr g => .inl (0,false,g)
  | .inl (0,false,g) => .inr g
  | .inl (v+1,false,g) => .inl (v,true,g)
  | .inl (v,true,g) => .inl (v+1,false,g)

theorem twice (x : Split n) : trade (trade x) = x := by
  rcases x with ⟨_|v,_|_,g⟩|g <;> simp [trade]

def charge : Ends n → Nat
  | .inl (v,s) => v+s.n
  | .inr g => g.s.n
def cost : Ends n → Nat
  | .inl (v,s) => n*v + total s.a s.n
  | .inr g => total g.s.a g.s.n
def color : Ends n → Bool
  | .inl (_,s) => decide (s.n%2=1)
  | .inr g => !(decide (g.s.n%2=1))

theorem tradeCharge (x : Split n) :
    charge (restore n (trade x)) = charge (restore n x) := by
  rcases x with ⟨_|v,_|_,g⟩|g <;> simp [trade,restore,charge,put,add] <;> omega

theorem tradeCost (x : Split n) : cost (restore n (trade x)) = cost (restore n x) := by
  rcases x with ⟨_|v,_|_,g⟩|g <;> simp [trade,restore,cost,put,gain,Nat.mul_succ] <;> omega

theorem tradeColor (x : Split n) : color (restore n (trade x)) = !(color (restore n x)) := by
  rcases x with ⟨_|v,_|_,g⟩|g <;> apply Bool.eq_iff_iff.mpr <;>
    simp [trade,restore,color,put,add] <;> omega

abbrev packet (n : Nat) : Packet :=
  ⟨Ends n,color,fun x => 14*(cost x:Int),fun x => charge x⟩

noncomputable def delete (n : Nat) : (packet n).Cancel where
  mate x := restore n (trade (separate n x))
  back x := by rw [sepRest,twice,restSep]
  flip x := by
    have e := tradeColor (separate n x)
    rw [restSep] at e
    exact e
  weight x := by
    have e := tradeCost (separate n x)
    rw [restSep] at e
    exact congrArg (fun a : Nat => 14*(a:Int)) e
  charge x := by
    have e := tradeCharge (separate n x)
    rw [restSep] at e
    exact congrArg Int.ofNat e

-- Complementary spectators supply the negative-charge set, E(t),
-- the unrestricted partition, and any reciprocal copies.
noncomputable def fixed (n : Nat) (p : Packet) (w l : Int) :=
  Packet.slice (Packet.spectator (delete n) p) w l

theorem sectionEq (k n : Int) (v : Nat) (p : Rows) :
    (2*(p.size:Int)+Shift.term k v n)%14 =
    (2*(p.size:Int)+Shift.pent n + 2*k*n)%14 := by
  unfold Shift.term
  rw [show 2*(p.size:Int)+(Shift.pent n+2*(k+7*v)*n) =
    2*p.size+Shift.pent n+2*k*n+14*((v:Int)*n) by grind]
  omega
end Seven.Bit
#print axioms Seven.Bit.fixed
