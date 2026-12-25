import Units
import Reduction
import Rays
namespace Seven.Reduction
open Bit Shift
abbrev value (k b : Nat) : Packet where
  Obj := Ordinary k b
  sign _ := false
  ch _ := 0
  wt p := 2*((p.val.size:Int)+eta k b)

theorem sectionOf (k b : Nat) (p : Rows) :
    (2*(p.size:Int)+pent b+2*k*b)%14=10 ↔
    ((p.size:Int)+eta k b)%7=5 := by
  have h := sectionShift k b
  have e : ((b:Int)*((b:Int)+1))%2 = 0 := by
    have t := Int.emod_add_mul_ediv (b:Int) 2
    rcases (show (b:Int)%2=0 ∨ (b:Int)%2=1 by omega) with u|u
    · have v : (b:Int) = 2*(b/2 : Int) := by omega
      rw [show (b:Int)*(b+1 : Int) = 2*((b/2 : Int)*(b+1 : Int)) by grind]
      omega
    · have v : (b:Int)+1 = 2*((b/2 : Int)+1) := by omega
      rw [v,show (b:Int)*(2*((b/2 : Int)+1)) = 2*((b:Int)*((b/2 : Int)+1)) by grind]
      omega
  rw [Int.mul_assoc 7] at h
  omega

abbrev surviving (k b : Nat) : Packet where
  Obj := Ordinary k b × Factors b
  sign x := signD x.2
  wt x := 2*(x.1.val.size:Int)+costD k x.2
  ch _ := 0

noncomputable def evaluate (k b : Nat) : Packet.Rel (surviving k b) (value k b) := by
  let A := Sum (Ordinary k b × Factors b) (Ordinary k b)
  let B := Sum Bit.Triple Unit
  let unpack : A → Ordinary k b × B
    | .inl (p,x) => (p,.inl (normalize x))
    | .inr p => (p,.inr ())
  let pack : Ordinary k b × B → A
    | (p,.inl t) => .inl (p,denormalize b t)
    | (p,.inr _) => .inr p
  have f (x : A) : pack (unpack x) = x := by
    rcases x with ⟨p,x⟩|p <;> simp [pack,unpack,normBack]
  have g (x : Ordinary k b × B) : unpack (pack x) = x := by
    rcases x with ⟨p,t|u⟩ <;> simp [pack,unpack,backNorm]
  let rel := three.rel
  let W := Packet.plus three.obj (Packet.neg Packet.one)
  let D := Packet.plus (surviving k b) (Packet.neg (value k b))
  let go (x : A) : A := pack ((unpack x).1,rel.mate (unpack x).2)
  have step (x : A) : unpack (go x) = ((unpack x).1,rel.mate (unpack x).2) := g _
  have sg (x : A) : D.sign x = W.sign (unpack x).2 := by
    rcases x with ⟨p,x⟩|p
    · exact normSign x
    · rfl
  have wt (x : A) : D.wt x = (value k b).wt (unpack x).1 + W.wt (unpack x).2 := by
    rcases x with ⟨p,x⟩|p
    · change 2*(p.val.size:Int)+costD k x = 2*((p.val.size:Int)+eta k b)+14*(three.w (normalize x):Int)
      rw [normCost]; omega
    · exact (Int.add_zero _).symm
  refine ⟨⟨go,?_,?_⟩,?_,?_⟩
  · intro x
    change go (go x) = x
    unfold go
    rw [g]
    simp only [Match.back]
    exact f x
  · intro x
    change D.sign (go x) = !(D.sign x)
    rw [sg,sg,step]
    exact rel.flip _
  · intro x
    change D.wt (go x) = D.wt x
    rw [wt,wt,step]
    exact congrArg (fun n => (value k b).wt (unpack x).1 + n) (rel.weight _)
  · intro x
    have z (a : A) : D.ch a = 0 := by cases a <;> rfl
    exact (z _).trans (z _).symm
end Seven.Reduction
#print axioms Seven.Reduction.evaluate
