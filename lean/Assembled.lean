import Sample
import Deleted
namespace Seven.Packet

def combine {p q : Packet} (a : Cancel p) (b : Cancel q) : Cancel (plus p q) where
  mate := Sum.map a.mate b.mate
  back := by intro x; cases x <;> simp [Match.back]
  flip := by
    intro x
    cases x with
    | inl t => exact a.flip t
    | inr t => exact b.flip t
  weight := by
    intro x
    cases x with
    | inl t => exact a.weight t
    | inr t => exact b.weight t
  charge := by
    intro x
    cases x with
    | inl t => exact a.charge t
    | inr t => exact b.charge t

def addCancelled {p q r : Packet} (a : Cancel p) (b : Rel q r) : Rel (plus p q) r := by
  let A := plus (plus p q) (neg r)
  let B := plus p (plus q (neg r))
  let f : A.Obj → B.Obj
    | .inl (.inl x) => .inl x
    | .inl (.inr x) => .inr (.inl x)
    | .inr x => .inr (.inr x)
  let g : B.Obj → A.Obj
    | .inl x => .inl (.inl x)
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr x) => .inr x
  have gf (x : A.Obj) : g (f x) = x := by rcases x with (x|x)|x <;> rfl
  have fg (x : B.Obj) : f (g x) = x := by rcases x with x|(x|x) <;> rfl
  let c := combine a b
  let go (x : A.Obj) := g (c.mate (f x))
  have e (x : A.Obj) : f (go x) = c.mate (f x) := fg _
  refine ⟨⟨go,?_,?_⟩,?_,?_⟩
  · intro x
    change g (c.mate (f (go x))) = x
    rw [e,c.back,gf]
  · have h (x : A.Obj) : A.sign x = B.sign (f x) := by rcases x with (x|x)|x <;> rfl
    intro x
    change A.sign (go x) = !(A.sign x)
    rw [h,h,e]
    exact c.flip _
  · have h (x : A.Obj) : A.wt x = B.wt (f x) := by rcases x with (x|x)|x <;> rfl
    intro x
    change A.wt (go x) = A.wt x
    rw [h,h,e]
    exact c.weight _
  · have h (x : A.Obj) : A.ch x = B.ch (f x) := by rcases x with (x|x)|x <;> rfl
    intro x
    change A.ch (go x) = A.ch x
    rw [h,h,e]
    exact c.charge _
end Seven.Packet

namespace Seven.Reduction
open Bit Jacobi

abbrev atGap (k n b : Nat) :=
  (deleted n b).times ((extra k n).eval (14*b))

def regroup {k b : Nat} (x : (atGap k b b).Obj) : (surviving k b).Obj :=
  (x.2.1,(x.1,x.2.2.1),x.2.2.2)
def ungroup {k b : Nat} (x : (surviving k b).Obj) : (atGap k b b).Obj :=
  (x.2.1.1,x.1,x.2.1.2,x.2.2)

theorem regroupWeight {k b : Nat} (x : (atGap k b b).Obj) :
    (surviving k b).wt (regroup x) = (atGap k b b).wt x := by
  simp only [regroup,Packet.eval,deleted,extra,
    costD,exponent,residual,size,Int.natCast_add]
  grind

theorem regroupSign {k b : Nat} (x : (atGap k b b).Obj) :
    (surviving k b).sign (regroup x) = (atGap k b b).sign x := by
  have add (a b : Nat) : xor (decide (a%2=1)) (decide (b%2=1)) = decide ((a+b)%2=1) := by
    by_cases u : a%2=1 <;> by_cases v : b%2=1 <;> simp [u,v] <;> omega
  have c (n : Nat) : Shift.color n = decide (n%2=1) := by
    unfold Shift.color; apply Bool.eq_iff_iff.mpr; simp; omega
  simp only [regroup,Packet.eval,deleted,extra,
    signD,count,c,add]
  exact congrArg (fun n : Nat => decide (n%2=1)) (show x.1.s.n + x.2.2.1.n + b + x.2.2.2.1.n =
    x.1.s.n + (b + (x.2.2.1.n + x.2.2.2.1.n)) by omega)

theorem gapWeight (k n b : Nat) (g : Gap n) (x : Focus k n) :
    (((packet n).times (extra k n)).eval (14*b)).wt (.inr g,x) =
    (atGap k n b).wt (g,x) := by
  simp only [cost,Bit.charge]
  grind

theorem gapSign (k n b : Nat) (g : Gap n) (x : Focus k n) :
    (((packet n).times (extra k n)).eval (14*b)).sign (.inr g,x) =
    !((atGap k n b).sign (g,x)) := by
  change xor (!(decide (g.s.n%2=1))) ((extra k n).sign x) =
    !(xor (decide (g.s.n%2=1)) ((extra k n).sign x))
  cases decide (g.s.n%2=1) <;> cases (extra k n).sign x <;> rfl

abbrev off (k b : Nat) (n : Fin b) :=
  (deleted n.val b).times ((extra k n.val).eval (14*b))

abbrev below (k b : Nat) : Packet where
  Obj := (n : Fin b) × (off k b n).Obj
  sign x := (off k b x.1).sign x.2
  wt x := (off k b x.1).wt x.2
  ch x := (off k b x.1).ch x.2

noncomputable def belowCancel (k b : Nat) : (below k b).Cancel := by
  let m (n : Fin b) : (off k b n).Cancel :=
    Packet.spectator (cancelDeleted (Nat.ne_of_lt n.isLt)) _
  exact {
    mate := fun x => ⟨x.1,(m x.1).mate x.2⟩
    back := by rintro ⟨i,x⟩; simp [Match.back]
    flip := fun x => (m x.1).flip x.2
    weight := fun x => (m x.1).weight x.2
    charge := fun x => (m x.1).charge x.2 }

abbrev inverseEuler : Packet where
  Obj := Rows × Rows × Rows
  sign _ := false
  wt x := 14*((x.1.size:Int)+x.2.1.size+x.2.2.size)
  ch _ := 0

abbrev reduced (k b : Nat) :=
  (((Rays.node k b).times inverseEuler).plus (below k b)).plus (surviving k b)

noncomputable def sampleMatch (k b : Nat) : Packet.Rel (reduced k b) (value k b) :=
  Packet.addCancelled (Packet.combine (Packet.spectator (Rays.cancel k b) inverseEuler)
    (belowCancel k b)) (evaluate k b)

noncomputable def sampleSlice (k b : Nat) (w : Int) :=
  Packet.slice (sampleMatch k b) w 0
end Seven.Reduction
#print axioms Seven.Reduction.sampleSlice
