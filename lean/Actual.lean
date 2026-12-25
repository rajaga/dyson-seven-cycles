import Four
namespace Seven.Packet
def pullCancel {p q : Packet} (m : Cancel q)
    (f : p.Obj → q.Obj) (g : q.Obj → p.Obj)
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
    (s : ∀ x, p.sign x = q.sign (f x))
    (w : ∀ x, p.wt x = q.wt (f x))
    (l : ∀ x, p.ch x = q.ch (f x)) : Cancel p where
  mate x := g (m.mate (f x))
  back x := by rw [fg,m.back,gf]
  flip x := by rw [s,s,fg,m.flip]
  weight x := by rw [w,w,fg,m.weight]
  charge x := by rw [l,l,fg,m.charge]

def swapRel {p q : Packet} (m : Rel p q) : Rel q p := by
  let d := plus q (neg p)
  let t := plus p (neg q)
  have c : (neg t).Cancel := {
    mate := m.mate
    back := m.back
    flip := fun x => congrArg Bool.not (m.flip x)
    weight := m.weight
    charge := m.charge }
  apply pullCancel (p:=d) c Sum.swap Sum.swap
  all_goals intro x; cases x <;> first | rfl | simp [d,t,neg]

def parallelRel {a b c d : Packet} (m : Rel a b) (n : Rel c d) :
    Rel (plus a c) (plus b d) := by
  let X := plus (plus a c) (neg (plus b d))
  let Y := plus (plus a (neg b)) (plus c (neg d))
  let f : X.Obj → Y.Obj
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr (.inl x)
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr x) => .inr (.inr x)
  let g : Y.Obj → X.Obj
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr (.inl x)
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr x) => .inr (.inr x)
  apply pullCancel (p:=X) (combine m n) f g
  all_goals rintro ((x|x)|(x|x)) <;> rfl
end Seven.Packet

namespace Seven.Four
open Reduction Packet Gaussian
abbrev Cutoff (k : Nat) (v : Int) :=
  {p : Rows // p.size%7=5 ∧ p.rank ≤ (k:Int)+7*v}
abbrev U (k : Nat) (v d : Int) : Packet where
  Obj := Cutoff k v
  sign _ := false
  wt x := d+2*(x.val.size:Int)
  ch _ := 0
theorem finiteU (k : Nat) (v d : Int) : Proper (U k v d).wt := by
  apply smaller ordinaryProper (fun x => x.val) (fun _ _ h => Subtype.ext h) (-d)
  intro x; change (x.val.size:Int) ≤ d+2*x.val.size+ -d; omega

theorem lowRank (k v : Nat) (p : Rows) :
    ¬Rows.good (k+7*v) 0 p ↔ p.rank ≤ (k:Int)+7*v := by
  unfold Rows.good Rows.threshold; omega

noncomputable def posRel (k v : Nat) (d : Int) : Rel (S k v d) (U k v d) := by
  let X := plus (S k v d) (neg (U k v d))
  let Y := (tailPacket k v).eval 0
  let Z : Packet := {Y with wt := fun x => d+Y.wt x}
  let r := atNode (expand k v) 0
  let m : Z.Cancel := {
    mate := r.mate
    back := r.back
    flip := r.flip
    weight := fun x => congrArg (fun z => d+z) (r.weight x)
    charge := r.charge }
  let f : X.Obj → Z.Obj
    | .inl x => ⟨.inl x.val,(eligibility k v _ _).mpr x.property⟩
    | .inr p => ⟨.inr ⟨p.val,(lowRank k v _).mpr p.property.2⟩,p.property.1⟩
  let g : Z.Obj → X.Obj
    | ⟨.inl x,h⟩ => .inl ⟨x,(eligibility k v _ _).mp h⟩
    | ⟨.inr p,h⟩ => .inr ⟨p.val,h,(lowRank k v _).mp p.property⟩
  apply pullCancel (p:=X) m f g
  · intro x; cases x <;> rfl
  · rintro ⟨x|p,h⟩ <;> rfl
  · rintro (x|p)
    · change Shift.color x.val.1 = decide (x.val.1%2=1)
      unfold Shift.color; apply Bool.eq_iff_iff.mpr; simp; omega
    · rfl
  · rintro (x|p)
    · change d+base v x = d+(2*(Rows.cost (k+7*v) (.inl x.val):Int)-0*v)
      rw [Int.zero_mul,Int.sub_zero,Reduction.term]; rfl
    · change d+2*(p.val.size:Int) = d+(2*(p.val.size:Int)-0*v)
      omega
  · intro x; cases x <;> rfl

abbrev Both (k : Nat) (v : Int) :=
  (U k v (98*v)).plus (U k (v-3) (14*(10-(k:Int))))

noncomputable def cutoffStep (k : Nat) (v w : Int)
    (a : Rel (S k v (98*v)) (U k v (98*v)))
    (b : Rel (S k (v-3) (14*(10-(k:Int)))) (U k (v-3) (14*(10-(k:Int))))) :
    Match.Bound (tone (Both k v) w 0) (tone (last k v) w 0) :=
  Match.chain (endpoints (swapRel (parallelRel a b)) w 0) (endpoints (cancel k v) w 0)
    (listedSlot ((finiteU _ _ _).union (finiteU _ _ _)) w 0)
    (listedSlot (finiteStart k v) w 0) (listedSlot (finiteLast k v) w 0)

noncomputable def cutoffHigh (k v : Nat) (w : Int) :
    Match.Bound (tone (Both k (v+3 : Nat)) w 0) (tone (last k (v+3 : Nat)) w 0) := by
  apply cutoffStep _ _ _ (posRel _ _ _)
  rw [show ((v+3:Nat):Int)-3 = (v:Int) by omega]
  exact posRel _ _ _
end Seven.Four
