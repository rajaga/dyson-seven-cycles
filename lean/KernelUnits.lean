import Kernel
import CutoffGrid
import CubicReduced
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Quint.Rows7 Quint.Rows7.Normalize Exit.Differential
structure UnitMatch (p : Packet) where
  inv : Packet
  finiteP : Proper p.wt
  finite : Proper inv.wt
  zero : ∀ x, inv.ch x=0
  rel : Rel (p.times inv) one
namespace UnitMatch
variable {p q : Packet}
def move (a : UnitMatch p) (h : Iso q p) : UnitMatch q :=
  ⟨a.inv,h.finite a.finiteP,a.finite,a.zero,
    transport (h.tensor (idIso _)) (idIso _) a.rel⟩
def negPair (p q : Packet) : Iso (p.neg.times q.neg) (p.times q) := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x
  change xor (!(p.sign x.1)) (!(q.sign x.2))=xor (p.sign x.1) (q.sign x.2)
  cases p.sign x.1 <;> cases q.sign x.2 <;> rfl
def neg (a : UnitMatch p) : UnitMatch p.neg :=
  ⟨a.inv.neg,a.finiteP,a.finite,a.zero,transport (negPair _ _) (idIso _) a.rel⟩

def reorder (p q r s : Packet) :
    Iso ((p.times q).times (r.times s)) ((p.times r).times (q.times s)) :=
  ((assoc _ _ _).thenIso ((idIso p).tensor
    (((assoc q r s).rev.thenIso ((commute _ _).tensor (idIso s))).thenIso (assoc _ _ _)))).thenIso
    (assoc _ _ _).rev

noncomputable def prod (a : UnitMatch p) (b : UnitMatch q) : UnitMatch (p.times q) := by
  let e := reorder p q a.inv b.inv
  let m := transport e (unit _).rev (timesRel a.rel (q.times b.inv))
  have f := a.finiteP.add b.finiteP
  have g := a.finite.add b.finite
  exact ⟨a.inv.times b.inv,f,g,fun x => by
    change a.inv.ch x.1+b.inv.ch x.2=0
    rw [a.zero,b.zero]; rfl,
    through m b.rel (f.add g) (b.finiteP.add b.finite) singleProper⟩
end UnitMatch

noncomputable def smallUnit (a : Quint.A) : UnitMatch (Y a.val) :=
  UnitMatch.move (p:=Quint.Cross.X a.val)
    ⟨invX a,xFinite _,invProper a,fun x => by
      have t := Normalize.neutral (Plan.Inv [a]) (x,())
      change (invX a).ch x+0=0 at t
      rw [Int.add_zero] at t
      exact t,unitX a⟩ (Plan.asX a.val)

noncomputable def positiveUnit (a : Int) (ha : 1 ≤ a ∧ a ≤ 6) : UnitMatch (Y a) := by
  by_cases h : a ≤ 3
  · exact smallUnit ⟨a,by omega⟩
  let j : Quint.A := ⟨7-a,by omega⟩
  have e : a=7-j.val := by change a=7-(7-a); omega
  exact (smallUnit j).move (by conv => lhs; rw [e]
                               exact turnUnit j.val)

noncomputable def unitAt (a : Int) (h : -6 ≤ a ∧ a ≤ 6 ∧ a ≠ 0) : UnitMatch (Y a) := by
  by_cases t : 0<a
  · exact positiveUnit a (by omega)
  have m := (positiveUnit (-a) (by omega)).neg.move (reflection (-a))
  rw [Int.neg_neg] at m
  exact m

def valid (a : Int) := -6 ≤ a ∧ a ≤ 6 ∧ a ≠ 0
instance (a : Int) : Decidable (valid a) := by unfold valid; infer_instance
noncomputable def unitL (a c d e b : Int)
    (h : valid (a-b) ∧ valid (c-b) ∧ valid (d-b) ∧ valid (e-b)) :
    UnitMatch (L a c d e b) :=
  (unitAt _ h.1).prod ((unitAt _ h.2.1).prod
    ((unitAt _ h.2.2.1).prod (unitAt _ h.2.2.2)))
end Seven.Reduction.Kernel
