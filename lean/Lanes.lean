import Finite
import Height
namespace Seven

-- Split one finite node by a distinguished charge-weight fibre.
structure Lanes (A : Type) (I : Type) where
  sign : A → Bool
  idx : A → I
  ht : I → Nat
  same : I → I → Prop
  refl : ∀ i, same i i
  lower : ∀ i j, same i j → j ≠ i → ht j < ht i
  finite : ∀ i, Listed {a : A // same i (idx a)}
  matching : ∀ i, Match {a : A // same i (idx a)} (fun x => sign x.val)

namespace Lanes
variable {A I : Type} (d : Lanes A I)
abbrev F (i : I) := {a : A // d.idx a = i}
abbrev N (i : I) := {a : A // d.same i (d.idx a)}
abbrev K (i : I) := {j : I // d.same i j ∧ j ≠ i}
abbrev Board (i : I) := Sum (d.F i) ((k : d.K i) × d.F k.val)

def readAt (i : I) : d.Board i → d.N i
  | .inl a => ⟨a.val,by rw [a.property]; exact d.refl _⟩
  | .inr ⟨k,a⟩ => ⟨a.val,by rw [a.property]; exact k.property.1⟩

noncomputable def place (i : I) (x : d.N i) : d.Board i := by
  classical
  exact if h : d.idx x.val = i then .inl ⟨x.val,h⟩ else .inr ⟨⟨_,x.property,h⟩,x.val,rfl⟩

theorem readPlace (i : I) (a : d.N i) : d.readAt i (d.place i a) = a := by
  unfold place
  split <;> rfl

theorem placeRead (i : I) (a : d.Board i) : d.place i (d.readAt i a) = a := by
  rcases a with a | ⟨⟨k,h,ne⟩,⟨x,e⟩⟩
  · simp [readAt,place,a.property]
  · change d.idx x = k at e
    subst k
    simp [readAt,place,ne]

def paint (i : I) : d.Board i → Bool :=
  Sum.elim (fun x => d.sign x.val) (fun p => xor false (d.sign p.2.val))

theorem paintEq (i : I) (a : d.Board i) : d.paint i a = d.sign (d.readAt i a).val := by
  cases a <;> simp [paint,readAt]

noncomputable def system : Descent I where
  obj := d.F
  sign _ a := d.sign a.val
  height := d.ht
  other := d.K
  target _ k := k.val
  lower i k := d.lower i k.val k.property.1 k.property.2
  twist _ _ := false
  finite i := (d.finite i).emb (d.readAt i) (by
    intro x y e
    have h := congrArg (d.place i) e
    rwa [d.placeRead,d.placeRead] at h)
  node i := by
    change Match (d.Board i) (d.paint i)
    refine ⟨fun x => d.place i ((d.matching i).mate (d.readAt i x)),?_,?_⟩
    · intro x
      rw [d.readPlace, Match.back,d.placeRead]
    · intro x
      rw [d.paintEq,d.paintEq,d.readPlace]
      exact (d.matching i).flip _

noncomputable def solve (i : I) : Match (d.F i) (fun a => d.sign a.val) := d.system.solve i

noncomputable def all : Match A d.sign where
  mate x := ((d.solve (d.idx x)).mate ⟨x,rfl⟩).val
  back x := by
    have aux (i : I) (y : d.F i) :
        ((d.solve (d.idx y.val)).mate ⟨y.val,rfl⟩).val = ((d.solve i).mate y).val := by
      rcases y with ⟨y,e⟩
      subst i; rfl
    exact (aux _ ((d.solve _).mate ⟨x,rfl⟩)).trans (congrArg Subtype.val ((d.solve _).back ⟨x,rfl⟩))
  flip x := (d.solve _).flip ⟨x,rfl⟩

theorem preserves (x : A) : d.idx (d.all.mate x) = d.idx x :=
  ((d.solve _).mate ⟨x,rfl⟩).property

end Lanes

structure Theta (A : Type) where
  sign : A → Bool
  grid : Grid
  seven : grid.M = 7
  l : A → Int
  w : A → Int
  floor : Int
  bound : ∀ x, floor ≤ w x - 2*grid.a (l x)
  move : Int → A → A
  flip : ∀ r x, sign (move r x) = !(sign x)
  back : ∀ r x, move r (move r x) = x
  balance : ∀ r x, w (move r x)-14*grid.b r*l (move r x) = w x-14*grid.b r*l x
  finite : ∀ r u, Listed {x : A // w x - 14*grid.b r*l x = u}

namespace Theta
variable {A : Type} (t : Theta A)
abbrev Index := {p : Int × Int // t.floor ≤ p.2 - 2*t.grid.a p.1}
def idx (x : A) : t.Index := ⟨(t.l x,t.w x),t.bound x⟩
def val (r : Int) (i : t.Index) := i.val.2 - 14*t.grid.b r*i.val.1

def lanes : Lanes A t.Index where
  sign := t.sign
  idx := t.idx
  ht i := (i.val.2-2*t.grid.a i.val.1-t.floor).toNat
  same i j := t.val i.val.1 j = t.val i.val.1 i
  refl _ := rfl
  lower i j h e := by
    unfold val at h
    have ne : j.val.1 ≠ i.val.1 := by
      intro he
      rw [he] at h
      exact e (Subtype.ext (Prod.ext he (by omega)))
    have g := t.grid.strict i.val.1 j.val.1 ne
    unfold Grid.cost at g
    rw [t.seven,Int.mul_assoc 7,Int.mul_assoc 7] at g
    rw [Int.mul_assoc 14,Int.mul_assoc 14] at h
    have := t.grid.epsPos
    have := j.property
    omega
  finite i := t.finite i.val.1 (t.val i.val.1 i)
  matching i := by
    let r := i.val.1
    refine ⟨fun a => ⟨t.move r a.val,(t.balance r _).trans a.property⟩,?_,?_⟩
    · intro a; exact Subtype.ext (t.back r _)
    · intro a; exact t.flip r _

noncomputable def fixed : Match A t.sign := t.lanes.all

theorem fixedCharge (x : A) : t.l (t.fixed.mate x) = t.l x ∧ t.w (t.fixed.mate x) = t.w x := by
  have e : (t.l (t.fixed.mate x),t.w (t.fixed.mate x)) = (t.l x,t.w x) :=
    congrArg Subtype.val (t.lanes.preserves x)
  exact Prod.mk.inj e
end Theta
end Seven
#print axioms Seven.Theta.fixedCharge
