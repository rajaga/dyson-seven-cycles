import ChargeLayer
namespace Seven.Match

abbrev Bound {A B : Type} (a : A → Bool) (b : B → Bool) :=
  Match (Sum A B) (Sum.elim a (fun y => !(b y)))

noncomputable def chain {A B C : Type} {a : A → Bool} {b : B → Bool} {c : C → Bool}
    (ab : Bound a b) (bc : Bound b c) (ha : Listed A) (hb : Listed B) (hc : Listed C) :
    Bound a c := by
  let P := Sum (Sum A B) (Sum B C)
  let Q := Sum (Sum A C) (Sum B B)
  let g : P → Q
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inl (.inr x)
  let f : Q → P
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr (.inr x)
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr x) => .inr (.inl x)
  have gf (x : Q) : g (f x) = x := by rcases x with (x|x)|(x|x) <;> rfl
  have fg (x : P) : f (g x) = x := by rcases x with (x|x)|(x|x) <;> rfl
  let s := Sum.elim (fun y => !(b y)) b
  let outer := Sum.elim a (fun y => !(c y))
  let q : Q → Bool := Sum.elim outer s
  let t : P → Bool := Sum.elim (Sum.elim a (fun y => !(b y))) (Sum.elim b (fun y => !(c y)))
  have e (x : Q) : q x = t (f x) := by rcases x with (x|x)|(x|x) <;> rfl
  let m : Match (Sum B B) s := {
    mate := Sum.swap
    back := by intro x; cases x <;> rfl
    flip := by intro x; cases x <;> simp [s] }
  let l : Bound a b := ab
  let r : Bound b c := bc
  let h : P → P := Sum.map (Match.mate l) (Match.mate r)
  have rev (x : P) : h (h x) = x := by
    cases x <;> simp [h,Match.back]
  have opp (x : P) : t (h x) = !(t x) := by
    cases x with
    | inl y => exact Match.flip l y
    | inr y => exact Match.flip r y
  have n : Match Q q := by
    refine ⟨fun x => g (h (f x)),?_,?_⟩
    · intro x; rw [fg,rev,gf]
    · intro x; rw [e,e,fg,opp]
  exact cancel n m ((ha.sum hc).sum (hb.sum hb))
end Seven.Match

namespace Seven.Packet
abbrev SlotAt (p : Packet) (w l : Int) := {x : p.Obj // p.wt x = w ∧ p.ch x = l}
abbrev tone (p : Packet) (w l : Int) (x : SlotAt p w l) := p.sign x.val

def endpoints {p q : Packet} (c : Rel p q) (w l : Int) :
    Match.Bound (tone p w l) (tone q w l) := by
  let d := plus p (neg q)
  let A := Sum (SlotAt p w l) (SlotAt q w l)
  let f : A → SlotAt d w l
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr x => ⟨.inr x.val,x.property⟩
  let g : SlotAt d w l → A
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr x,h⟩ => .inr ⟨x,h⟩
  let s := Sum.elim (tone p w l) (fun x => !(tone q w l x))
  have gf (x : A) : g (f x) = x := by cases x <;> rfl
  have fg (x : SlotAt d w l) : f (g x) = x := by rcases x with ⟨x|x,h⟩ <;> rfl
  have e (x : A) : s x = d.sign (f x).val := by cases x <;> rfl
  let m := slice c w l
  refine ⟨fun x => g (m.mate (f x)),?_,?_⟩
  · intro x; rw [fg,m.back,gf]
  · intro x
    change s (g (m.mate (f x))) = !(s x)
    rw [e,e,fg]
    exact m.flip _

theorem listedSlot {p : Packet} (hp : Gaussian.Proper p.wt) (w l : Int) :
    Listed (SlotAt p w l) := by
  apply (hp.slice w).emb (fun x => ⟨x.val,x.property.1⟩)
  intro x y e; have u := congrArg Subtype.val e; exact Subtype.ext u
end Seven.Packet

namespace Seven.Reduction
open Packet
noncomputable def finishNode (k b : Nat) (hk : k ≤ 2) (w : Int)
    {A : Type} {s : A → Bool} (h : Listed A)
    (first : Match.Bound s (tone (reduced k b) w 0)) :
    Match.Bound s (tone (value k b) w 0) :=
  Match.chain first (endpoints (sampleMatch k b) w 0) h
    (listedSlot (reducedProper k b hk) w 0)
    (listedSlot (valueProper k b) w 0)
end Seven.Reduction
