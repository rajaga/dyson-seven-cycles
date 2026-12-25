import Leibniz
namespace Seven.Packet
open Marking

-- Presence of a distinct factor of weight zero contributes one extra charge.
abbrev optional (p : Packet) : Packet where
  Obj := Bool × p.Obj
  sign x := xor (p.sign x.2) x.1
  wt x := p.wt x.2
  ch x := if x.1 then p.ch x.2+1 else p.ch x.2

def toggleZero (p : Packet) : (passive (optional p)).Cancel where
  mate x := (!x.1,x.2)
  back := by rintro ⟨b,x⟩; simp
  flip := by
    rintro ⟨b,x⟩
    change xor (p.sign x) (!b) = !(xor (p.sign x) b)
    cases b <;> cases p.sign x <;> rfl
  weight _ := rfl
  charge _ := rfl

-- The marked zero factor leaves one negative copy of the complement.
abbrev DerivZero (p : Packet) := plus (optional p).marked (passive p)
abbrev ZBoard (p : Packet) := (x : p.Obj) × Index (p.ch x) 1

def placeZero (p : Packet) : (DerivZero p).Obj → ZBoard p
  | .inl ⟨(false,x),i⟩ => ⟨x,.inl (.inl i)⟩
  | .inl ⟨(true,x),i⟩ => ⟨x,.inr i⟩
  | .inr x => ⟨x,.inl (.inr ⟨0,by decide⟩)⟩

def readZero (p : Packet) : ZBoard p → (DerivZero p).Obj
  | ⟨x,.inl (.inl i)⟩ => .inl ⟨(false,x),i⟩
  | ⟨x,.inl (.inr _)⟩ => .inr x
  | ⟨x,.inr i⟩ => .inl ⟨(true,x),i⟩

theorem pr (p : Packet) (x : ZBoard p) : placeZero p (readZero p x) = x := by
  rcases x with ⟨x,(i|i)|i⟩
  · rfl
  · have h : i=⟨0,by decide⟩ := by apply Fin.ext; have := i.isLt; omega
    subst i; rfl
  · rfl
theorem rp (p : Packet) (x : (DerivZero p).Obj) : readZero p (placeZero p x) = x := by
  rcases x with ⟨⟨_|_,x⟩,i⟩|x <;> rfl

theorem zeroSign (p : Packet) (x : ZBoard p) :
    (DerivZero p).sign (readZero p x) =
      xor (p.sign x.1) (polarity (p.ch x.1) 1 x.2) := by
  rcases x with ⟨x,(i|i)|i⟩
  · change xor (xor (p.sign x) false) (decide (p.ch x < 0)) =
      xor (p.sign x) (decide (p.ch x < 0))
    cases p.sign x <;> rfl
  · change p.sign x = xor (p.sign x) false
    cases p.sign x <;> rfl
  · change xor (xor (p.sign x) true) (decide (p.ch x+1 < 0)) =
      xor (p.sign x) (!(decide (p.ch x+1 < 0)))
    cases p.sign x <;> cases decide (p.ch x+1 < 0) <;> rfl

noncomputable def markedZero (p : Packet) : (DerivZero p).Cancel := by
  let step (x : ZBoard p) : ZBoard p := ⟨x.1,(indexMatch _ 1).mate x.2⟩
  let go (x : (DerivZero p).Obj) := readZero p (step (placeZero p x))
  refine ⟨⟨go,?_,?_⟩,?_,?_⟩
  · have rev (x : ZBoard p) : step (step x) = x := by
      rcases x with ⟨x,i⟩; simp [step,Match.back]
    intro x; unfold go; rw [pr,rev,rp]
  · intro x
    obtain ⟨t,rfl⟩ := (show ∃ t, readZero p t = x from ⟨_,rp p x⟩)
    unfold go; rw [pr,zeroSign,zeroSign]
    rcases t with ⟨a,i⟩
    dsimp only [step]
    rw [(indexMatch (p.ch a) 1).flip i]
    cases p.sign a <;> cases polarity (p.ch a) 1 i <;> rfl
  · have w (t : ZBoard p) : (DerivZero p).wt (readZero p t) = p.wt t.1 := by
      rcases t with ⟨x,(i|i)|i⟩ <;> rfl
    intro x
    obtain ⟨t,rfl⟩ := (show ∃ t, readZero p t = x from ⟨_,rp p x⟩)
    change (DerivZero p).wt (go (readZero p t)) = _
    unfold go; rw [pr,w,w]
  · have z (x : (DerivZero p).Obj) : (DerivZero p).ch x = 0 := by cases x <;> rfl
    intro x; exact (z _).trans (z _).symm
end Seven.Packet
