import Programs
namespace Seven.Packet
open Gaussian
structure Iso (p q : Packet) where
  f : p.Obj → q.Obj
  g : q.Obj → p.Obj
  gf : ∀ x, g (f x)=x
  fg : ∀ x, f (g x)=x
  color : ∀ x, p.sign x=q.sign (f x)
  cost : ∀ x, p.wt x=q.wt (f x)
  deg : ∀ x, p.ch x=q.ch (f x)
namespace Iso
variable {p q r s : Packet}
def idIso (p : Packet) : Iso p p :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
def rev (a : Iso p q) : Iso q p :=
  ⟨a.g,a.f,a.fg,a.gf,fun x => by rw [a.color,a.fg],fun x => by rw [a.cost,a.fg],
    fun x => by rw [a.deg,a.fg]⟩
def thenIso (a : Iso p q) (b : Iso q r) : Iso p r :=
  ⟨fun x => b.f (a.f x),fun x => a.g (b.g x),fun x => by rw [b.gf,a.gf],
   fun x => by rw [a.fg,b.fg],fun x => by rw [a.color,b.color],fun x => by rw [a.cost,b.cost],
   fun x => by rw [a.deg,b.deg]⟩
def tensor (a : Iso p q) (b : Iso r s) : Iso (p.times r) (q.times s) where
  f := Prod.map a.f b.f
  g := Prod.map a.g b.g
  gf := by intro x; simp [Prod.map,a.gf,b.gf]
  fg := by intro x; simp [Prod.map,a.fg,b.fg]
  color x := by change xor (p.sign x.1) (r.sign x.2)=_; rw [a.color,b.color]; rfl
  cost x := by change p.wt x.1+r.wt x.2=_; rw [a.cost,b.cost]; rfl
  deg x := by change p.ch x.1+r.ch x.2=_; rw [a.deg,b.deg]; rfl
def join (a : Iso p q) (b : Iso r s) : Iso (p.plus r) (q.plus s) where
  f := Sum.map a.f b.f
  g := Sum.map a.g b.g
  gf := by intro x; cases x <;> simp [a.gf,b.gf]
  fg := by intro x; cases x <;> simp [a.fg,b.fg]
  color := by rintro (x|x); exact a.color x; exact b.color x
  cost := by rintro (x|x); exact a.cost x; exact b.cost x
  deg := by rintro (x|x); exact a.deg x; exact b.deg x
def assoc (p q r : Packet) : Iso ((p.times q).times r) (p.times (q.times r)) where
  f x := (x.1.1,x.1.2,x.2)
  g x := ((x.1,x.2.1),x.2.2)
  gf _ := rfl
  fg _ := rfl
  color _ := Bool.xor_assoc _ _ _
  cost _ := Int.add_assoc _ _ _
  deg _ := Int.add_assoc _ _ _
def commute (p q : Packet) : Iso (p.times q) (q.times p) where
  f := Prod.swap
  g := Prod.swap
  gf _ := rfl
  fg _ := rfl
  color _ := Bool.xor_comm _ _
  cost _ := Int.add_comm _ _
  deg _ := Int.add_comm _ _
def unit (p : Packet) : Iso (one.times p) p where
  f := Prod.snd
  g x := ((),x)
  gf _ := rfl
  fg _ := rfl
  color x := by change xor false (p.sign x.2)=p.sign x.2; cases p.sign x.2 <;> rfl
  cost _ := Int.zero_add _
  deg _ := Int.zero_add _
def distribute (p q r : Packet) : Iso (p.times (q.plus r)) ((p.times q).plus (p.times r)) where
  f
    | (x,.inl y) => .inl (x,y)
    | (x,.inr y) => .inr (x,y)
  g := Sum.elim (fun x => (x.1,.inl x.2)) (fun x => (x.1,.inr x.2))
  gf := by rintro ⟨x,y|y⟩ <;> rfl
  fg := by intro x; cases x <;> rfl
  color := by rintro ⟨x,y|y⟩ <;> rfl
  cost := by rintro ⟨x,y|y⟩ <;> rfl
  deg := by rintro ⟨x,y|y⟩ <;> rfl
def pull (a : Iso p q) (m : Cancel q) : Cancel p :=
  pullCancel m a.f a.g a.gf a.fg a.color a.cost a.deg
def flipSign (a : Iso p q) : Iso p.neg q.neg :=
  ⟨a.f,a.g,a.gf,a.fg,fun x => congrArg Bool.not (a.color x),a.cost,a.deg⟩
def transport (a : Iso p q) (b : Iso r s) (m : Rel q s) : Rel p r :=
  (a.join b.flipSign).pull m

theorem finite (a : Iso p q) (h : Proper q.wt) : Proper p.wt := by
  apply Reduction.smaller h a.f _ 0
  · intro x; rw [a.cost,Int.add_zero]; exact Int.le_refl _
  · intro x y t; exact (a.gf x).symm.trans ((congrArg a.g t).trans (a.gf y))
end Iso

noncomputable def follow {p q : Packet} (m : Cancel p) (a : Rel p q)
    (hp : Proper p.wt) (hq : Proper q.wt) (z : ∀ x, q.ch x=0) : Cancel q := by
  apply gather _ z
  intro w
  let r := slice m w 0
  let t : Match _ (fun x => !(tone p w 0 x)) :=
    ⟨r.mate,r.back,fun x => congrArg Bool.not (r.flip x)⟩
  exact Match.cancel (endpoints (swapRel a) w 0) t ((listedSlot hq w 0).sum (listedSlot hp w 0))
end Seven.Packet

namespace Seven.Quint.Rows7.Normalize
open Packet Iso
noncomputable def separate (l r : List Token) :
    Iso (readWord (l++r)) ((readWord l).times (readWord r)) := by
  induction l with
  | nil => exact (unit _).rev
  | cons t l ih =>
    exact ((idIso (atom t)).tensor ih).thenIso (assoc _ _ _).rev
end Seven.Quint.Rows7.Normalize
