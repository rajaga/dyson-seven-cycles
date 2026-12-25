import Symbols
import FinalRows
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Gaussian Wiring
abbrev data (k : Key) := canonical k.1 k.2.1 k.2.2
abbrev obj (k : Key) := (data k).Obj
def palette (k : Key) := (data k).sign
abbrev out (t : Terms) : Packet where
  Obj := Port obj t
  sign := shade palette t
  wt x := (data (t.get x.1).2).wt x.2
  ch x := (data (t.get x.1).2).ch x.2
def single (s : Bool) (k : Key) : Iso (tint s (data k)) (out [(s,k)]) where
  f x := ⟨0,x⟩
  g x := by
    rcases x with ⟨i,x⟩
    have h : i=0 := by have h : i.val < 1 := i.isLt; apply Fin.ext; change i.val=0; omega
    subst i; exact x
  gf _ := rfl
  fg := by
    rintro ⟨i,x⟩
    have h : i=0 := by have h : i.val < 1 := i.isLt; apply Fin.ext; change i.val=0; omega
    subst i; rfl
  color _ := rfl
  cost _ := rfl
  deg _ := rfl

theorem attr (t u : Terms) (s : ∀ k, obj k → Int) (x : Sum (Port obj t) (Port obj u)) :
    s _ (Split.f t u x).2 = Sum.elim (fun y : Port obj t => s _ y.2) (fun y : Port obj u => s _ y.2) x := by
  have aux (a b : Bool × Key) (e : a=b) (y : obj b.2) :
      s a.2 (e.symm ▸ y) = s b.2 y := by subst b; rfl
  refine (aux _ _ (Split.label t u (Split.mk t u x).1) (Split.mk t u x).2).trans ?_
  cases x <;> rfl

def append (t u : Terms) : Iso ((out t).plus (out u)) (out (t++u)) where
  f := Split.f t u
  g := Split.g t u
  gf := Split.gf t u
  fg := Split.fg t u
  color x := (Split.color palette t u x).symm
  cost x := (attr t u (fun k => (data k).wt) x).symm
  deg x := (attr t u (fun k => (data k).ch) x).symm

abbrev Payload (w : Int) (k : Key) := {x : obj k // (data k).wt x=w}
def paint (w : Int) (k : Key) (x : Payload w k) := palette k x.val
def ports {t : Terms} (m : Cancel (out t)) (w : Int) : Closed (paint w) t := by
  let f : Port (Payload w) t → (out t).Obj := fun x => ⟨x.1,x.2.val⟩
  let g : (x : (out t).Obj) → (out t).wt x=w → Port (Payload w) t :=
    fun x h => ⟨x.1,⟨x.2,h⟩⟩
  let mate (x : Port (Payload w) t) := g (m.mate (f x)) ((m.weight _).trans x.2.property)
  have e (x : Port (Payload w) t) : f (mate x) = m.mate (f x) := rfl
  have inj (x y : Port (Payload w) t) (h : f x=f y) : x=y := by
    rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
    obtain rfl := congrArg Sigma.fst h
    have b' : a.val=b.val := eq_of_heq (Sigma.mk.inj h).2
    rw [Subtype.ext b']
  refine ⟨mate,?_,?_⟩
  · intro x; apply inj; rw [e,e,m.back]
  · intro x; exact m.flip (f x)

theorem finiteData (k : Key) : Proper (data k).wt :=
  (wordProper _).add (zProper _)
theorem zeroData (k : Key) (x : obj k) : (data k).ch x=0 := by
  have a (l : List A) (v : (word l).Obj) : (word l).ch v=0 := by
    revert v; rw [← directWord]; exact neutral _
  have b (l : List A) (v : (invWord l).Obj) : (invWord l).ch v=0 := by
    revert v; rw [← inverseWord]; exact neutral _
  change (word (letters k.2.1 k.2.2)).ch x.1+((invWord (den k.1)).ch x.2.1+0)=0
  rw [a,b]; rfl
theorem zeroOut (t : Terms) (x : (out t).Obj) : (out t).ch x=0 := zeroData _ x.2

theorem outFinite (t : Terms) : Proper (out t).wt := by
  induction t with
  | nil =>
    have empty (x : (out []).Obj) : False := Fin.elim0 x.1
    exact ⟨⟨0,fun x => (empty x).elim⟩,fun _ => ⟨[],fun x => (empty x.val).elim⟩⟩
  | cons a l ih =>
    have h : Proper (out [a]).wt := (single a.1 a.2).rev.finite (finiteData a.2)
    exact (append [a] l).rev.finite (h.union ih)
end Seven.Quint.Rows7.Normalize
