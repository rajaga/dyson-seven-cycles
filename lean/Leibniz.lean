import Marks
import Packet

namespace Seven.Marking
abbrev Index (x y : Int) := Sum (Sum (Fin x.natAbs) (Fin y.natAbs)) (Fin (x+y).natAbs)
abbrev Triangle (x y : Int) := (e : Int) × {i : Fin 3 // active 0 x (x+y) e i}

variable {x y : Int}

def plot (x y : Int) : Index x y → Triangle x y
  | .inl (.inl i) => ⟨min 0 x+i.val,0,by
      have h := i.isLt; simp [active,start,stop,traverses]; omega⟩
  | .inl (.inr i) => ⟨min x (x+y)+i.val,1,by
      have h := i.isLt; simp [active,start,stop,traverses]; omega⟩
  | .inr i => ⟨min 0 (x+y)+i.val,2,by
      have h := i.isLt; simp [active,start,stop,traverses]; omega⟩

def recover (x y : Int) (t : Triangle x y) : Index x y :=
  if h : t.2.val=0 then .inl (.inl ⟨(t.1-min 0 x).toNat,by
    have a := t.2.property; rw [h] at a; simp [active,start,stop,traverses] at a; omega⟩)
  else if g : t.2.val=1 then .inl (.inr ⟨(t.1-min x (x+y)).toNat,by
    have a := t.2.property; rw [g] at a; simp [active,start,stop,traverses] at a; omega⟩)
  else .inr ⟨(t.1-min 0 (x+y)).toNat,by
    have a := t.2.property; rw [show t.2.val=2 by omega] at a
    simp [active,start,stop,traverses] at a; omega⟩

theorem recoverPlot (i : Index x y) : recover x y (plot x y i) = i := by
  rcases i with (i|i)|i <;> simp [plot,recover,Fin.ext_iff] <;> omega

theorem plotRecover (t : Triangle x y) : plot x y (recover x y t) = t := by
  have ext (p q : Triangle x y) (a : p.1=q.1) (b : p.2.val=q.2.val) : p=q := by
    rcases p with ⟨e,i,h⟩; rcases q with ⟨f,j,g⟩
    change e=f at a; change i=j at b; subst f; subst j; rfl
  apply ext
  all_goals rcases t with ⟨e,i,h⟩
  all_goals rcases trichotomy i with rfl|rfl|rfl <;>
    simp [recover,plot] <;>
    simp [active,start,stop,traverses] at h <;> omega

def polarity (x y : Int) : Index x y → Bool
  | .inl (.inl _) => decide (x < 0)
  | .inl (.inr _) => decide (y < 0)
  | .inr _ => !(decide (x+y < 0))

theorem plotSign (i : Index x y) :
    polarity x y i = dir 0 x (x+y) (plot x y i).2.val := by
  rcases i with (i|i)|i <;> have h := i.isLt <;> apply Bool.eq_iff_iff.mpr <;>
    simp [polarity,dir,stop,start,plot] <;> omega

noncomputable def indexMatch (x y : Int) : Match (Index x y) (polarity x y) where
  mate i := recover x y ((product x y).mate (plot x y i))
  back i := by rw [plotRecover,Match.back,recoverPlot]
  flip i := by rw [plotSign,plotSign,plotRecover]; exact (product x y).flip _

end Seven.Marking

namespace Seven.Packet
open Marking
variable (p q : Packet)
abbrev passive (a : Packet) : Packet := {a with ch := fun _ => 0}
abbrev factors := plus (times p.marked (passive q)) (times (passive p) q.marked)
abbrev derivative := plus (factors p q) (neg (times p q).marked)
abbrev Board := (a : p.Obj) × (b : q.Obj) × Index (p.ch a) (q.ch b)

def splitMark : (derivative p q).Obj → Board p q
  | .inl (.inl (⟨a,i⟩,b)) => ⟨a,b,.inl (.inl i)⟩
  | .inl (.inr (a,⟨b,i⟩)) => ⟨a,b,.inl (.inr i)⟩
  | .inr ⟨(a,b),i⟩ => ⟨a,b,.inr i⟩
def joinMark : Board p q → (derivative p q).Obj
  | ⟨a,b,.inl (.inl i)⟩ => .inl (.inl (⟨a,i⟩,b))
  | ⟨a,b,.inl (.inr i)⟩ => .inl (.inr (a,⟨b,i⟩))
  | ⟨a,b,.inr i⟩ => .inr ⟨(a,b),i⟩

theorem js (x : (derivative p q).Obj) : joinMark p q (splitMark p q x) = x := by
  rcases x with (x|x)|x <;> rfl
theorem sj (x : Board p q) : splitMark p q (joinMark p q x) = x := by
  rcases x with ⟨a,b,(i|i)|i⟩ <;> rfl
theorem signJoin (x : Board p q) :
    (derivative p q).sign (joinMark p q x) =
      xor (xor (p.sign x.1) (q.sign x.2.1))
        (polarity (p.ch x.1) (q.ch x.2.1) x.2.2) := by
  rcases x with ⟨a,b,(i|i)|i⟩ <;>
    dsimp only [joinMark,polarity,Sum.elim_inl,Sum.elim_inr] <;>
    cases p.sign a <;> cases q.sign b <;> simp
theorem weightJoin (x : Board p q) :
    (derivative p q).wt (joinMark p q x) = p.wt x.1 + q.wt x.2.1 := by
  rcases x with ⟨a,b,(i|i)|i⟩ <;> rfl
noncomputable def exchange (x : Board p q) : Board p q :=
  ⟨x.1,x.2.1,(indexMatch _ _).mate x.2.2⟩

noncomputable def leibniz : Rel (factors p q) (times p q).marked := by
  let go (x : (derivative p q).Obj) := joinMark p q (exchange p q (splitMark p q x))
  refine ⟨⟨go,?_,?_⟩,?_,?_⟩
  · intro x
    have e (t : Board p q) : exchange p q (exchange p q t) = t := by
      rcases t with ⟨a,b,i⟩; simp [exchange,Match.back]
    unfold go; rw [sj,e,js]
  · intro x
    change (derivative p q).sign (go x) = !((derivative p q).sign x)
    obtain ⟨t,rfl⟩ := (show ∃ t, joinMark p q t = x from ⟨_,js p q x⟩)
    unfold go; rw [sj,signJoin,signJoin]
    rcases t with ⟨a,b,i⟩
    dsimp only [exchange]
    rw [(indexMatch (p.ch a) (q.ch b)).flip i]
    cases xor (p.sign a) (q.sign b) <;> cases polarity (p.ch a) (q.ch b) i <;> rfl
  · intro x
    change (derivative p q).wt (go x) = (derivative p q).wt x
    obtain ⟨t,rfl⟩ := (show ∃ t, joinMark p q t = x from ⟨_,js p q x⟩)
    unfold go; rw [sj,weightJoin,weightJoin]; rfl
  · intro x
    have z (y : (derivative p q).Obj) : (derivative p q).ch y = 0 := by
      rcases y with (y|y)|y <;> rfl
    exact (z _).trans (z _).symm
end Seven.Packet
