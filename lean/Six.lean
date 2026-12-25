import EulerPort
import Certificate
namespace Seven.Exit.Concrete
open Packet Wiring Quint.Rows7 Quint.Rows7.Normalize
open Gaussian
theorem markedProper {p : Packet} (h : Proper p.wt) : Proper p.marked.wt := by
  obtain ⟨⟨b,hb⟩,hx⟩ := h
  refine ⟨⟨b,fun x => hb x.1⟩,?_⟩
  intro n
  let T := {x : p.Obj // p.wt x ≤ n}
  let U (x : T) := Fin (p.ch x.val).natAbs
  have k : Listed ((x : T) × U x) := (hx n).sigma (fun x => ⟨List.finRange (p.ch x.val).natAbs,by intro i; exact List.mem_finRange i⟩)
  let g (x : (x : T) × U x) : p.marked.Obj := ⟨x.1.val,x.2⟩
  apply k.emb (fun x => ⟨⟨x.val.1,x.property⟩,x.val.2⟩)
  intro x y e
  exact Subtype.ext (congrArg g e)

abbrev normalizer := (Gaussian.normalized 0).marked.neg
abbrev residual := (invWord [x1,x2,x3]).times normalizer
theorem residualProper : Proper residual.wt :=
  (invWordProper _).add (markedProper (p:=normalized 0) (proper 0))
abbrev term (k : Key) := (data k).times residual
abbrev Fiber (N : Nat) (k : Key) := {x : (term k).Obj // (term k).wt x = 2*(N:Int)}
abbrev Family (N : Nat) (B : Key → Type) (k : Key) :=
  Sum {_x : Fiber N k // k.1 < 7} {_x : B k // 7 ≤ k.1}
variable {B : Key → Type}
def hue (N : Nat) (b : ∀ k, B k → Bool) (k : Key) : Family N B k → Bool
  | .inl x => (term k).sign x.val.val
  | .inr x => b k x.val

theorem listed (N : Nat) (h : ∀ k, Listed (B k)) (k : Key) : Listed (Family N B k) := by
  have l : Listed (Fiber N k) := ((finiteData k).add residualProper).slice _
  apply (l.sum (h k)).emb (Sum.map Subtype.val Subtype.val)
  rintro (x|x) (y|y) e <;> simp at e ⊢ <;> exact Subtype.ext e

variable (N : Nat) (b : ∀ k, B k → Bool)
abbrev live (k : Key) := Exit.Payload N (Family N B) k
def includeLow (k : Key) (h : k.1 < 7) (x : Fiber N k) : live (B:=B) N k :=
  ⟨.inr (.inl ⟨x,h⟩),by change k.1 ≠ 8 ∧ k.1 < 20; omega⟩
def low (k : Key) (h : k.1 < 7) : live (B:=B) N k → Fiber N k
  | ⟨.inl (p,t),g⟩ => False.elim (by change valid k.1 p.rank t at g; unfold valid at g; omega)
  | ⟨.inr (.inl x),_⟩ => x.val
  | ⟨.inr (.inr x),_⟩ => False.elim (by have := x.property; omega)
theorem includeLow_low (k : Key) (h : k.1 < 7) (x : live (B:=B) N k) :
    includeLow N k h (low N k h x) = x := by
  rcases x with ⟨⟨p,t⟩|x|x,g⟩
  · change valid k.1 p.rank t at g; unfold valid at g; omega
  · rfl
  · have := x.property; omega
theorem colorLow (k : Key) (h : k.1 < 7) (x : live (B:=B) N k) :
    Exit.paint N (hue N b) k x = (term k).sign (low N k h x).val := by
  rw [← includeLow_low N k h x]; rfl

def liftRow {t : Terms} (small : ∀ i : Fin t.length, (t.get i).2.1 < 7)
    (m : Cancel (out t)) : Closed (Exit.paint N (hue N b)) t := by
  let a := (out t).times residual
  let r := spectator m residual
  let U := Port (live (B:=B) N) t
  let f (x : U) : a.Obj :=
    let y := (low N _ (small x.1) x.2).val
    (⟨x.1,y.1⟩,y.2)
  have cost (x : U) : a.wt (f x)=2*(N:Int) := (low N _ (small x.1) x.2).property
  let g (x : a.Obj) (h : a.wt x=2*(N:Int)) : U :=
    ⟨x.1.1,includeLow N _ (small x.1.1) ⟨(x.1.2,x.2),h⟩⟩
  have gf (x : U) : g (f x) (cost x) = x := by
    rcases x with ⟨i,x⟩
    exact congrArg (fun y => (⟨i,y⟩ : U)) (includeLow_low N _ (small i) x)
  let s := shade (Exit.paint N (hue N b)) t
  have e (x : U) : s x = a.sign (f x) := by
    change xor (t.get x.1).1 (Exit.paint N (hue N b) _ x.2) = _
    rw [colorLow N b _ (small x.1)]
    exact (Bool.xor_assoc _ _ _).symm
  let go (x : U) := g (r.mate (f x)) ((r.weight _).trans (cost x))
  have fg (x : U) : f (go x) = r.mate (f x) := rfl
  refine ⟨go,?_,?_⟩
  · intro x
    have h : f (go (go x)) = f x := by rw [fg,fg,r.back]
    have inj (y z : U) (eq : f y=f z) : y=z := by
      have eq' : (⟨f y,cost y⟩ : {x : a.Obj // a.wt x=2*(N:Int)}) = ⟨f z,cost z⟩ := Subtype.ext eq
      exact (gf y).symm.trans ((congrArg (fun x => g x.val x.property) eq').trans (gf z))
    exact inj _ _ h
  · intro x
    change s (go x) = !(s x)
    rw [e,e,fg]; exact r.flip _

noncomputable def allEuler : EulerRows (Exit.paint N (hue N b)) :=
  ⟨liftRow N b (by decide) R1,liftRow N b (by decide) R2,liftRow N b (by decide) R3,
   liftRow N b (by decide) R4,liftRow N b (by decide) R5,liftRow N b (by decide) R6⟩

structure RemainingSix (s : ∀ k, B k → Bool) where
  cut0 : Closed s (u0 false)
  cut1 : Closed s (u1 false)
  cut2 : Closed s (u2 false)
  cubic1 : Closed s c1
  cubic2 : Closed s c2
  cubic3 : Closed s c3

noncomputable def certificate (h : ∀ k, Listed (B k))
    (r : RemainingSix (Exit.paint N (hue N b))) : Certificate N :=
  ⟨Family N B,hue N b,listed N h,
    ⟨r.cut0,r.cut1,r.cut2,r.cubic1,r.cubic2,r.cubic3,allEuler N b⟩⟩
end Seven.Exit.Concrete
