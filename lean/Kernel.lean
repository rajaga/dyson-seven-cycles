import CutoffGrid
import DropZero
namespace Seven.Reduction.Kernel
open Packet Gaussian Shift
abbrev J := normalized
abbrev V (a c d e : Int) := (J a).times ((J c).times ((J d).times (J e)))
abbrev Y (a : Int) := passive (J a)
abbrev L (a c d e b : Int) :=
  (Y (a-b)).times ((Y (c-b)).times ((Y (d-b)).times (Y (e-b))))
abbrev T := Int × Int × Int × Int

def up (h : Int) (x : T) : T := (x.1+h,x.2.1+h,x.2.2.1+h,x.2.2.2+h)
theorem graded (k : Nat) (a c d e : Int) (h : a+c+d+e=11+k) (b : Int) (x : T) :
    total k (V a c d e) b x = (L a c d e b).wt x := by
  rcases x with ⟨i,j,l,m⟩
  change G a i+(G c j+(G d l+G e m))-14*b*(i+(j+(l+m)))+adjust k b =
    G (a-b) i+(G (c-b) j+(G (d-b) l+G (e-b) m))
  unfold G adjust; grind

theorem properL (a c d e b : Int) : Proper (L a c d e b).wt :=
  (proper _).add ((proper _).add ((proper _).add (proper _)))

def action (k : Nat) (a c d e : Int) (h : a+c+d+e=11+k) : FourAction k (V a c d e) where
  up := up
  undo := by
    rintro r ⟨i,j,l,m⟩; simp [up]; grind
  color := by
    rintro r ⟨i,j,l,m⟩
    change xor (color (i+r)) (xor (color (j+r)) (xor (color (l+r)) (color (m+r)))) =
      xor (color i) (xor (color j) (xor (color l) (color m)))
    have t := Quint.Rows7.addColor
    rw [t,t,t,t]
    cases color r <;> cases color i <;> cases color j <;> cases color l <;> cases color m <;> rfl
  charge := by
    rintro r ⟨i,j,l,m⟩
    change i+r+(j+r+(l+r+(m+r)))=i+(j+(l+m))+4*r
    grind
  translate := by
    rintro b r ⟨i,j,l,m⟩
    rw [graded k _ _ _ _ h,graded k _ _ _ _ h]
    change G (a-b) (i+r)+(G (c-b) (j+r)+(G (d-b) (l+r)+G (e-b) (m+r))) =
      G (a-(b-7*r)) i+(G (c-(b-7*r)) j+(G (d-(b-7*r)) l+G (e-(b-7*r)) m))
    unfold G; grind
  finite := by
    intro b
    rw [funext (graded k a c d e h b)]
    exact properL _ _ _ _ _

def sampleIso (k : Nat) (a c d e : Int) (h : a+c+d+e=11+k) (b : Int) :
    Iso ((V a c d e).eval (14*b)) (offset (L a c d e b) (-(adjust k b))) where
  f := id
  g := id
  gf _ := rfl
  fg _ := rfl
  color _ := rfl
  cost x := by
    change (V a c d e).wt x - 14*b*(V a c d e).ch x =
      (L a c d e b).wt x + -(adjust k b)
    rw [← graded k a c d e h]; unfold total; omega
  deg _ := rfl

def vanish (a c d e b : Int) (z : b=a ∨ b=c ∨ b=d ∨ b=e) :
    Cancel (L a c d e b) := by
  let f (j : Int) : Cancel (Y (j-j)) := by rw [Int.sub_self]; exact zeroSum 0 (.inl rfl)
  by_cases x : b=a
  · subst b; exact spectator (f a) _
  by_cases y : b=c
  · subst b; exact Exit.Differential.underneath _ (spectator (f c) _)
  by_cases w : b=d
  · subst b; exact Exit.Differential.underneath _ (Exit.Differential.underneath _ (spectator (f d) _))
  have h : b=e := by omega
  subst b
  exact Exit.Differential.underneath _ (Exit.Differential.underneath _ (Exit.Differential.underneath _ (f e)))
end Seven.Reduction.Kernel
