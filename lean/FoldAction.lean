import EvaluateFold
namespace Seven.Reduction
open Gaussian Packet Four
abbrev Wfold (k : Nat) : Packet := {family (anchor k) with ch := fun x => x.1}
def sampledIso (k b : Nat) : Iso ((Wfold k).eval (14*b)) (sampled k b) where
  f := id
  g := id
  gf _ := rfl
  fg _ := rfl
  color _ := rfl
  cost _ := Int.sub_eq_add_neg
  deg _ := rfl

noncomputable def Wnode (k b : Nat) (hk : k ≤ 2) (hb : b ≤ 6) :
    Rel ((Wfold k).eval (14*b)) (value k b) :=
  Iso.transport (sampledIso k b) (Iso.idIso _) (evaluateFold k b hk hb)
def liftW (k : Nat) (h : Int) (x : (Wfold k).Obj) : (Wfold k).Obj :=
  ⟨x.1+4*h,⟨x.2.1.val,by
    have e : (x.1+4*h)%4 = x.1%4 := by omega
    change x.2.1.val.2.size%7=5 ∧ x.2.1.val.2.rank ≤ (k:Int)+7*((x.1+4*h)%4-x.2.1.val.1)
    rw [e]; exact x.2.1.property⟩,x.2.2⟩
theorem wext (k : Nat) (x y : (Wfold k).Obj) (a : x.1=y.1)
    (b : x.2.1.val=y.2.1.val) (c : x.2.2=y.2.2) : x=y := by
  rcases x with ⟨l,p,z⟩; rcases y with ⟨r,q,u⟩
  change l=r at a; subst r
  exact congrArg (fun t => (⟨l,t⟩ : (Wfold k).Obj)) (Prod.ext (Subtype.ext b) c)

theorem liftBack (k : Nat) (h : Int) (x : (Wfold k).Obj) :
    liftW k (-h) (liftW k h x)=x := by
  refine wext k (liftW k (-h) (liftW k h x)) x ?_ rfl rfl
  change x.1+4*h+4*(-h)=x.1
  omega

def adjust (k : Nat) (b : Int) := 4*b*(7+b)-2*b*(11+k)
def energy (k : Nat) (b : Int) (x : (Wfold k).Obj) :=
  (Wfold k).wt x - 14*b*x.1 + adjust k b

theorem translateW (k : Nat) (b h : Int) (x : (Wfold k).Obj) :
    energy k b (liftW k h x) = energy k (b-7*h) x := by
  let l := x.1
  let a := 7*Shift.tri x.2.1.val.1+2*(x.2.1.val.2.size:Int)
  let c := inverseEuler.wt x.2.2
  change a+foldCost k ((l+4*h)%4) ((l+4*h)/4)+c-14*b*(l+4*h)+adjust k b =
    a+foldCost k (l%4) (l/4)+c-14*(b-7*h)*l+adjust k (b-7*h)
  rw [show (l+4*h)%4=l%4 by omega,show (l+4*h)/4=l/4+h by omega]
  have e : l=l%4+4*(l/4) := by omega
  unfold foldCost adjust
  generalize l%4=r at *
  generalize l/4=d at *
  rw [e]
  grind

theorem energyFinite (k : Nat) (hk : k ≤ 2) (b : Int) : Proper (energy k b) := by
  let r := (b%7).toNat
  have e : (r:Int)=b%7 := by unfold r; omega
  have h := sampledFinite k r hk (by omega)
  have t : Proper (energy k r) := by
    apply smaller h id (fun _ _ z => z) (-adjust k r)
    intro x
    have g := (sampledIso k r).cost x
    change (Wfold k).wt x-14*(r:Int)*x.1 = (sampled k r).wt x at g
    unfold energy
    rw [g, id_eq]; omega
  apply smaller t (liftW k (-(b/7))) _ 0
  · intro x; rw [translateW,show (r:Int)-7*(-(b/7))=b by omega,Int.add_zero]; exact Int.le_refl _
  · intro x y z
    exact (liftBack k _ x).symm.trans ((congrArg (liftW k _) z).trans (liftBack k _ y))
end Seven.Reduction
