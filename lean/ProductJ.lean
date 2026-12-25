import Zero
import Compose
import Actual
import BitsEuler
namespace Seven.ProductJ
open Jacobi Bit Packet

def one (s : Strict 0) : Strict 1 where
  n := s.n
  a := (up s).s.a
  dec := (up s).s.dec
  minPart i h := by change 1 ≤ (up s).s.a i; have := (up s).above i h; omega
  tail := (up s).s.tail
def gap (s : Strict 1) : Gap 0 where
  s := ⟨s.n,s.a,s.dec,fun _ _ => Nat.zero_le _,s.tail⟩
  k := s.n
  bound := Nat.le_refl _
  above i h := s.minPart i h
  below _i e h := False.elim ((Nat.not_lt_of_le e) h)
theorem fromOne (s : Strict 0) : down (gap (one s)) = s := downUp s
theorem toOne (s : Strict 1) : one (down (gap s)) = s := by
  have aux (x : Strict 1) (h : gap x = gap s) : x=s := by
    have ha : x.a=s.a := congrArg (fun g => g.s.a) h
    have hn : x.n=s.n := congrArg (fun g => g.s.n) h
    cases x; cases s; cases hn; cases ha; rfl
  exact aux _ (upDown (gap s))
theorem oneCost (s : Strict 0) : total (one s).a (one s).n = size s := upCost s

abbrev Raw := Strict 0 × Strict 0 × Strict 0
abbrev J : Packet where
  Obj := Raw
  sign x := xor (decide ((x.1.n+x.2.1.n)%2=1)) (decide (x.2.2.n%2=1))
  wt x := 14*((total x.1.a x.1.n:Int)+size x.2.1+size x.2.2)
  ch x := (x.1.n:Int)-x.2.1.n
abbrev series : Packet := ⟨Int,Shift.color,fun j => 7*Shift.tri j,id⟩

def sets (x : Raw) : Sets (J.ch x) := ⟨x.1,one x.2.1,rfl⟩
noncomputable def bits (x : Raw) := toBits (size x.2.2+(sets x).remove.glue.size) x.2.2
theorem bitsBack (x : Raw) : fromBits (bits x) = x.2.2 :=
  encodeBits _ _ (Nat.le_add_right _ _)

noncomputable def make (x : Raw) : Term (J.ch x) where
  box := (sets x).remove
  ds := bits x
  canonical := by rw [priceOne,bitsBack]; exact bitLength _ _

noncomputable def split {j : Int} (t : Term j) : Raw :=
  let r := Sets.insert t.box
  (r.pos,down (gap r.neg),fromBits t.ds)
theorem splitMake (x : Raw) : split (make x) = x := by
  simp only [split,make,Sets.fromSets,bitsBack,sets,fromOne]
theorem chargeSplit {j : Int} (t : Term j) : J.ch (split t) = j :=
  (Sets.insert t.box).charge

theorem extSets {i j : Int} (s : Sets i) (t : Sets j) (e : i=j)
    (p : s.pos=t.pos) (n : s.neg=t.neg) : HEq s t := by
  subst i
  cases s; cases t; cases p; cases n; rfl

theorem makeSplit {j : Int} (t : Term j) :
    HEq (make (split t)) t := by
  have a := extSets (sets (split t)) (Sets.insert t.box) (chargeSplit t) rfl (toOne _)
  have b : HEq (sets (split t)).remove t.box := by
    have aux {i : Int} (s : Sets i) (h : i=j) (q : HEq s (Sets.insert t.box)) :
        HEq s.remove t.box := by subst i; cases q; exact heq_of_eq (Sets.fromPieces _)
    exact aux _ (chargeSplit t) a
  have sz : (sets (split t)).remove.glue.size = t.box.glue.size := by
    have aux {i : Int} (s : Rows.Pieces i) (h : i=j) (q : HEq s t.box) :
        s.glue.size=t.box.glue.size := by subst i; cases q; rfl
    exact aux _ (chargeSplit t) b
  have ds : bits (split t) = t.ds := by
    unfold bits
    rw [sz]
    change toBits (size (fromBits t.ds)+t.box.glue.size) (fromBits t.ds) = _
    rw [← priceOne,← t.canonical,decodeBits]
  have aux {i : Int} (s : Term i) (h : i=j) (p : HEq s.box t.box) (n : s.ds=t.ds) :
      HEq s t := by subst i; cases s; cases t; cases p; cases n; rfl
  exact aux _ (chargeSplit t) b ds

noncomputable def enter : (J.plus series.neg).Obj → (Gaussian.jacobi 7 0).Obj
  | .inl x => ⟨J.ch x,.inl (make x)⟩
  | .inr j => ⟨j,.inr ()⟩
noncomputable def leave : (Gaussian.jacobi 7 0).Obj → (J.plus series.neg).Obj
  | ⟨_,.inl t⟩ => .inl (split t)
  | ⟨j,.inr _⟩ => .inr j

theorem left (x : (J.plus series.neg).Obj) : leave (enter x) = x := by
  cases x with
  | inl x => exact congrArg Sum.inl (splitMake x)
  | inr _ => rfl
theorem right (x : (Gaussian.jacobi 7 0).Obj) : enter (leave x) = x := by
  rcases x with ⟨j,t|u⟩
  · have aux {i : Int} (p : Term i) (h : i=j) (e : HEq p t) :
        (⟨i,.inl p⟩ : (Gaussian.jacobi 7 0).Obj) = ⟨j,.inl t⟩ := by
      subst i; cases e; rfl
    exact aux _ (chargeSplit t) (makeSplit t)
  · rfl

noncomputable def relation : Rel J series := by
  apply pullCancel (Gaussian.productSum 7 0) enter leave left right
  · rintro (x|j)
    · change J.sign x = xor (chargeSign (J.ch x)) (Euler.parity (bits x))
      have h : chargeSign (J.ch x) = decide ((x.1.n+x.2.1.n)%2=1) := parityLengths (make x)
      rw [h,bitParity,bitsBack]
    · rfl
  · rintro (x|j)
    · have h := Gaussian.productWeight (make x) 7 0
      dsimp only [make] at h
      rw [Sets.fromSets,priceOne,bitsBack] at h
      change 14*((total x.1.a x.1.n:Int)+size x.2.1+size x.2.2) =
        (Gaussian.jacobi 7 0).wt ⟨J.ch x,.inl (make x)⟩
      refine Eq.trans ?_ h.symm
      change _ = 7*(2*((total x.1.a x.1.n:Int)+total (one x.2.1).a (one x.2.1).n+
        size x.2.2))+2*0*(J.ch x)
      rw [oneCost]; omega
    · change 7*Shift.tri j = 7*(j*(j-1))+2*0*j
      unfold Shift.tri; omega
  · intro x; cases x <;> rfl
end Seven.ProductJ


namespace Seven.Packet
def timesRel {p q : Packet} (m : Rel p q) (r : Packet) : Rel (p.times r) (q.times r) := by
  let X := plus (p.times r) (neg (q.times r))
  let Y := (plus p q.neg).times r
  let f : X.Obj → Y.Obj
    | .inl (x,z) => (.inl x,z)
    | .inr (x,z) => (.inr x,z)
  let g : Y.Obj → X.Obj
    | (.inl x,z) => .inl (x,z)
    | (.inr x,z) => .inr (x,z)
  apply pullCancel (p:=X) (spectator m r) f g
  · intro x; cases x <;> rfl
  · rintro ⟨x|x,z⟩ <;> rfl
  · rintro (⟨x,z⟩|⟨x,z⟩)
    · rfl
    · change (!(xor (q.sign x) (r.sign z))) = xor (!(q.sign x)) (r.sign z)
      cases q.sign x <;> cases r.sign z <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
end Seven.Packet
namespace Seven.Reduction
open Packet Bit Jacobi

abbrev outside (k n : Nat) : Packet where
  Obj := Nat × Ordinary k n × Rows × Rows × Rows
  sign _ := Shift.color n
  wt x := 2*(x.2.1.val.size:Int)+Shift.term k x.1 n+
    14*((x.2.2.1.size:Int)+x.2.2.2.1.size+x.2.2.2.2.size)
  ch x := x.1

abbrev summands (k n : Nat) := ProductJ.series.times (outside k n)
abbrev products (k n : Nat) := ProductJ.J.times (outside k n)
abbrev holes (k n : Nat) : Packet where
  Obj := Gap n × Focus k n
  sign x := xor (decide (x.1.s.n%2=1)) ((extra k n).sign x.2)
  wt x := 14*(total x.1.s.a x.1.s.n:Int)+(extra k n).wt x.2
  ch x := (x.1.s.n:Int)+(extra k n).ch x.2

abbrev deletion (k n : Nat) := (packet n).times (extra k n)
abbrev ends (k n : Nat) := (products k n).plus (holes k n).neg
def unwrap (k n : Nat) : (ends k n).Obj → (deletion k n).Obj
  | .inl ((a,b,c),v,p,z) => (.inl (v,a),p,b,c,z)
  | .inr (g,x) => (.inr g,x)
def wrap (k n : Nat) : (deletion k n).Obj → (ends k n).Obj
  | (.inl (v,a),p,b,c,z) => .inl ((a,b,c),v,p,z)
  | (.inr g,x) => .inr (g,x)

noncomputable def deleteProduct (k n : Nat) : Rel (products k n) (holes k n) := by
  apply pullCancel (p:=ends k n) (spectator (delete n) (extra k n)) (unwrap k n) (wrap k n)
  · intro x; cases x <;> rfl
  · rintro ⟨x|x,y⟩ <;> rfl
  · rintro (⟨⟨a,b,c⟩,v,p,z⟩|⟨g,x⟩)
    · have eq (a : Nat) : Shift.color a = decide (a%2=1) := by
        unfold Shift.color; apply Bool.eq_iff_iff.mpr; simp; omega
      have add (a b : Nat) : decide ((a+b)%2=1) = xor (decide (a%2=1)) (decide (b%2=1)) := by
        by_cases u : a%2=1 <;> by_cases v : b%2=1 <;> simp [u,v] <;> omega
      change xor (xor (decide ((a.n+b.n)%2=1)) (decide (c.n%2=1))) (Shift.color n) =
        xor (decide (a.n%2=1)) (xor (Shift.color n) (xor (Shift.color b.n) (Shift.color c.n)))
      rw [eq b.n,eq c.n,add]
      cases decide (a.n%2=1) <;> cases decide (b.n%2=1) <;>
        cases decide (c.n%2=1) <;> cases Shift.color n <;> rfl
    · change (!(xor (decide (g.s.n%2=1)) ((extra k n).sign x))) =
        xor (!(decide (g.s.n%2=1))) ((extra k n).sign x)
      cases decide (g.s.n%2=1) <;> cases (extra k n).sign x <;> rfl
  · rintro (⟨⟨a,b,c⟩,v,p,z⟩|⟨g,x⟩)
    · change (products k n).wt ((a,b,c),v,p,z) =
        (deletion k n).wt (.inl (v,a),p,b,c,z)
      rw [weight k n v a (p,b,c,z)]
      simp only [size,Int.natCast_add]; omega
    · rfl
  · rintro (⟨⟨a,b,c⟩,v,p,z⟩|⟨g,x⟩)
    · change (a.n:Int)-b.n+v = (↑(v+a.n):Int)+ -(b.n:Int)
      omega
    · rfl
end Seven.Reduction

namespace Seven.Reduction
open Packet Bit Jacobi Gaussian
theorem outsideBound (k n : Nat) :
    Proper ((outside k n).eval (-14)).wt := by
  have hp : Proper (fun j : Nat => (j:Int)) := ⟨⟨0,fun _ => by simp⟩,Rays.intBox⟩
  apply smaller (hp.add (ordinaryProper.add reciprocalProper))
    (fun x => (x.1,x.2.1.val,x.2.2)) _ (-(Shift.pent n+2*k*n))
  · rintro ⟨v,p,z⟩
    change (v:Int)+((p.val.size:Int)+inverseEuler.wt z) ≤
      2*(p.val.size:Int)+Shift.term k v n+inverseEuler.wt z- -14*v+ _
    rw [show Shift.term k v n=Shift.pent n+2*k*n+14*(v:Int)*n by unfold Shift.term; grind]
    have h := Int.mul_nonneg (show 0 ≤ 14*(v:Int) by omega) (show 0 ≤ (n:Int) by omega)
    omega
  rintro ⟨v,p,z⟩ ⟨v',p',z'⟩ e
  obtain ⟨u,t⟩ := Prod.mk.inj e
  exact Prod.ext u (Prod.ext (Subtype.ext (Prod.mk.inj t).1) (Prod.mk.inj t).2)

theorem factorBound : Proper (ProductJ.J.eval (-14)).wt := by
  apply smaller (staircaseProper.add (staircaseProper.add staircaseProper)) id
    (fun _ _ e => e) 21
  rintro ⟨a,b,c⟩
  have x := gapLower 0 a
  have y := gapLower 0 b
  have z := gapLower 0 c
  change (a.n:Int)+a.rest.size+((b.n:Int)+b.rest.size+((c.n:Int)+c.rest.size)) ≤
    14*((total a.a a.n:Int)+size b+size c)- -14*((a.n:Int)-b.n)+21
  unfold size
  omega

theorem tensorBound {p q : Packet} (hp : Proper (p.eval (-14)).wt)
    (hq : Proper (q.eval (-14)).wt) : Proper ((p.times q).eval (-14)).wt := by
  apply smaller (hp.add hq) id (fun _ _ e => e) 0
  intro x
  change p.wt x.1- -14*p.ch x.1 + (q.wt x.2- -14*q.ch x.2) ≤
    p.wt x.1+q.wt x.2- -14*(p.ch x.1+q.ch x.2)+0
  omega

theorem finiteAt {p : Packet} (hp : Proper (p.eval (-14)).wt) (w l : Int) :
    Listed (SlotAt p w l) := by
  apply (hp.slice (w- -14*l)).emb (fun x => ⟨x.val,by
    change p.wt x.val- -14*p.ch x.val=w- -14*l
    rw [x.property.1,x.property.2]⟩)
  intro x y e; have u := congrArg Subtype.val e; exact Subtype.ext u

theorem sumProper : Proper (ProductJ.series.eval (-14)).wt := by
  apply smaller (Rays.jacProper (-1)) id (fun _ _ e => e) 0
  intro j
  change 7*(Shift.tri j-2*(-1)*j) ≤ 7*Shift.tri j- -14*j+0
  omega

theorem holesProper (k n : Nat) : Proper (holes k n).wt := by
  apply smaller (gapProper k n 0) id (fun _ _ e => e) 0
  intro x
  change 14*((total x.1.s.a x.1.s.n:Int)-0*x.1.s.n)+
    ((extra k n).wt x.2-14*0*(extra k n).ch x.2) ≤
    14*(total x.1.s.a x.1.s.n:Int)+(extra k n).wt x.2+0
  simp

noncomputable def localPath (k n : Nat) (w l : Int) :
    Match.Bound (tone (summands k n) w l) (tone (holes k n) w l) :=
  Match.chain (endpoints (timesRel (swapRel ProductJ.relation) (outside k n)) w l)
    (endpoints (deleteProduct k n) w l)
    (finiteAt (tensorBound sumProper (outsideBound k n)) w l)
    (finiteAt (tensorBound factorBound (outsideBound k n)) w l)
    (listedSlot (holesProper k n) w l)
end Seven.Reduction

namespace Seven.Packet
def assemble {p q : Packet}
    (m : ∀ w l, Match.Bound (tone p w l) (tone q w l)) : Rel p q := by
  let d := plus p (neg q)
  let r (w l : Int) := rejoin w l (m w l)
  let step (x : d.Obj) := ((r (d.wt x) (d.ch x)).mate ⟨x,rfl,rfl⟩).val
  have e (w l : Int) (y : SlotAt d w l) : step y.val = ((r w l).mate y).val := by
    rcases y with ⟨y,f,g⟩; subst w; subst l; rfl
  refine ⟨⟨step,?_,?_⟩,?_,?_⟩
  · intro x
    exact (e _ _ ((r _ _).mate ⟨x,rfl,rfl⟩)).trans
      (congrArg Subtype.val ((r _ _).back ⟨x,rfl,rfl⟩))
  · intro x; exact (r _ _).flip ⟨x,rfl,rfl⟩
  · intro x; exact ((r _ _).mate ⟨x,rfl,rfl⟩).property.1
  · intro x; exact ((r _ _).mate ⟨x,rfl,rfl⟩).property.2

def reflRel (p : Packet) : Rel p p where
  mate := Sum.swap
  back := by intro x; cases x <;> rfl
  flip := by
    intro x
    cases x with
    | inl _ => rfl
    | inr _ => exact (Bool.not_not _).symm
  weight := by intro x; cases x <;> rfl
  charge := by intro x; cases x <;> rfl

abbrev family {I : Type} (p : I → Packet) : Packet where
  Obj := (i : I) × (p i).Obj
  sign x := (p x.1).sign x.2
  wt x := (p x.1).wt x.2
  ch x := (p x.1).ch x.2

def familyRel {I : Type} {p q : I → Packet} (m : ∀ i, Rel (p i) (q i)) :
    Rel (family p) (family q) := by
  let X := plus (family p) (neg (family q))
  let Y := family (fun i => plus (p i) (neg (q i)))
  let c : Y.Cancel := {
    mate := fun x => ⟨x.1,(m x.1).mate x.2⟩
    back := by rintro ⟨i,x⟩; simp [Match.back]
    flip := fun x => (m x.1).flip x.2
    weight := fun x => (m x.1).weight x.2
    charge := fun x => (m x.1).charge x.2 }
  let f : X.Obj → Y.Obj
    | .inl x => ⟨x.1,.inl x.2⟩
    | .inr x => ⟨x.1,.inr x.2⟩
  let g : Y.Obj → X.Obj
    | ⟨i,.inl x⟩ => .inl ⟨i,x⟩
    | ⟨i,.inr x⟩ => .inr ⟨i,x⟩
  apply pullCancel (p:=X) c f g
  · intro x; cases x <;> rfl
  · rintro ⟨i,x|x⟩ <;> rfl
  all_goals intro x; cases x <;> rfl
end Seven.Packet

namespace Seven.Reduction
open Packet
noncomputable def eliminate (k n : Nat) : Rel (summands k n) (holes k n) :=
  assemble (localPath k n)

abbrev trunc (k b : Nat) := family (fun i : Fin (b+1) => summands k i.val)
abbrev gaps (k b : Nat) := family (fun i : Fin (b+1) => holes k i.val)
noncomputable def eliminateThrough (k b : Nat) : Rel (trunc k b) (gaps k b) :=
  familyRel (fun i => eliminate k i.val)

theorem truncatedFinite (k b : Nat) (w l : Int) :
    Listed (SlotAt (trunc k b) w l) ∧ Listed (SlotAt (gaps k b) w l) := by
  have bounded (p : Fin (b+1) → Packet) (h : ∀ i, Listed (SlotAt (p i) w l)) :
      Listed (SlotAt (family p) w l) := by
    have f : Listed (Fin (b+1)) := ⟨List.finRange _,by simp⟩
    let lift (x : SlotAt (family p) w l) : (i : Fin (b+1)) × SlotAt (p i) w l :=
      ⟨x.val.1,x.val.2,x.property⟩
    apply (f.sigma h).emb lift
    intro x y e
    exact Subtype.ext (congrArg (fun z => (⟨z.1,z.2.val⟩ : (family p).Obj)) e)
  exact ⟨bounded _ (fun _ => finiteAt (tensorBound sumProper (outsideBound _ _)) _ _),
    bounded _ (fun _ => listedSlot (holesProper _ _) _ _)⟩
end Seven.Reduction
