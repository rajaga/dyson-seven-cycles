import Whole
namespace Seven.Zero
open Rows

-- m=0 in Dyson's map requires a nonempty input in the inverse direction.
def pop0 (q : Rows) : Rows where
  row i := if i < q.row 0 - 1 then q.row (i+1)+1 else 0
  len := q.row 0 - 1
  mono := by
    intro i j e
    have := q.mono (i+1) (j+1) (by omega)
    split <;> split <;> omega
  pos := by intro i; split <;> omega

theorem low0 (q : Rows) : (pop0 q).rank ≤ (0:Int)+2 := by
  have := q.mono 0 (0+1) (by omega)
  unfold rank pop0
  simp only
  split <;> omega

theorem fromPush (p : Rows) (h : p.rank ≤ (0:Int)+2) :
    pop0 (p.push 0 h) = p := by
  apply extRow
  intro i
  have := p.pos i
  change (if i < p.len + 0 + 1 - 1 then p.row i - 1 + 1 else 0) = p.row i
  split <;> omega

theorem fromPop (q : Rows) (h : 0 ≤ q.rank) (u : q.size ≠ 0) :
    (pop0 q).push 0 (low0 q) = q := by
  have r : 0 < q.row 0 := by
    apply Classical.byContradiction
    intro t
    have a : q.len = 0 := by have := q.pos 0; omega
    exact u (by simp [Rows.size,a,total])
  apply extRow
  intro i
  unfold rank at h
  cases i with
  | zero => simp only [push,pushRow,pop0]; omega
  | succ i =>
    have := q.pos (i+1)
    simp only [push,pushRow,pop0]
    split <;> omega

def a (b : Bool) : Nat := if b then 2 else 0
noncomputable def cross : (b : Bool) → Low (a b) → Rows
  | false, p => pop0 p.val.star
  | true, p => (p.val.push 0 (canPush (m:=0) p)).star

theorem crossLow (b : Bool) (p : Low (a b)) : ¬good (a (!b)) 0 (cross b p) := by
  apply (actual _ _).mpr
  cases b
  · exact low0 p.val.star
  · change ((p.val.push 0 _).star).rank ≤ (0:Int)
    rw [starRank]
    have := p.val.high 0 (canPush (m:=0) p)
    omega

abbrev cost0 (b : Bool) (x : Tail) := cost (a b) (.inl x) + b.toNat
theorem pair (b : Bool) (p : Low (a b)) (h : p.val.size+b.toNat ≠ 0) :
    cross (!b) ⟨cross b p,crossLow b p⟩ = p.val ∧
    (cross b p).size+(!b).toNat = p.val.size+b.toNat := by
  cases b
  · have l : p.val.rank ≤ 0 := (actual _ _).mp p.property
    have t := fromPop p.val.star (by rw [starRank]; omega) (by rw [starSize]; exact h)
    have e := congrArg Rows.size t
    rw [gain,starSize] at e
    constructor
    · exact (congrArg Rows.star t).trans (starStar _)
    · exact e
  · constructor
    · change pop0 (p.val.push 0 _).star.star = p.val
      rw [starStar,fromPush]
    · change (p.val.push 0 _).star.size+0 = p.val.size+1
      rw [starSize,gain]

abbrev T := Bool × Tail
noncomputable def pack (b : Bool) : Sum Tail (Low (a b)) → T
  | .inl x => (b,x)
  | .inr p => (!b,0,cross b p)
noncomputable def go (x : T) := pack x.1 (route (a x.1) (.inl x.2))
def s (x : T) := xor x.1 (decide (x.2.1%2=1))
def w (x : T) := cost0 x.1 x.2

theorem spec (x : T) (h : w x ≠ 0) :
    go (go x) = x ∧ w (go x) = w x ∧ s (go x) = !(s x) := by
  obtain ⟨b,x⟩ := x
  have e := routeBack (a b) (.inl x)
  have t := costEq (a b) (.inl x)
  have u := Reduction.parity (a b) (.inl x)
  cases r : route (a b) (.inl x) with
  | inl y =>
    rw [r] at e t u
    have g : go (b,x) = (b,y) := by unfold go; dsimp only; rw [r]; rfl
    rw [g]
    refine ⟨?_,congrArg (fun n => n+b.toNat) t,?_⟩
    · unfold go; dsimp only; rw [e]; rfl
    · change decide (y.1%2=1) = !(decide (x.1%2=1)) at u
      unfold s; dsimp only; rw [u]
      cases b <;> cases decide (x.1%2=1) <;> rfl
  | inr p =>
    rw [r] at e
    have q : x = (0,p.val) := (Sum.inl.inj e).symm
    subst x
    have bnd : p.val.size+b.toNat ≠ 0 := by
      change p.val.size+shift (a b) 0+b.toNat ≠ 0 at h
      have f := formula (a b) 0; omega
    obtain ⟨back,wt⟩ := pair b p bnd
    have g : go (b,0,p.val) = (!b,0,cross b p) := by unfold go; dsimp only; rw [r]; rfl
    rw [g]
    refine ⟨?_,?_,?_⟩
    · change pack (!b) (route (a (!b)) (.inl (0,cross b p))) = _
      rw [route,dite_eq_right (crossLow b p),pack,back,Bool.not_not]
    · change (cross b p).size + shift (a (!b)) 0+(!b).toNat =
        p.val.size + shift (a b) 0+b.toNat
      have := formula (a b) 0
      have := formula (a (!b)) 0
      omega
    · cases b <;> rfl
end Seven.Zero

namespace Seven.Zero
open Shift Rows
def read : T → Int × Rows
  | (false,n,p) => (.ofNat n,p)
  | (true,n,p) => (.negSucc n,p)
def write : Int × Rows → T
  | (.ofNat n,p) => (false,n,p)
  | (.negSucc n,p) => (true,n,p)

theorem undo (x : T) : write (read x) = x := by rcases x with ⟨_|_,n,p⟩ <;> rfl
theorem redo (x : Int × Rows) : read (write x) = x := by rcases x with ⟨n|n,p⟩ <;> rfl
theorem totalCost (x : T) : Four.bilateralCost 0 (read x) = 2*(w x:Int) := by
  rcases x with ⟨_|_,n,p⟩
  · have h := congrArg (fun j : Nat => (j:Int)) (formula 0 n)
    change 2*(p.size:Int)+pent n+2*0*n = 2*((↑(p.size+shift 0 n+0)):Int)
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_zero,Int.natCast_one,pent] at h ⊢
    grind
  · have h := Four.negPrice 0 n p
    change Four.bilateralCost 0 (.negSucc n,p) = 2*((↑(p.size+shift 2 n+1)):Int)
    simp at h ⊢
    exact h
theorem totalColor (x : T) : Shift.color (read x).1 = s x := by
  rcases x with ⟨_|_,n,p⟩
  · change Shift.color (n:Int) = xor false (decide (n%2=1))
    have h (b : Bool) : xor false b = b := by cases b <;> rfl
    rw [h]; unfold Shift.color; apply Bool.eq_iff_iff.mpr; simp; omega
  · change Shift.color (Int.negSucc n) = xor true (decide (n%2=1))
    have h (b : Bool) : xor true b = !b := by cases b <;> rfl
    rw [h]; unfold Shift.color; apply Bool.eq_iff_iff.mpr; simp; omega

noncomputable def move (x : Int × Rows) := read (go (write x))
theorem moves (x : Int × Rows) (h : Four.bilateralCost 0 x ≠ 0) :
    move (move x) = x ∧ Four.bilateralCost 0 (move x) = Four.bilateralCost 0 x ∧
      Shift.color (move x).1 = !(Shift.color x.1) := by
  have t := totalCost (write x)
  have c := totalColor (write x)
  rw [redo] at t c
  obtain ⟨back,wt,sg⟩ := spec (write x) (by omega)
  unfold move
  rw [undo,back,redo,totalCost,wt,totalColor,sg,c,t]
  trivial
end Seven.Zero

namespace Seven.Four
open Shift
variable {a d e : Int}

def forward (d e : Int) (x : Int × Rows) := (e*(x.1+d),x.2)
def backward (d e : Int) (x : Int × Rows) := (e*x.1-d,x.2)
theorem fb (d : Int) (u : e=1 ∨ e= -1) (x : Int × Rows) :
    forward d e (backward d e x) = x := by
  rcases u with rfl|rfl <;> simp [forward,backward]
theorem bf (d : Int) (u : e=1 ∨ e= -1) (x : Int × Rows) :
    backward d e (forward d e x) = x := by
  rcases u with rfl|rfl <;> simp [forward,backward]

theorem forwardCost (h : 2*a+1=6*d+e) (u : e=1 ∨ e= -1) (x : Int × Rows) :
    3*bilateralCost a x = 3*bilateralCost 0 (forward d e x)-a*(a+1) := by
  have := bilateralTranslate a d e x.1 h u
  dsimp only [bilateralCost,forward]; grind

theorem nonzero (k v : Int) (hk : 0 ≤ k ∧ k ≤ 2) (z : a=k+7*v)
    (h : 2*a+1=6*d+e) (u : e=1 ∨ e= -1) (x : Whole a) :
    bilateralCost 0 (forward d e x.val) ≠ 0 := by
  intro f
  have t := forwardCost h u x.val
  rw [f] at t
  have r := x.property
  have q := Int.emod_add_mul_ediv (bilateralCost a x.val) 14
  apply noEmpty k v a hk z
  refine ⟨-17-24*(bilateralCost a x.val/14),?_⟩
  rw [r] at q
  grind

noncomputable def translated (k v offset : Int) (hk : 0 ≤ k ∧ k ≤ 2) (z : a=k+7*v)
    (h : 2*a+1=6*d+e) (u : e=1 ∨ e= -1) : (allTerms a offset).Cancel := by
  let f (x : Whole a) := backward d e (Zero.move (forward d e x.val))
  have r (x : Whole a) := Zero.moves _ (nonzero k v hk z h u x)
  have rel (x : Whole a) : forward d e (f x) = Zero.move (forward d e x.val) := fb d u _
  have wt (x : Whole a) : bilateralCost a (f x) = bilateralCost a x.val := by
    have t := forwardCost h u (f x)
    rw [rel,(r x).2.1] at t
    have := forwardCost h u x.val
    omega
  let m (x : Whole a) : Whole a := ⟨f x,by rw [wt]; exact x.property⟩
  refine ⟨⟨m,?_,?_⟩,?_,?_⟩
  · intro x; apply Subtype.ext
    change backward d e (Zero.move (forward d e (f x))) = x.val
    rw [rel,(r x).1,bf d u]
  · intro x
    have t := (r x).2.2
    rw [← rel] at t
    change color (f x).1 = !(color x.val.1)
    unfold color at *
    have g : ∀ i : Int, (e*(i+d))%2=(i+d)%2 := by
      intro i; rcases u with he|he <;> rw [he] <;> omega
    dsimp only [forward] at t
    have aux (i j : Int) (q : color (e*(i+d)) = !(color (e*(j+d)))) :
        color i = !(color j) := by
      have r := Bool.eq_iff_iff.mp q
      apply Bool.eq_iff_iff.mpr
      simp [color,g] at r ⊢
      omega
    exact aux _ _ t
  · intro x; exact congrArg (fun y => offset+y) (wt x)
  · intro x; rfl

noncomputable def bilateral (k v a offset : Int) (hk : 0 ≤ k ∧ k ≤ 2) (z : a=k+7*v) :
    (allTerms a offset).Cancel := by
  let t := (2*a+1)/6
  by_cases h : 2*a+1=6*t+1
  · exact translated k v offset hk z h (.inl rfl)
  by_cases g : 2*a+1=3*(2*t+1)
  · exact reflectAll a offset _ g
  have e : 2*a+1=6*(t+1)+ -1 := by unfold t at *; omega
  exact translated k v offset hk z e (.inr rfl)
end Seven.Four

namespace Seven.Packet

def rejoin {p q : Packet} (w l : Int)
    (m : Match.Bound (tone p w l) (tone q w l)) :
    Match (SlotAt (plus p (neg q)) w l) (tone (plus p (neg q)) w l) := by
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
  have e (x : SlotAt d w l) : tone d w l x = s (g x) := by rcases x with ⟨x|x,h⟩ <;> rfl
  refine ⟨fun x => f (m.mate (g x)),?_,?_⟩
  · intro x; rw [gf,m.back,fg]
  · intro x
    change tone d w l (f (m.mate (g x))) = !(tone d w l x)
    rw [e,e,gf]
    exact m.flip _

def gather (p : Packet) (z : ∀ x, p.ch x = 0)
    (m : ∀ w, Match (SlotAt p w 0) (tone p w 0)) : Cancel p where
  mate x := ((m (p.wt x)).mate ⟨x,rfl,z x⟩).val
  back x := by
    have aux (w : Int) (y : SlotAt p w 0) :
        ((m (p.wt y.val)).mate ⟨y.val,rfl,z y.val⟩).val = ((m w).mate y).val := by
      rcases y with ⟨y,e,h⟩; subst w; rfl
    exact (aux _ ((m _).mate ⟨x,rfl,z x⟩)).trans (congrArg Subtype.val ((m _).back ⟨x,rfl,z x⟩))
  flip x := (m _).flip ⟨x,rfl,z x⟩
  weight x := ((m _).mate ⟨x,rfl,z x⟩).property.1
  charge x := ((m _).mate ⟨x,rfl,z x⟩).property.2.trans (z x).symm
end Seven.Packet

namespace Seven.Four
open Packet
noncomputable def expandAll (k : Nat) (hk : k ≤ 2) (v d : Int) : Rel (S k v d) (U k v d) := by
  by_cases h : 0 ≤ v
  · have r : v = (v.toNat:Int) := by omega
    rw [r]; exact posRel k v.toNat d
  let m := (-((k:Int)+7*v)).toNat
  have hm : 1 ≤ m := by unfold m; omega
  have a : (k:Int)+7*v = -(m:Int) := by unfold m; omega
  let c := bilateral k v (-(m:Int)) d (by omega) a.symm
  exact gather _ (by rintro (x|x) <;> rfl) (fun w =>
    rejoin w 0 (finishNegative hm a d w c))

noncomputable def sevenTerms (k : Nat) (hk : k ≤ 2) (v : Int) :
    Rel (Both k v) (last k v) :=
  gather _ (by rintro ((x|x)|x) <;> rfl) (fun w =>
    rejoin w 0 (cutoffStep k v w (expandAll k hk _ _) (expandAll k hk _ _)))
end Seven.Four
