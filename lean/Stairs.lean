import Jacobi
namespace Seven.Jacobi
open Rows
structure Strict (d : Nat) where
  n : Nat
  a : Nat → Nat
  dec : ∀ i k, i < k → k < n → a k < a i
  minPart : ∀ i, i < n → d ≤ a i
  tail : ∀ i, n ≤ i → a i = 0

namespace Strict
variable {d : Nat}
theorem spacing (s : Strict d) (i k : Nat) (h : i ≤ k) (t : k < s.n) :
    s.a k + (k-i) ≤ s.a i := by
  induction k with
  | zero => rw [show i = 0 by omega]; omega
  | succ k ih =>
    by_cases e : i ≤ k
    · have := s.dec k (k+1) (by omega) t
      specialize ih e (by omega)
      omega
    · rw [show i = k+1 by omega]; omega

theorem base (s : Strict d) (i : Nat) (h : i < s.n) :
    d+(s.n-1-i) ≤ s.a i := by
  have := s.spacing i (s.n-1) (by omega) (by omega)
  have := s.minPart (s.n-1) (by omega)
  omega
noncomputable def rest (s : Strict d) : Rows :=
  pack (fun i => s.a i-(d+(s.n-1-i))) (by
    intro i k h
    by_cases e : k < s.n
    · have := s.spacing i k h e
      omega
    · have := s.tail k (by omega)
      omega) s.n (by rw [s.tail _ (by omega)]; omega)
theorem lim (s : Strict d) : s.rest.len ≤ s.n := by
  have h := s.rest.pos s.n
  change 0 < s.a s.n-(d+(s.n-1-s.n)) ↔ _ at h
  rw [s.tail _ (by omega)] at h
  omega
def add (d n : Nat) (p : Rows) (_h : p.len ≤ n) : Strict d where
  n := n
  a i := if i < n then p.row i + (d+(n-1-i)) else 0
  dec i k h e := by
    have := p.mono i k (by omega)
    split <;> split <;> omega
  minPart i e := by split <;> omega
  tail i e := by split <;> omega

theorem addRest (s : Strict d) : add d s.n s.rest s.lim = s := by
  have h : (add d s.n s.rest s.lim).a = s.a := by
    funext i
    change (if i < s.n then s.a i-(d+(s.n-1-i))+(d+(s.n-1-i)) else 0) = s.a i
    split
    · rename_i e; have := s.base i e; omega
    · exact (s.tail i (by omega)).symm
  have aux (t : Strict d) (e : t.n = s.n) (u : t.a = s.a) : t = s := by
    cases s; cases t; cases e; cases u; rfl
  exact aux _ rfl h

theorem restAdd (d n : Nat) (p : Rows) (h : p.len ≤ n) : (add d n p h).rest = p := by
  apply extRow
  intro i
  have := p.pos i
  change (if i < n then p.row i + (d+(n-1-i)) else 0) - (d+(n-1-i)) = p.row i
  split <;> omega

theorem cost (s : Strict d) :
    2*total s.a s.n = 2*s.rest.size + 2*d*s.n + s.n*(s.n-1) := by
  have h (k : Nat) (hk : k ≤ s.n) :
      2*total s.a k + k*(k+1) = 2*total s.rest.row k + 2*(d+s.n)*k := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      specialize ih (by omega)
      have e : s.a k + (k+1) = s.rest.row k + (d+s.n) := by
        have := s.base k (by omega)
        change _ = s.a k-(d+(s.n-1-k)) + _
        omega
      rw [total]
      have w : total s.rest.row (k+1) = total s.rest.row k+s.rest.row k := rfl
      rw [w]
      grind
  have e := h s.n (by omega)
  rw [s.rest.totalStable _ s.lim] at e
  cases u : s.n with
  | zero => rw [u] at e; simp at e ⊢; omega
  | succ k => rw [u] at e; rw [Nat.succ_sub_one]; grind
end Strict

theorem starLength (p : Rows) : p.star.len = p.row 0 := by
  have h := congrArg Rows.row (p.roundtrip (N := p.size) rfl)
  exact congrFun h 0
theorem starFirst (p : Rows) : p.star.row 0 = p.len := by
  have h := starLength p.star
  rw [starStar] at h
  exact h.symm

structure Sets (j : Int) where
  pos : Strict 0
  neg : Strict 1
  charge : (pos.n:Int)-neg.n = j
namespace Sets
variable {j : Int}
noncomputable def remove (s : Sets j) : Pieces j where
  u := s.pos.n
  v := s.neg.n
  diff := s.charge
  right := s.pos.rest
  below := s.neg.rest.star
  bounded := s.pos.lim
  narrow := by rw [starFirst]; exact s.neg.lim
noncomputable def insert (b : Pieces j) : Sets j where
  pos := Strict.add 0 b.u b.right b.bounded
  neg := Strict.add 1 b.v b.below.star (by rw [starLength]; exact b.narrow)
  charge := b.diff

theorem fromSets (s : Sets j) : insert s.remove = s := by
  have f : (insert s.remove).pos = s.pos := s.pos.addRest
  have h : (insert s.remove).neg = s.neg := by
    have aux (p q : Rows) (e : p = q) (hp : p.len ≤ s.neg.n) (hq : q.len ≤ s.neg.n) :
        Strict.add 1 s.neg.n p hp = Strict.add 1 s.neg.n q hq := by subst p; rfl
    exact (aux _ _ (starStar s.neg.rest) (by rw [starStar]; exact s.neg.lim) s.neg.lim).trans s.neg.addRest
  have aux (t : Sets j) (e : t.pos = s.pos) (u : t.neg = s.neg) : t = s := by
    cases s; cases t; cases e; cases u; rfl
  exact aux _ f h

theorem fromPieces (b : Pieces j) : remove (insert b) = b := by
  have e : (remove (insert b)).right = b.right := Strict.restAdd 0 b.u b.right b.bounded
  have h : (remove (insert b)).below = b.below :=
    (congrArg Rows.star (Strict.restAdd 1 b.v b.below.star (by rw [starLength]; exact b.narrow))).trans b.below.starStar
  have aux (t : Pieces j) (a : t.u = b.u) (c : t.v = b.v)
      (r : t.right = b.right) (z : t.below = b.below) : t = b := by
    cases b; cases t; cases a; cases c; cases r; cases z; rfl
  exact aux _ rfl rfl e h
theorem asInt {d : Nat} (s : Strict d) :
    2*(total s.a s.n : Int) =
    2*(s.rest.size:Int)+2*d*s.n+(s.n:Int)*(s.n-1 : Int) := by
  have e := congrArg Int.ofNat s.cost
  change (↑(2*total s.a s.n) : Int) = ↑(2*s.rest.size+2*d*s.n+s.n*(s.n-1)) at e
  simp only [Int.natCast_mul,Int.natCast_add] at e
  cases u : s.n with
  | zero => rw [u] at e; simp at e ⊢; exact e
  | succ k =>
    rw [u,Nat.succ_sub_one] at e
    rw [show (↑(k+1 : Nat) : Int)-1 = k by omega]
    exact e

theorem fullWeight (t : Term j) :
    let s := insert t.box
    raw t = 2*((total s.pos.a s.pos.n:Int)+total s.neg.a s.neg.n+Euler.distinctCost 1 t.ds) := by
  let s := insert t.box
  have a := asInt s.pos
  have b := asInt s.neg
  have m : t.box.right = s.pos.rest := congrArg Pieces.right (fromPieces t.box).symm
  have n : t.box.below = s.neg.rest.star := congrArg Pieces.below (fromPieces t.box).symm
  dsimp only [raw]
  rw [m,n,Rows.starSize]
  change (s.pos.n:Int)*(s.pos.n-1 : Int)+(s.neg.n:Int)*(s.neg.n+1 : Int)+
    2*((s.pos.rest.size:Int)+s.neg.rest.size+Euler.distinctCost 1 t.ds) =
    2*((total s.pos.a s.pos.n:Int)+total s.neg.a s.neg.n+Euler.distinctCost 1 t.ds)
  simp only [Int.natCast_zero,Int.natCast_one] at a b
  grind
end Sets
end Seven.Jacobi
#print axioms Seven.Jacobi.Sets.fromPieces
#print axioms Seven.Jacobi.Sets.fromSets
