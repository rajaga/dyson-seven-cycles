import Assembled
namespace Seven.Reduction
open Gaussian Jacobi Bit

theorem smaller {A B : Type} {f : A → Int} {g : B → Int}
    (hg : Proper g) (map : A → B) (inj : ∀ x y, map x = map y → x = y)
    (C : Int) (h : ∀ x, g (map x) ≤ f x + C) : Proper f := by
  obtain ⟨⟨b,hb⟩,finite⟩ := hg
  constructor
  · exact ⟨b-C,fun x => by have := hb (map x); have := h x; omega⟩
  intro w
  apply (finite (w+C)).emb (fun x => ⟨map x.val,Int.le_trans (h x.val)
    (Int.add_le_add x.property (Int.le_refl _))⟩)
  intro x y e
  exact Subtype.ext (inj _ _ (congrArg Subtype.val e))

theorem ordinaryProper : Proper (fun x : Rows => (x.size:Int)) :=
  ⟨⟨0, fun _ => by simp⟩,Rays.rowsBox⟩

theorem staircaseProper : Proper (fun x : Strict 0 => (x.n:Int)+x.rest.size) := by
  have natP : Proper (fun n : Nat => (n:Int)) := ⟨⟨0,fun _ => by simp⟩,Rays.intBox⟩
  apply smaller (natP.add ordinaryProper) (fun x => (x.n,x.rest)) _ 0
  · intro x; simp
  intro x y e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  have t := x.addRest
  have k := y.addRest
  rw [← t,← k]
  congr 1

theorem gapLower (b : Nat) (s : Strict 0) :
    (s.n:Int)+s.rest.size ≤ 14*((total s.a s.n:Int)-b*s.n)+7*((b:Int)+1)*((b:Int)+1) := by
  have e : 2*(total s.a s.n:Int) = 2*(s.rest.size:Int)+(s.n:Int)*(s.n-1 : Int) := by
    cases h : s.n with
    | zero => have q := s.cost; rw [h] at q; simp at q ⊢; omega
    | succ n =>
      have q := congrArg Int.ofNat s.cost
      rw [h,Nat.succ_sub_one] at q
      simp only [Int.natCast_succ] at q ⊢
      grind
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases e : 0 ≤ x
    · exact Int.mul_nonneg e e
    · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
      rw [show x*x = -x * -x by grind]; exact h
  have := sq ((s.n:Int)-b-1)
  grind

theorem delProper (n b : Nat) : Proper (deleted n b).wt :=
  smaller staircaseProper (fun g => g.s) (fun _ _ h => gapExt _ _ h)
    (7*((b:Int)+1)*((b:Int)+1)) (fun g => gapLower b g.s)

theorem reciprocalProper : Proper inverseEuler.wt := by
  apply smaller (ordinaryProper.add (ordinaryProper.add ordinaryProper)) id (fun _ _ h => h) 0
  intro x
  change (x.1.size:Int)+(x.2.1.size+x.2.2.size : Int) ≤
    14*((x.1.size:Int)+x.2.1.size+x.2.2.size)+0
  omega

theorem rayProductProper (k b : Nat) (hk : k ≤ 2) :
    Proper ((Rays.node k b).times inverseEuler).wt :=
  (Rays.finite k b hk).add reciprocalProper

theorem valueProper (k b : Nat) : Proper (value k b).wt := by
  apply smaller ordinaryProper (fun x => x.val) (fun _ _ h => Subtype.ext h) (-2*Shift.eta k b)
  intro x
  change (x.val.size:Int) ≤ 2*((x.val.size:Int)+Shift.eta k b)+ _
  omega

theorem factorProper (k n b : Nat) : Proper ((extra k n).eval (14*b)).wt := by
  let P := ordinaryProper.add (staircaseProper.add (staircaseProper.add
    (ordinaryProper.add (ordinaryProper.add ordinaryProper))))
  apply smaller P (fun x => (x.1.val,x.2)) _ (-(Shift.pent n+2*k*n))
  · rintro ⟨p,s,t,u,v,z⟩
    have hs := s.cost
    have ht := t.cost
    simp only [Int.mul_neg,Int.sub_neg]
    have h₁ : 0 ≤ (14:Int)*b*s.n := by exact Int.mul_nonneg (by omega) (by omega)
    omega
  rintro ⟨p,a⟩ ⟨q,b'⟩ e
  exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2

theorem gapProper (k n b : Nat) : Proper (atGap k n b).wt :=
  (delProper n b).add (factorProper k n b)

theorem surviveProper (k b : Nat) : Proper (surviving k b).wt := by
  apply smaller (gapProper k b b) ungroup _ 0
  · intro x; rw [Int.add_zero,← regroupWeight]; exact Int.le_refl _
  intro x y e
  exact congrArg (regroup (k:=k) (b:=b)) e

theorem finiteBelow (k b : Nat) : Proper (below k b).wt := by
  have bounds (xs : List (Fin b)) :
      ∃ c : Int, ∀ n ∈ xs, ∀ x, c ≤ (off k b n).wt x := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons i xs ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := (gapProper k i.val b).1
      refine ⟨min a c,?_⟩
      intro n hn x
      rcases List.mem_cons.mp hn with e|h
      · subst n; exact Int.le_trans (Int.min_le_right _ _) (hc x)
      · exact Int.le_trans (Int.min_le_left _ _) (ha _ h x)
  obtain ⟨c,hc⟩ := bounds (List.finRange b)
  refine ⟨⟨c,fun x => hc x.1 (by simp) x.2⟩,?_⟩
  intro m
  have h : Listed (Fin b) := ⟨List.finRange b,by simp⟩
  let B (i : Fin b) := {x : (off k b i).Obj // (off k b i).wt x ≤ m}
  have t : Listed ((i : Fin b) × B i) :=
    h.sigma (fun i => (gapProper k i.val b).2 m)
  let f (x : {x : (below k b).Obj // (below k b).wt x ≤ m}) :
      ((i : Fin b) × B i) := ⟨x.val.1,x.val.2,x.property⟩
  apply t.emb f
  intro x y e
  exact Subtype.ext (congrArg (fun z => (⟨z.1,z.2.val⟩ : (below k b).Obj)) e)

theorem reducedProper (k b : Nat) (hk : k ≤ 2) : Proper (reduced k b).wt :=
  ((rayProductProper k b hk).union (finiteBelow k b)).union (surviveProper k b)
end Seven.Reduction
