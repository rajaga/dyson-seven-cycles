import Strip
namespace Seven.Packet.Leading
open Gaussian Reduction
variable {u : Packet} (e : Leading u)
abbrev residual : Packet :=
  ⟨{x : u.Obj // x ≠ e.z},fun x => u.sign x.val,fun x => u.wt x.val,fun x => u.ch x.val⟩
abbrev inverse := e.residual.lists

theorem positiveCost (x : e.residual.Obj) : 1 ≤ e.residual.wt x := e.pos x.val x.property
theorem residualFinite : Proper e.residual.wt := by
  apply smaller e.finite (fun x => x.val) _ 0
  · intro x; change u.wt x.val ≤ u.wt x.val + 0; omega
  · intro x y h; exact Subtype.ext h

theorem nonneg (x : e.inverse.Obj) : 0 ≤ e.inverse.wt x := by
  have h := listBound e.residual e.positiveCost x
  exact Int.le_trans (Int.natCast_nonneg _) h

theorem smallLists (d : Nat) (n : Int) :
    Listed {x : e.inverse.Obj // x.length ≤ d ∧ e.inverse.wt x ≤ n} := by
  have unit : Listed Unit := ⟨[()],by simp⟩
  induction d with
  | zero =>
    apply unit.emb (fun _ => ())
    rintro ⟨x,h,_⟩ ⟨y,k,_⟩ _
    apply Subtype.ext
    have hx := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have hy := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero k)
    exact hx.trans hy.symm
  | succ d ih =>
    let X := {x : e.residual.Obj // e.residual.wt x ≤ n}
    let Y := {x : e.inverse.Obj // x.length ≤ d ∧ e.inverse.wt x ≤ n}
    let f : {x : e.inverse.Obj // x.length ≤ d+1 ∧ e.inverse.wt x ≤ n} → Sum Unit (X × Y)
      | ⟨[],_⟩ => .inl ()
      | ⟨j::t,h,g⟩ => .inr (⟨j,by
          change e.residual.wt j+e.inverse.wt t ≤ n at g
          have := e.nonneg t; omega⟩,
        ⟨t,by simpa using h,by
          change e.residual.wt j+e.inverse.wt t ≤ n at g
          have := e.positiveCost j; omega⟩)
    let g : Sum Unit (X × Y) → e.inverse.Obj
      | .inl _ => []
      | .inr (j,t) => j.val::t.val
    have gf (x) : g (f x)=x.val := by rcases x with ⟨_|_,h⟩ <;> rfl
    apply (unit.sum ((e.residualFinite.2 n).prod ih)).emb f
    intro x y b
    exact Subtype.ext ((gf x).symm.trans ((congrArg g b).trans (gf y)))

theorem inverseFinite : Proper e.inverse.wt := by
  refine ⟨⟨0,e.nonneg⟩,?_⟩
  intro n
  apply (e.smallLists n.toNat n).emb (fun x => ⟨x.val,?_,x.property⟩)
  · intro x y h; have b := congrArg Subtype.val h; exact Subtype.ext b
  · have a : (x.val.length:Int) ≤ e.inverse.wt x.val := listBound _ e.positiveCost x.val
    have := x.property
    omega

noncomputable def splitUnit (x : u.Obj) : Sum Unit e.residual.Obj := by
  classical
  exact if h : x=e.z then .inl () else .inr ⟨x,h⟩

def mergeUnit : Sum Unit e.residual.Obj → u.Obj
  | .inl _ => e.z
  | .inr x => x.val

theorem mergeSplit (x : u.Obj) : e.mergeUnit (e.splitUnit x) = x := by
  unfold splitUnit; split
  · rename_i h; exact h.symm
  · rfl
theorem splitMerge (x : Sum Unit e.residual.Obj) : e.splitUnit (e.mergeUnit x) = x := by
  rcases x with ⟨⟩|⟨x,h⟩ <;> simp [splitUnit,mergeUnit, *]

noncomputable def inverseRel : Rel (u.times e.inverse) one := by
  let a := (u.times e.inverse).plus one.neg
  let b := ((one.plus e.residual).times e.inverse).plus one.neg
  let f : a.Obj → b.Obj := Sum.map (Prod.map e.splitUnit id) id
  let g : b.Obj → a.Obj := Sum.map (Prod.map e.mergeUnit id) id
  apply pullCancel (p:=a) (reciprocal e.residual) f g
  · rintro (⟨x,t⟩|x) <;> simp [g,f,mergeSplit]
  · rintro (⟨x,t⟩|x) <;> simp [g,f,splitMerge]
  · rintro (⟨x,t⟩|x)
    · change xor (u.sign x) (e.inverse.sign t) =
        xor ((one.plus e.residual).sign (e.splitUnit x)) (e.inverse.sign t)
      unfold splitUnit; split
      · rename_i h; rw [h,e.sg]; rfl
      · rfl
    · rfl
  · rintro (⟨x,t⟩|x)
    · change u.wt x+e.inverse.wt t = (one.plus e.residual).wt (e.splitUnit x)+e.inverse.wt t
      unfold splitUnit; split
      · rename_i h; rw [h,e.wt]; rfl
      · rfl
    · rfl
  · rintro (⟨x,t⟩|x)
    · change u.ch x+e.inverse.ch t = (one.plus e.residual).ch (e.splitUnit x)+e.inverse.ch t
      unfold splitUnit; split
      · rw [e.ch]; rfl
      · rfl
    · rfl
end Seven.Packet.Leading
