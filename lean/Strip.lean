import Zero
namespace Seven.Packet
open Gaussian

structure Leading (u : Packet) where
  z : u.Obj
  wt : u.wt z = 0
  sg : u.sign z = false
  ch : ∀ j, u.ch j = 0
  pos : ∀ j, j ≠ z → 0 < u.wt j
  finite : Proper u.wt

namespace Leading
variable {u : Packet} (e : Leading u) (p : Packet)
abbrev Tail (w : Int) := (j : {j : u.Obj // j ≠ e.z}) × SlotAt p (w-u.wt j.val) 0
abbrev Split (w : Int) := Sum (SlotAt p w 0) (e.Tail p w)
def shade (w : Int) (x : e.Tail p w) := xor (u.sign x.1.val) (p.sign x.2.val)
def join (w : Int) : e.Split p w → SlotAt (u.times p) w 0
  | .inl x => ⟨(e.z,x.val),by
      change u.wt e.z+p.wt x.val=w ∧ u.ch e.z+p.ch x.val=0
      rw [e.wt,e.ch,x.property.1,x.property.2,Int.zero_add,Int.zero_add]
      trivial⟩
  | .inr ⟨j,x⟩ => ⟨(j.val,x.val),by
      change u.wt j.val+p.wt x.val=w ∧ u.ch j.val+p.ch x.val=0
      rw [e.ch,x.property.1,x.property.2]
      constructor <;> omega⟩
noncomputable def unjoin (w : Int) (x : SlotAt (u.times p) w 0) : e.Split p w := by
  classical
  have h : u.wt x.val.1+p.wt x.val.2=w := x.property.1
  have c : u.ch x.val.1+p.ch x.val.2=0 := x.property.2
  rw [e.ch] at c
  exact if t : x.val.1=e.z then .inl ⟨x.val.2,by rw [t,e.wt] at h; omega,by omega⟩
    else .inr ⟨⟨x.val.1,t⟩,⟨x.val.2,by change p.wt x.val.2=w-u.wt x.val.1; omega,by omega⟩⟩
theorem unjoinJoin (w : Int) (x : e.Split p w) : e.unjoin p w (e.join p w x) = x := by
  rcases x with x|⟨⟨j,h⟩,x⟩
  · simp [unjoin,join]
  · simp [unjoin,join,h]
theorem joinUnjoin (w : Int) (x : SlotAt (u.times p) w 0) : e.join p w (e.unjoin p w x) = x := by
  apply Subtype.ext
  unfold unjoin
  split
  · rename_i h
    change (e.z,x.val.2)=x.val
    rw [← h]
  · rfl

noncomputable def cut (hp : Proper p.wt) (m : Cancel (u.times p)) (w : Int)
    (ih : ∀ j, j ≠ e.z → Match (SlotAt p (w-u.wt j) 0) (tone p (w-u.wt j) 0)) :
    Match (SlotAt p w 0) (tone p w 0) := by
  let c := slice m w 0
  let s := Sum.elim (tone p w 0) (e.shade p w)
  have agree (x : e.Split p w) : s x = tone (u.times p) w 0 (e.join p w x) := by
    cases x with
    | inl x =>
      change p.sign x.val = xor (u.sign e.z) (p.sign x.val)
      rw [e.sg]; cases p.sign x.val <;> rfl
    | inr x => rfl
  let n : Match (e.Split p w) s := {
    mate x := e.unjoin p w (c.mate (e.join p w x))
    back x := by rw [joinUnjoin,c.back,unjoinJoin]
    flip x := by rw [agree,agree,joinUnjoin]; exact c.flip _ }
  let r : Match (e.Tail p w) (e.shade p w) := {
    mate x := ⟨x.1,(ih x.1.val x.1.property).mate x.2⟩
    back := by rintro ⟨j,x⟩; simp [Match.back]
    flip x := by
      change xor (u.sign x.1.val) (tone p _ _ ((ih _ x.1.property).mate x.2)) =
        !(xor (u.sign x.1.val) (tone p _ _ x.2))
      rw [(ih _ x.1.property).flip]
      cases u.sign x.1.val <;> cases tone p (w-u.wt x.1.val) 0 x.2 <;> rfl }
  apply Match.cancel n r
  apply (listedSlot (p:=u.times p) (e.finite.add hp) w 0).emb (e.join p w)
  intro x y b
  exact (e.unjoinJoin p w x).symm.trans ((congrArg (e.unjoin p w) b).trans (e.unjoinJoin p w y))

noncomputable def bounded (hp : Proper p.wt) (m : Cancel (u.times p)) (b : Int)
    (hb : ∀ x, b ≤ p.wt x) (d : Nat) (w : Int) (h : w < b+d) :
    Match (SlotAt p w 0) (tone p w 0) := by
  induction d generalizing w with
  | zero =>
    have no (x : SlotAt p w 0) : False := by
      have := hb x.val
      have := x.property.1
      omega
    exact ⟨id,fun _ => rfl,fun x => (no x).elim⟩
  | succ d ih =>
    apply e.cut p hp m w
    intro j t
    exact ih _ (by have := e.pos j t; omega)

noncomputable def strip (hp : Proper p.wt) (hz : ∀ x, p.ch x = 0)
    (m : Cancel (u.times p)) : Cancel p :=
  let b := Classical.choose hp.1
  gather p hz (fun w => e.bounded p hp m b (Classical.choose_spec hp.1) ((w-b).toNat+1) w (by omega))
end Leading
end Seven.Packet
