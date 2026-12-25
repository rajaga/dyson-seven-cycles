import TripleRows
namespace Seven.Quint.Rows7
open Packet Shift Cross Gaussian Reduction

theorem pentBound (j : Int) : -pent j ≤ j ∧ j ≤ pent j := by
  have h := positive (-j)
  have h' := positive j
  unfold pent; grind

theorem pentFinite : Proper pent := by
  refine ⟨⟨0,fun j => by have := pentBound j; omega⟩,?_⟩
  intro n
  apply finiteInt (-n) n
  intro j hj
  have := pentBound j
  omega

theorem xFinite (a : Int) : Proper (X a).wt := by
  have e : (X a).wt = G a := funext (fun j => (Gaussian.expand a j).symm)
  rw [e]; exact proper a

theorem rawFinite (i : Fin 6) : Proper (rowPacket i).wt := by
  apply smaller (pentFinite.add ordinaryProper) (fun x => encode x.val) _ 0
  · intro x
    have h := encodeWt x.val
    change 2*((encode x.val).2.size:Int)+pent (encode x.val).1+2*0*(encode x.val).1=Raw.wt x.val at h
    change pent (encode x.val).1 + ((encode x.val).2.size:Int) ≤ Raw.wt x.val + 0
    omega
  · intro x y e
    apply Subtype.ext
    exact (decEnc x.val).symm.trans ((congrArg decode e).trans (decEnc y.val))

theorem leftFinite (i : Fin 6) : Proper (left i).wt := by
  have h : Proper (triple i).wt := (rawFinite i).add ((xFinite 1).add ((xFinite 2).add (xFinite 3)))
  apply smaller h (flatten i) _ 0
  · intro x; rw [sameWt,Int.add_zero]; exact Int.le_refl _
  · intro x y e
    exact (unflat i x).symm.trans ((congrArg (unflatten i) e).trans (unflat i y))

theorem enters (i : Fin 6) (x : (right i).Obj) :
    ∃ y, (convertRow i).mate (.inr x) = .inl y := by
  rcases x with x|⟨a,⟨m,j⟩,p⟩
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr ⟨a,Cross.recover m (Cross.reflect a.val j),p⟩,rfl⟩

theorem rightFinite (i : Fin 6) : Proper (right i).wt := by
  let f := fun x => Classical.choose (enters i x)
  have e (x) : (convertRow i).mate (.inr x) = .inl (f x) := Classical.choose_spec (enters i x)
  apply smaller (leftFinite i) f _ 0
  · intro x
    have t := (convertRow i).weight (.inr x)
    rw [e] at t
    rw [Int.add_zero]
    exact Int.le_of_eq t
  · intro x y h
    have t := (convertRow i).back (.inr x)
    rw [e,h,← e,Match.back] at t
    exact (Sum.inr.inj t).symm

noncomputable def outputCancel (i : Fin 6) : Cancel (right i) := by
  apply gather _ (by intro x; cases x <;> rfl)
  intro w
  have b := endpoints (swapRel (convertRow i)) w 0
  let a := slice (inputCancel i) w 0
  let t : Match _ (fun x => !(tone (left i) w 0 x)) :=
    ⟨a.mate,a.back,fun x => congrArg Bool.not (a.flip x)⟩
  exact Match.cancel b t ((listedSlot (rightFinite i) w 0).sum (listedSlot (leftFinite i) w 0))
end Seven.Quint.Rows7
