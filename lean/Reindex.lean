import Deleted
namespace Seven.Bit
open Jacobi

-- gap 0 is exactly a distinct set of strictly positive parts.
def down (g : Gap 0) : Strict 0 where
  n := g.s.n
  a i := g.s.a i - 1
  dec i j h t := by
    have := absent g j t
    have := g.s.dec i j h t
    omega
  minPart _ _ := Nat.zero_le _
  tail i h := by rw [g.s.tail _ h]

def bump (s : Strict 0) : Strict 0 where
  n := s.n
  a i := if i < s.n then s.a i + 1 else 0
  dec i j h t := by
    simp [t,show i < s.n by omega,s.dec i j h t]
  minPart _ _ := Nat.zero_le _
  tail i h := by simp [show ¬i<s.n by omega]

def up (s : Strict 0) : Gap 0 where
  s := bump s
  k := s.n
  bound := Nat.le_refl _
  above i h := by simp [bump,h]
  below i e h := False.elim ((Nat.not_lt_of_le e) h)

theorem downUp (s : Strict 0) : down (up s) = s := by
  apply strictExt
  · rfl
  intro i
  by_cases h : i < s.n
  · simp [up,bump,down,h]
  · simp [up,bump,down,h,s.tail _ (by omega : s.n ≤ i)]

theorem upDown (g : Gap 0) : up (down g) = g := by
  apply gapExt
  apply strictExt
  · rfl
  intro i
  by_cases h : i < g.s.n
  · have := absent g i h
    simp [up,bump,down,h]
    omega
  · simp [up,bump,down,h,g.s.tail _ (by omega : g.s.n ≤ i)]

theorem upCost (s : Strict 0) :
    total (up s).s.a (up s).s.n = total s.a s.n + s.n := by
  have aux (k : Nat) (h : k ≤ s.n) :
      total (up s).s.a k = total s.a k + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : (up s).s.a k = s.a k + 1 := by simp [up,bump,show k<s.n by omega]
      change total (up s).s.a k + (up s).s.a k = total s.a k + s.a k + (k+1)
      rw [e,ih (by omega)]
      omega
  exact aux _ (Nat.le_refl _)

def merge (c : Bool) (s : Strict 0) := put 0 (c,up s)
noncomputable def splitZero : Pairing (Strict 0) (Bool × Strict 0) where
  f s := let p := (splitBit 0).f s; (p.1,down p.2)
  g p := merge p.1 p.2
  gf s := by
    simp only [merge,upDown]
    exact (splitBit 0).gf s
  fg := by
    rintro ⟨c,s⟩
    have h : (splitBit 0).f (merge c s) = (c,up s) := (splitBit 0).fg _
    simp [h,downUp]

theorem mergeN (c : Bool) (s : Strict 0) : (merge c s).n = s.n+c.toNat := by
  cases c <;> rfl

theorem mergeCost (c : Bool) (s : Strict 0) :
    total (merge c s).a (merge c s).n = total s.a s.n + s.n := by
  cases c
  · exact upCost s
  · exact (gain (up s)).trans (upCost s)

theorem memMerge (c : Bool) (s : Strict 0) (k : Nat) :
    has (merge c s) (k+1) ↔ has s k := by
  have a : has (up s).s (k+1) ↔ has s k := by
    constructor
    · rintro ⟨i,h,t⟩
      change i < s.n at h
      exact ⟨i,h,by simpa [up,bump,h] using t⟩
    · rintro ⟨i,h,t⟩
      exact ⟨i,h,by simp [up,bump,h,t]⟩
  cases c
  · exact a
  · exact (membership (up s) (k+1) (by omega)).trans a

variable {b : Nat}
theorem noPart (g : Gap b) : ¬has g.s b := by
  rintro ⟨i,h,v⟩
  exact absent g _ h v

noncomputable def advance (c : Bool) (g : Gap b) : Gap (b+1) :=
  eraseGap (merge c g.s) (fun h => noPart g ((memMerge c g.s b).mp h))

theorem adv (c : Bool) (g : Gap b) : (advance c g).s = merge c g.s := eraseEq _ _

noncomputable def divide (g : Gap (b+1)) : Bool × Gap b :=
  let p := splitZero.f g.s
  (p.1,eraseGap p.2 (by
    intro h
    have e := (memMerge p.1 p.2 b).mpr h
    have r : merge p.1 p.2 = g.s := splitZero.gf _
    rw [r] at e
    exact noPart g e))

theorem divSpec (g : Gap (b+1)) : ((divide g).1,(divide g).2.s) = splitZero.f g.s := by
  simp [divide,eraseEq]
theorem advDiv (g : Gap (b+1)) : advance (divide g).1 (divide g).2 = g := by
  apply gapExt
  rw [adv]
  exact (congrArg splitZero.g (divSpec g)).trans (splitZero.gf g.s)
theorem divAdv (c : Bool) (g : Gap b) : divide (advance c g) = (c,g) := by
  have t := divSpec (advance c g)
  rw [adv] at t
  have e : splitZero.f (merge c g.s) = (c,g.s) := splitZero.fg (c,g.s)
  rw [e] at t
  exact Prod.ext (Prod.mk.inj t).1 (gapExt _ _ (Prod.mk.inj t).2)
end Seven.Bit
