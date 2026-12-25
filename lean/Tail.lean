import Bridge
import Packet
namespace Seven.Rows
abbrev Tail := Nat × Rows
def threshold (a n : Nat) := a+1+3*n
def good (a n : Nat) (p : Rows) := (threshold a n : Int) ≤ p.rank
instance (a n : Nat) (p : Rows) : Decidable (good a n p) :=
  inferInstanceAs (Decidable ((threshold a n : Int) ≤ p.rank))

theorem nextLow {a n : Nat} {p : Rows} (h : ¬good a (n+1) p) :
    p.rank ≤ (threshold a n : Int)+2 := by unfold good threshold at *; omega

def hit (a n : Nat) (p : Rows) (h : good a n p) :=
  p.pop (threshold a n) (by unfold threshold; omega) h

noncomputable def miss (a n : Nat) (p : Rows) (h : ¬good a (n+1) p) :=
  p.push (threshold a n) (nextLow h)

theorem hitLow {a n : Nat} {p : Rows} (h : good a n p) : ¬good a (n+1) (hit a n p h) := by
  have e := p.low (threshold a n) (by unfold threshold; omega) h
  unfold good hit threshold
  unfold threshold at e
  omega

theorem missHigh {a n : Nat} {p : Rows} (h : ¬good a (n+1) p) : good a n (miss a n p h) :=
  p.high _ (nextLow h)

theorem restore {a n : Nat} {p : Rows} (h : good a n p) :
    miss a n (hit a n p h) (hitLow h) = p :=
  p.pushPop _ (by unfold threshold; omega) h

theorem recover {a n : Nat} {p : Rows} (h : ¬good a (n+1) p) :
    hit a n (miss a n p h) (missHigh h) = p :=
  p.popPush _ (by unfold threshold; omega) (nextLow h)

abbrev Low (a : Nat) := {p : Rows // ¬good a 0 p}

noncomputable def route (a : Nat) : Sum Tail (Low a) → Sum Tail (Low a)
  | .inr q => .inl (0,q.val)
  | .inl (0,p) => if h : good a 0 p then .inl (1,hit a 0 p h) else .inr ⟨p,h⟩
  | .inl (n+1,p) => if h : good a (n+1) p then .inl (n+2,hit a (n+1) p h)
    else .inl (n,miss a n p h)

theorem up {a n : Nat} {p : Rows} (h : good a n p) :
    route a (.inl (n,p)) = .inl (n+1,hit a n p h) := by
  cases n <;> simp [route,h]

theorem down {a n : Nat} {p : Rows} (h : ¬good a (n+1) p) :
    route a (.inl (n+1,p)) = .inl (n,miss a n p h) := by simp [route,h]

theorem routeBack (a : Nat) (x : Sum Tail (Low a)) : route a (route a x) = x := by
  rcases x with ⟨n,p⟩|⟨p,h⟩
  · by_cases h : good a n p
    · rw [up h,down (hitLow h),restore]
    · cases n with
      | zero => simp [route,h]
      | succ n => rw [down h,up (missHigh h),recover]
  · simp [route,h]

def shift (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => shift a n + threshold a n + 1

theorem formula (a n : Nat) : 2*shift a n = n*(3*n+1)+2*a*n := by
  induction n with
  | zero => simp [shift]
  | succ n ih => rw [shift]; unfold threshold; grind

def cost (a : Nat) (x : Sum Tail (Low a)) : Nat :=
  Sum.elim (fun z => z.2.size + shift a z.1) (fun z => z.val.size) x

theorem hitCost {a n : Nat} {p : Rows} (h : good a n p) :
    cost a (.inl (n+1,hit a n p h)) = cost a (.inl (n,p)) := by
  have e : (miss a n _ (hitLow h)).size = (hit a n p h).size + threshold a n + 1 :=
    gain _ _ _
  rw [restore] at e
  change (hit a n p h).size + shift a (n+1) = p.size + shift a n
  rw [shift]
  omega

theorem costEq (a : Nat) (x : Sum Tail (Low a)) : cost a (route a x) = cost a x := by
  rcases x with ⟨n,p⟩|⟨p,h⟩
  · by_cases h : good a n p
    · rw [up h,hitCost]
    · cases n with
      | zero => simp [cost,route,h,shift]
      | succ n =>
        have e := hitCost (missHigh h)
        rw [recover] at e
        rw [down h,e]
  · rfl

abbrev series (a : Nat) : Packet :=
  ⟨Tail,fun z => decide (z.1%2 = 1),fun z => ↑(z.2.size + shift a z.1),fun _ => 0⟩
abbrev cutoff (a : Nat) : Packet :=
  ⟨Low a,fun _ => false,fun z => z.val.size,fun _ => 0⟩

noncomputable def unilateral (a : Nat) : Packet.Rel (series a) (cutoff a) where
  mate := route a
  back := routeBack a
  flip := by
    change ∀ x : Sum Tail (Low a), _
    rintro (⟨n,p⟩|⟨p,h⟩)
    · by_cases h : good a n p
      · rw [up h]
        change decide ((n+1)%2 = 1) = !(decide (n%2 = 1))
        apply Bool.eq_iff_iff.mpr; simp; omega
      · cases n with
        | zero => simp [route,h,Packet.neg,cutoff,series]
        | succ n =>
          rw [down h]
          change decide (n%2 = 1) = !(decide ((n+1)%2 = 1))
          apply Bool.eq_iff_iff.mpr; simp; omega
    · rfl
  weight x := by
    have e (z : Sum Tail (Low a)) :
        (Packet.plus (series a) (Packet.neg (cutoff a))).wt z = ↑(cost a z) := by
      cases z <;> rfl
    rw [e,e,costEq]
  charge x := by
    have e (z : Sum Tail (Low a)) :
        (Packet.plus (series a) (Packet.neg (cutoff a))).ch z = 0 := by cases z <;> rfl
    rw [e,e]

theorem actual (a : Nat) (p : Rows) : ¬good a 0 p ↔ p.rank ≤ a := by
  unfold good threshold
  omega
end Seven.Rows
#print axioms Seven.Rows.unilateral
#print axioms Seven.Rows.formula
