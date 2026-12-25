import Bit
import Shift
import Packet
namespace Seven.Bit
open Jacobi

def has (s : Strict 0) (k : Nat) := ∃ i, i < s.n ∧ s.a i = k

theorem membership {b : Nat} (g : Gap b) (k : Nat) (ne : k ≠ b) :
    has (add g) k ↔ has g.s k := by
  constructor
  · rintro ⟨i,hi,e⟩
    change i < g.s.n+1 at hi
    change (if i<g.k then g.s.a i else if i=g.k then b else g.s.a (i-1)) = k at e
    have := g.bound
    split at e
    · exact ⟨i,by omega,e⟩
    · split at e
      · omega
      · exact ⟨i-1,by omega,e⟩
  · rintro ⟨i,hi,e⟩
    by_cases h : i < g.k
    · exact ⟨i,Nat.lt_succ_of_lt hi,by simp [add,h,e]⟩
    · exact ⟨i+1,Nat.succ_lt_succ hi,by
        simp [add,show ¬i+1<g.k by omega,show i+1 ≠ g.k by omega,e]⟩

noncomputable def toggle (b : Nat) (s : Strict 0) : Strict 0 :=
  let t := (splitBit b).f s
  (splitBit b).g (!t.1,t.2)

theorem undoToggle (b : Nat) (s : Strict 0) : toggle b (toggle b s) = s := by
  unfold toggle
  simp only [Pairing.fg,Bool.not_not]
  exact (splitBit b).gf s

theorem effect (b : Nat) (s : Strict 0) :
    (∀ k, k ≠ b → (has (toggle b s) k ↔ has s k)) ∧
    ((toggle b s).n%2 ≠ s.n%2) ∧
    (total (toggle b s).a (toggle b s).n:Int) - b*(toggle b s).n =
    (total s.a s.n:Int)-b*s.n := by
  obtain ⟨⟨c,g⟩,e⟩ := onto b s
  subst s
  have h : toggle b (put b (c,g)) = put b (!c,g) := by
    change toggle b ((splitBit b).g (c,g)) = _
    unfold toggle
    rw [Pairing.fg]
    rfl
  rw [h]
  cases c
  · change (∀ k, k ≠ b → (has (add g) k ↔ has g.s k)) ∧
      (g.s.n+1)%2 ≠ g.s.n%2 ∧
      (total (add g).a (add g).n:Int)-b*((g.s.n:Int)+1) =
      (total g.s.a g.s.n:Int)-b*g.s.n
    refine ⟨membership g,by omega,?_⟩
    rw [gain,Int.natCast_add,Int.mul_add,Int.mul_one]
    omega
  · change (∀ k, k ≠ b → (has g.s k ↔ has (add g) k)) ∧
      g.s.n%2 ≠ (g.s.n+1)%2 ∧
      (total g.s.a g.s.n:Int)-b*g.s.n =
      (total (add g).a (add g).n:Int)-b*((g.s.n:Int)+1)
    refine ⟨fun k ne => (membership g k ne).symm,by omega,?_⟩
    rw [gain,Int.natCast_add,Int.mul_add,Int.mul_one]
    omega

noncomputable def eraseGap {n : Nat} (s : Strict 0) (_e : ¬has s n) : Gap n :=
  ((splitBit n).f s).2

theorem eraseEq {n : Nat} (s : Strict 0) (e : ¬has s n) :
    (eraseGap s e).s = s := by
  have t : put n ((splitBit n).f s) = s := (splitBit n).gf s
  unfold eraseGap
  generalize (splitBit n).f s = z at *
  rcases z with ⟨_|_,g⟩
  · exact t
  · have u : has (put n (true,g)) n := occurs g
    exact False.elim (e (t ▸ u))

variable {n b : Nat}
noncomputable def changeGap (h : n ≠ b) (g : Gap n) : Gap n :=
  eraseGap (toggle b g.s) (by
    intro e
    obtain ⟨i,k,v⟩ := (effect b g.s).1 n h |>.mp e
    exact absent g i k v)

theorem changed (h : n ≠ b) (g : Gap n) : (changeGap h g).s = toggle b g.s :=
  eraseEq _ _

abbrev deleted (n b : Nat) : Packet where
  Obj := Gap n
  sign g := decide (g.s.n%2=1)
  wt g := 14*((total g.s.a g.s.n:Int)-b*g.s.n)
  ch _ := 0

noncomputable def cancelDeleted (h : n ≠ b) : (deleted n b).Cancel where
  mate := changeGap h
  back g := by
    apply gapExt
    rw [changed,changed,undoToggle]
  flip g := by
    change decide ((changeGap h g).s.n%2=1) = !(decide (g.s.n%2=1))
    rw [changed]
    have := (effect b g.s).2.1
    apply Bool.eq_iff_iff.mpr
    simp; omega
  weight g := by
    dsimp only [deleted]
    rw [changed,(effect b g.s).2.2]
  charge _ := rfl
end Seven.Bit
#print axioms Seven.Bit.cancelDeleted
