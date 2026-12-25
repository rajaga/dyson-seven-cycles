import Paths
namespace Seven.Marking
-- A unit edge is indexed by its lower endpoint.
def traverses (a b e : Int) := (a ≤ e ∧ e < b) ∨ (b ≤ e ∧ e < a)
abbrev Edge (a b : Int) := {e : Int // traverses a b e}
def toEdge (a b : Int) (k : Fin (b-a).natAbs) : Edge a b :=
  ⟨min a b + k.val,by unfold traverses; omega⟩
def toIndex (a b : Int) (e : Edge a b) : Fin (b-a).natAbs :=
  ⟨(e.val-min a b).toNat,by have h := e.property; unfold traverses at h; omega⟩
theorem toIndexEdge (a b : Int) (k : Fin (b-a).natAbs) :
    toIndex a b (toEdge a b k) = k := by
  apply Fin.ext
  simp [toIndex,toEdge]; omega
theorem toEdgeIndex (a b : Int) (e : Edge a b) :
    toEdge a b (toIndex a b e) = e := by
  apply Subtype.ext
  have h := e.property
  unfold traverses at h
  dsimp [toIndex,toEdge]
  omega

-- Three oriented segments a→b, b→c, c→a. The last reverses the total.
def start (a b c : Int) (i : Fin 3) := if i.val = 0 then a else if i.val = 1 then b else c
def stop (a b c : Int) (i : Fin 3) := start b c a i
def active (a b c e : Int) (i : Fin 3) := traverses (start a b c i) (stop a b c i) e
def dir (a b c : Int) (i : Fin 3) := decide (stop a b c i < start a b c i)
theorem trichotomy (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem other (a b c e : Int) (i : Fin 3) (h : active a b c e i) :
    ∃ j, active a b c e j ∧ dir a b c j = !(dir a b c i) := by
  suffices (active a b c e 0 ∧ dir a b c 0 = !(dir a b c i)) ∨
      (active a b c e 1 ∧ dir a b c 1 = !(dir a b c i)) ∨
      (active a b c e 2 ∧ dir a b c 2 = !(dir a b c i)) by
    rcases this with u|u|u
    · exact ⟨0,u⟩
    · exact ⟨1,u⟩
    · exact ⟨2,u⟩
  have op (p q : Prop) [Decidable p] [Decidable q] : (decide p = !(decide q)) ↔ (p ↔ ¬q) := by
    rw [Bool.eq_iff_iff]; simp
  rcases trichotomy i with rfl|rfl|rfl <;>
    simp [active,traverses,dir,stop,start,op] at * <;> omega

theorem only (a b c e : Int) (i j : Fin 3) (hi : active a b c e i)
    (hj : active a b c e j) (d : dir a b c i = dir a b c j) : i = j := by
  rcases trichotomy i with rfl|rfl|rfl <;>
    rcases trichotomy j with rfl|rfl|rfl <;>
    simp [active,traverses,dir,stop,start] at * <;> omega

noncomputable def pair (a b c e : Int) :
    Match {i : Fin 3 // active a b c e i} (fun i => dir a b c i.val) := by
  let T := {i : Fin 3 // active a b c e i}
  let f (i : T) : T := ⟨Classical.choose (other a b c e i.val i.property),
    (Classical.choose_spec (other a b c e i.val i.property)).1⟩
  have flip (i : T) : dir a b c (f i).val = !(dir a b c i.val) :=
    (Classical.choose_spec (other a b c e i.val i.property)).2
  refine ⟨f,?_,flip⟩
  intro i
  exact Subtype.ext (only _ _ _ _ _ _ (f (f i)).property i.property (by rw [flip,flip,Bool.not_not]))

noncomputable def product (x y : Int) :
    Match ((e : Int) × {i : Fin 3 // active 0 x (x+y) e i})
      (fun p => dir 0 x (x+y) p.2.val) where
  mate p := ⟨p.1,(pair 0 x (x+y) p.1).mate p.2⟩
  back := by rintro ⟨e,i⟩; simp [Match.back]
  flip p := (pair 0 x (x+y) p.1).flip p.2
end Seven.Marking
#print axioms Seven.Marking.product
