import ExitSlots
namespace Seven.Exit
open Wiring Diagram
abbrev Payload (N : Nat) (A : Key → Type) (k : Key) :=
  {x : Sum (Diagram N × Int) (A k) // match x with
    | .inl (p,t) => valid k.1 p.rank t
    | .inr _ => k.1 ≠ 8 ∧ k.1 < 20}

variable {A : Key → Type} {N : Nat} {i : Fin 7}
def paint (N : Nat) (s : ∀ k, A k → Bool) (k : Key) (x : Payload N A k) :=
  match x.val with
  | .inl (_,t) => bit k.1 t
  | .inr y => s k y

theorem finite (N : Nat) (h : ∀ k, Listed (A k)) (k : Key) : Listed (Payload N A k) := by
  let f : Payload N A k → Sum (Diagram N × Fin (2*N+1)) (A k)
    | ⟨.inl (p,t),g⟩ => .inl (p,⟨(t+N).toNat,by
        change valid k.1 p.rank t at g
        have := rankBound p; unfold valid gamma at g; omega⟩)
    | ⟨.inr y,_⟩ => .inr y
  have l : Listed (Fin (2*N+1)) := ⟨List.finRange _,by simp⟩
  apply (((Diagram.listed N).prod l).sum (h k)).emb f
  rintro ⟨⟨p,t⟩|y,g⟩ ⟨⟨q,u⟩|z,b⟩ e <;> simp [f,Fin.ext_iff] at e
  · change valid k.1 p.rank t at g
    change valid k.1 q.rank u at b
    have := rankBound p; have := rankBound q; unfold valid gamma at g b
    obtain ⟨r,d⟩ := e; subst q; have : t=u := by omega
    subst u; rfl
  · subst z; rfl

def turn (u : Nat) (p : Diagram N) := if u=1 then p.star else p
theorem turnRank (u : Nat) (p : Diagram N) : (turn u p).rank = rev u p.rank := by
  unfold turn rev; split <;> simp [negate]
theorem turnTwice (u : Nat) (p : Diagram N) : turn u (turn u p) = p := by
  unfold turn; split <;> simp [twice]

variable (lo : 1 ≤ i.val) (hi : i.val ≤ 3)
def position (x : Rest N i) : Fin (boundary i.val).length :=
  ⟨slot x.val.j x.val.side,inRange lo hi _ (encode lo hi _ _ _ x.val.choose x.val.ok x.property).1⟩
def enter (A : Key → Type) (x : Rest N i) : Port (Payload N A) (boundary i.val) :=
  let a := x.val
  let u := position lo hi x
  ⟨u,⟨.inl (turn u.val a.p,idx a.j a.side),by
    change valid ((boundary i.val).get u).2.1 (turn u.val a.p).rank (idx a.j a.side)
    rw [(tags lo hi u).2,turnRank]
    exact (encode lo hi _ _ _ a.choose a.ok x.property).2.1⟩⟩
include lo hi
theorem colorEnter (s : ∀ k, A k → Bool) (x : Rest N i) :
    Wiring.shade (paint N s) (boundary i.val) (enter lo hi A x) = polarity x.val := by
  let u := position lo hi x
  change xor ((boundary i.val).get u).1
    (bit ((boundary i.val).get u).2.1 (idx x.val.j x.val.side)) = _
  rw [(tags lo hi u).2]
  exact (encode lo hi _ _ _ x.val.choose x.val.ok x.property).2.2.2.2

theorem keyBound (u : Fin (boundary i.val).length) :
    ¬ (((boundary i.val).get u).2.1 ≠ 8 ∧ ((boundary i.val).get u).2.1 < 20) := by
  rw [(tags lo hi u).2]; dsimp only; unfold tag; split <;> repeat first | omega | split

def leave (x : Port (Payload N A) (boundary i.val)) : Rest N i := by
  rcases x with ⟨u,⟨⟨p,t⟩|y,h⟩⟩
  · change valid ((boundary i.val).get u).2.1 p.rank t at h
    rw [(tags lo hi u).2] at h
    have v := decode lo hi u.val p.rank t (tags lo hi u).1 h
    exact ⟨⟨turn u.val p,label u.val t,side u.val,v.1,by rw [turnRank]; exact v.2.1⟩,v.2.2.1⟩
  · exact False.elim (keyBound lo hi u h)

theorem leaveEnter (x : Rest N i) : leave lo hi (enter lo hi A x) = x := by
  have e := (encode lo hi _ _ _ x.val.choose x.val.ok x.property).2.2
  have ext (a b : Adjacent N i) (p : a.p=b.p) (j : a.j=b.j) (q : a.side=b.side) :
      a=b := by cases a; cases b; cases p; cases j; cases q; rfl
  apply Subtype.ext
  exact ext _ _ (turnTwice _ _) e.2.1 e.1

theorem enterLeave (x : Port (Payload N A) (boundary i.val)) :
    enter lo hi A (leave lo hi x) = x := by
  rcases x with ⟨u,⟨⟨p,t⟩|y,h⟩⟩
  · have g : valid (tag i.val u.val) p.rank t := by
      change valid ((boundary i.val).get u).2.1 p.rank t at h
      rw [(tags lo hi u).2] at h; exact h
    have e := (decode lo hi u.val p.rank t (tags lo hi u).1 g).2.2.2
    have aux (v : Fin (boundary i.val).length) (p' : Diagram N) (t' : Int)
        (b : valid ((boundary i.val).get v).2.1 p'.rank t')
        (f : v.val = u.val) (j : t'=t) (k : p'=p) :
        (⟨v,⟨.inl (p',t'),b⟩⟩ : Port (Payload N A) (boundary i.val)) =
          ⟨u,⟨.inl (p,t),h⟩⟩ := by
      have eq := Fin.ext f
      subst v; subst p'; subst t'; rfl
    refine aux _ _ _ _ e.1 e.2 ?_
    change turn (slot (label u.val t) (side u.val)) (turn u.val p) = p
    rw [e.1,turnTwice]
  · exact False.elim (keyBound lo hi u h)

noncomputable def remainingAt (s : ∀ k, A k → Bool)
    (m : Closed (paint N s) (boundary i.val)) :
    Match (Rest N i) (fun a => polarity a.val) where
  mate x := leave lo hi (m.mate (enter lo hi A x))
  back x := by rw [enterLeave,m.back,leaveEnter]
  flip x := by
    change polarity _ = !(polarity x.val)
    rw [← colorEnter lo hi s,← colorEnter lo hi s,enterLeave,m.flip]

omit lo hi in
noncomputable def remaining (s : ∀ k, A k → Bool) (h : ∀ k, Listed (A k))
    (rows : MatchedRows (paint N s)) : Remaining N :=
  fun i a b => remainingAt a b s (finish (finite N h) rows i.val a b)

omit lo hi in
theorem cycles (s : ∀ k, A k → Bool) (h : ∀ k, Listed (A k))
    (rows : MatchedRows (paint N s)) (p : Diagram N) :
    (action (remaining s h rows) p 1).residue.val = (p.residue.val+1)%7 ∧
    ∀ k, action (remaining s h rows) p k = p ↔ 7 ∣ k :=
  Diagram.seven _ _
end Seven.Exit
