import MarkRows

namespace Seven.Wiring
structure MatchedRows {P : Key → Type} (s : ∀ k, P k → Bool) where
  a : Closed s (u0 false)
  b : Closed s (u1 false)
  c : Closed s (u2 false)
  bNeg : Closed s (u1 true)
  cNeg : Closed s (u2 true)
  one : Closed s c1
  two : Closed s c2
  three : Closed s c3
  euler : EulerRows s

variable {P : Key → Type} {s : ∀ k, P k → Bool}
noncomputable def finish (h : ∀ k, Listed (P k)) (r : MatchedRows s)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 3) : Closed s (boundary i) := by
  let glue {t u : Terms} (m : Closed s t) (n : Closed s u) := appendClosed s m n
  by_cases e : i=1
  · subst i
    exact removeRows s h (u:=rest1) (bridge1.lift P s)
      (glue (glue (glue r.a r.a) (glue r.a r.bNeg))
        (glue (glue r.one r.three) (close13 h r.euler)))
  by_cases f : i=2
  · subst i
    exact removeRows s h (u:=rest2) (bridge2.lift P s)
      (glue (glue (glue r.a r.a) (glue r.b r.cNeg))
        (glue (glue r.two r.three) (close2 h r.euler)))
  have z : i=3 := by omega
  subst i
  exact removeRows s h (u:=rest3) (bridge3.lift P s)
    (glue (glue (glue r.a r.a) r.c)
      (glue (glue r.one r.three) (close13 h r.euler)))
end Seven.Wiring
