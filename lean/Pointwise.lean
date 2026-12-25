import DysonSeven
namespace Seven.Dyson
theorem exactlyOnce {n : Nat} (p : Diagram (7*n+5)) (i : Fin 7) :
    ∃ k : Fin 7, (rotate p k.val).residue = i ∧
      ∀ j : Fin 7, (rotate p j.val).residue = i → j=k := by
  let k : Fin 7 := ⟨(i.val+7-p.residue.val)%7,by omega⟩
  refine ⟨k,Fin.ext ?_,?_⟩
  · rw [rankAt]; unfold k; simp only; omega
  · intro j h
    have e := congrArg Fin.val h
    rw [rankAt] at e
    apply Fin.ext
    unfold k; simp only; omega

theorem sameOrbit {n : Nat} (p : Diagram (7*n+5)) (i : Fin 7) :
    ((equidistribution n p.residue i).f ⟨p,rfl⟩).val =
      rotate p ((i.val+7-p.residue.val)%7) := by
  let c := coordinates n
  change c.entry (c.seed p) i = c.walk p ((i.val+7-(c.rank p).val)%7)
  rw [c.iterate,Chart.advance]
  apply congrArg (c.entry (c.seed p))
  apply Fin.ext
  simp only; omega

theorem distinct {n : Nat} (p : Diagram (7*n+5)) (i j : Fin 7)
    (e : rotate p i.val=rotate p j.val) : i=j := by
  have h := congrArg (fun x : Diagram (7*n+5) => x.residue.val) e
  change (rotate p i.val).residue.val=(rotate p j.val).residue.val at h
  rw [rankAt,rankAt] at h
  apply Fin.ext; omega
end Seven.Dyson

namespace Seven.Circuit
variable {A : Type} {s : A → Bool} (c : Circuit A s)
-- A bounded evaluator takes only local transitions and the test for a port.
def search (stop : A → Bool) : Nat → A → Option A
  | 0, _ => none
  | n+1, x =>
    let y := c.node.mate x
    if stop y then some y else search stop n (c.join y)

variable (stop : A → Bool) (correct : ∀ y, stop y = true ↔ c.join y = y)
include correct
theorem agrees {x y : A} (p : c.Path x y) :
    ∃ m, ∀ n, m ≤ n → c.search stop n x = some y := by
  induction p with
  | stop x h =>
    refine ⟨1,?_⟩
    rintro (_|n) b
    · omega
    · simp only [search,(correct _).mpr h,ite_true]
  | more x y h p ih =>
    obtain ⟨m,g⟩ := ih
    refine ⟨m+1,?_⟩
    rintro (_|n) b
    · omega
    · rw [search]
      exact (ite_eq_right (mt (correct _).mp h)).trans (g n (by omega))

theorem localExit (x : c.Port) :
    ∃ m, ∀ n, m ≤ n → c.search stop n x.val = some (c.boundary.mate x).val :=
  c.agrees stop correct (c.trace x)

theorem successful {x : c.Port} {y : A} {n : Nat} (h : c.search stop n x.val = some y) :
    y=(c.boundary.mate x).val := by
  have sound (k : Nat) (a : A) (b : c.search stop k a = some y) : c.Path a y := by
    induction k generalizing a with
    | zero => simp [search] at b
    | succ k ih =>
      simp only [search] at b
      split at b
      · rename_i gate
        have e := Option.some.inj b
        subst y
        exact .stop a ((correct _).mp gate)
      · rename_i gate
        exact .more a y (mt (correct _).mpr gate) (ih _ b)
  exact c.unique (sound _ _ h) _ (c.trace x)
end Seven.Circuit
