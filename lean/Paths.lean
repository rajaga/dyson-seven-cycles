import Std
namespace Seven

structure Match (A : Type) (sign : A → Bool) where
  mate : A → A
  back : ∀ a, mate (mate a) = a
  flip : ∀ a, sign (mate a) = !(sign a)

theorem repeatIn {A : Type} (xs : List A) (f : Nat → A)
    (h : ∀ i, f i ∈ xs) : ∃ i j, i < j ∧ f i = f j := by
  induction xs generalizing f with
  | nil => simpa using h 0
  | cons a xs ih =>
    by_cases ha : ∃ k, f k = a
    · obtain ⟨k,hk⟩ := ha
      by_cases hb : ∃ j, k < j ∧ f j = a
      · obtain ⟨j,hj,e⟩ := hb
        exact ⟨k,j,hj,hk.trans e.symm⟩
      · have ht : ∀ i, f (k+1+i) ∈ xs := by
          intro i
          rcases List.mem_cons.mp (h (k+1+i)) with e|e
          · exact False.elim (hb ⟨_,by omega,e⟩)
          · exact e
        obtain ⟨i,j,hij,e⟩ := ih (fun i => f (k+1+i)) ht
        exact ⟨k+1+i,k+1+j,by omega,e⟩
    · exact ih f (fun i => (List.mem_cons.mp (h i)).resolve_left (fun e => ha ⟨i,e⟩))

variable {A : Type} {s : A → Bool}
structure Circuit (A : Type) (s : A → Bool) where
  node : Match A s
  join : A → A
  back : ∀ a, join (join a) = a
  flip : ∀ a, join a ≠ a → s (join a) = !(s a)
  finite : ∃ xs : List A, ∀ a, a ∈ xs

namespace Circuit
variable (c : Circuit A s)
def step (a : A) := c.join (c.node.mate a)
def run (a : A) : Nat → A
  | 0 => a
  | n+1 => c.step (run a n)

theorem recur (x : A) : ∃ n, c.run x (n+1) = x := by
  obtain ⟨xs,h⟩ := c.finite
  obtain ⟨i,j,lt,e⟩ := repeatIn xs (c.run x) (fun _ => h _)
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨j,e.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have t := congrArg c.join e
      simp only [run,step,c.back] at t
      have u := congrArg c.node.mate t
      simp only [c.node.back] at u
      exact ih j (by omega) u

inductive Path : A → A → Prop
  | stop (x) (h : c.join (c.node.mate x) = c.node.mate x) : Path x (c.node.mate x)
  | more (x y) (h : c.join (c.node.mate x) ≠ c.node.mate x)
      (p : Path (c.step x) y) : Path x y

theorem existsPath (x : A) (hx : c.join x = x) : ∃ y, c.Path x y := by
  obtain ⟨n,h⟩ := c.recur x
  have e : c.join (c.run x (n+1)) = c.run x (n+1) := by rw [h,hx]
  clear h hx
  induction n generalizing x with
  | zero =>
    change c.join (c.join (c.node.mate x)) = c.join (c.node.mate x) at e
    rw [c.back] at e
    exact ⟨_,.stop x e.symm⟩
  | succ n ih =>
    by_cases g : c.join (c.node.mate x) = c.node.mate x
    · exact ⟨_,.stop x g⟩
    · have sh : ∀ k, c.run (c.step x) k = c.run x (k+1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => exact congrArg c.step hk
      obtain ⟨y,p⟩ := ih (c.step x) (by rw [sh]; exact e)
      exact ⟨y,.more x y g p⟩

theorem unique {x y : A} (p : c.Path x y) : ∀ z, c.Path x z → y = z := by
  induction p with
  | stop x h =>
    intro z q
    cases q with
    | stop => rfl
    | more _ _ g => contradiction
  | more x y h _ ih =>
    intro z q
    cases q with
    | stop => contradiction
    | more _ _ _ t => exact ih _ t

theorem ends {x y : A} (p : c.Path x y) : c.join y = y ∧ s y = !(s x) := by
  induction p with
  | stop x h => exact ⟨h,c.node.flip x⟩
  | more x y h _ ih =>
    refine ⟨ih.1,?_⟩
    rw [ih.2,step,c.flip _ h,c.node.flip,Bool.not_not]

theorem reverseAux {x y : A} (p : c.Path x y) :
    ∀ z, c.Path (c.node.mate x) z → c.Path y z := by
  induction p with
  | stop => exact fun _ h => h
  | more x y h _ ih =>
    intro z t
    apply ih z
    apply Path.more
    · rw [c.node.back,step,c.back]
      exact Ne.symm h
    · unfold step
      rw [c.node.back,c.back]
      exact t

theorem reverse {x y : A} (p : c.Path x y) (hx : c.join x = x) : c.Path y x := by
  apply c.reverseAux p
  have t := Path.stop (c := c) (c.node.mate x) (by rw [c.node.back,hx])
  rw [c.node.back] at t
  exact t

def Port := {x : A // c.join x = x}

noncomputable def exitAt (x : c.Port) : A := Classical.choose (c.existsPath x.val x.property)
theorem trace (x : c.Port) : c.Path x.val (c.exitAt x) :=
  Classical.choose_spec (c.existsPath x.val x.property)

noncomputable def boundary : Match c.Port (fun x => s x.val) where
  mate x := ⟨c.exitAt x,(c.ends (c.trace x)).1⟩
  back x := by
    apply Subtype.ext
    exact c.unique (c.trace ⟨c.exitAt x,(c.ends (c.trace x)).1⟩) _ (c.reverse (c.trace x) x.property)
  flip x := (c.ends (c.trace x)).2

end Circuit
end Seven
#print axioms Seven.Circuit.boundary
