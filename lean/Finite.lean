import Cut
import Descent
namespace Seven
def Listed (A : Type) := ∃ xs : List A, ∀ a, a ∈ xs
namespace Listed
variable {A B : Type}

theorem emb (h : Listed B) (f : A → B) (inj : ∀ x y, f x = f y → x = y) : Listed A := by
  classical
  by_cases e : Nonempty A
  · obtain ⟨a⟩ := e
    let g (b : B) := if h : ∃ x, f x = b then Classical.choose h else a
    obtain ⟨l,h⟩ := h
    refine ⟨l.map g, fun x => List.mem_map.mpr ⟨f x,h _,?_⟩⟩
    have ex : ∃ y, f y = f x := ⟨x,rfl⟩
    unfold g
    rw [dite_eq_left ex]
    exact inj _ _ (Classical.choose_spec ex)
  · exact ⟨[],fun x => False.elim (e ⟨x⟩)⟩

theorem prod (ha : Listed A) (hb : Listed B) : Listed (A × B) := by
  obtain ⟨l,h⟩ := ha
  obtain ⟨k,g⟩ := hb
  refine ⟨l.flatMap (fun a => k.map (fun b => (a,b))),?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,h _,List.mem_map.mpr ⟨b,g _,rfl⟩⟩

theorem sum (ha : Listed A) (hb : Listed B) : Listed (Sum A B) := by
  obtain ⟨l,h⟩ := ha
  obtain ⟨k,g⟩ := hb
  refine ⟨l.map Sum.inl ++ k.map Sum.inr,?_⟩
  rintro (a|b)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,h _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,g _,rfl⟩))

theorem bits : Listed Bool := ⟨[true,false],by intro x; cases x <;> simp⟩

theorem funcs (h : Listed A) (n : Nat) : Listed (Fin n → A) := by
  induction n with
  | zero =>
    refine ⟨[fun i => Fin.elim0 i],fun f => List.mem_singleton.mpr ?_⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    apply (h.prod ih).emb (fun f => (f 0,fun i => f i.succ))
    intro f g he
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.fst he
    | succ i => exact congrFun (congrArg Prod.snd he) i
end Listed

namespace Diagram
theorem listed (N : Nat) : Listed (Diagram N) := by
  apply ((Listed.bits.funcs N).funcs N).emb (fun p i j => p.cell i.val j.val)
  intro p q e
  have h : p.cell = q.cell := by
    funext i j
    by_cases z : i < N ∧ j < N
    · exact congrFun (congrFun e ⟨i,z.1⟩) ⟨j,z.2⟩
    · have a : p.cell i j ≠ true := fun t => z (p.bound _ _ t)
      have b : q.cell i j ≠ true := fun t => z (q.bound _ _ t)
      simp [Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b]
  cases p; cases q; cases h; rfl

theorem rankBound {N : Nat} (p : Diagram N) : -(N:Int) ≤ p.rank ∧ p.rank ≤ N := by
  have b (f : Nat → Bool) (n : Nat) : total (fun i => (f i).toNat) n ≤ n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [total]
      cases f n <;> simp_all [Bool.toNat] <;> omega
  have u : p.width ≤ N := b (p.cell 0) _
  have v : p.length ≤ N := b (fun i => p.cell i 0) _
  unfold rank
  omega

theorem finiteCut (N : Nat) (i : Fin 7) : Listed (Sum (Outside N i) (Slot N i)) := by
  have fiber (j : Fin 7) : Listed (Fiber (@residue N) j) :=
    (listed N).emb Subtype.val (fun _ _ => Subtype.ext)
  apply ((fiber 0).sum (fiber i)).sum
  have ints : Listed (Fin (2*N+1)) := ⟨List.finRange _,by simp⟩
  let idx (s : Slot N i) : Fin (2*N+1) :=
    ⟨(s.j+N).toNat,by
      have := rankBound s.p
      have h := s.valid
      unfold near at h
      omega⟩
  apply ((listed N).prod (ints.prod Listed.bits)).emb (fun p => (p.p,idx p,p.primary))
  intro a b he
  have ja := a.valid
  have jb := b.valid
  unfold near at ja jb
  have ra := rankBound a.p
  have rb := rankBound b.p
  have j : (a.j+N).toNat = (b.j+N).toNat := congrArg (fun p => p.2.1.val) he
  have t : a.j = b.j := by omega
  have u : a.p = b.p := congrArg Prod.fst he
  have v : a.primary = b.primary := congrArg (fun p => p.2.2) he
  cases a; cases b; cases u; cases t; cases v; rfl

abbrev Interior (N : Nat) := ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ 3 →
  Match (Slot N i) (fun a => !(shade a))

noncomputable def joinCuts {N : Nat} (m : Interior N) : Links N :=
  fun i h k => Match.cancel (adjacency N i (by omega)) (m i h k) (finiteCut N i)

theorem cyclesFromInterior {N : Nat} (m : Interior N) (p : Diagram N) :
    (orbit (joinCuts m) p 1).residue.val = (p.residue.val + 1)%7 ∧
    ∀ k, orbit (joinCuts m) p k = p ↔ 7 ∣ k :=
  ⟨stepRank _ _,exactSeven _ _⟩
end Diagram
end Seven
#print axioms Seven.Diagram.joinCuts
#print axioms Seven.Diagram.cyclesFromInterior
