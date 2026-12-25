import Dyson
namespace Seven

theorem prefixCount (f : Nat → Bool) (down : ∀ i j, i ≤ j → f j = true → f i = true)
    (n : Nat) :
    let k := total (fun i => (f i).toNat) n
    k ≤ n ∧ ∀ i, i < k ↔ i < n ∧ f i = true := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [total]
    by_cases t : f n = true
    · have e : total (fun i => (f i).toNat) n = n := by
        by_cases h : n = 0
        · omega
        have v := (ih.2 (n-1)).mpr ⟨by omega,down _ n (by omega) t⟩
        omega
      rw [e,t]
      refine ⟨Nat.le_refl _,?_⟩
      intro i
      change i < n+1 ↔ i < n+1 ∧ f i = true
      exact ⟨fun h => ⟨h,down i n (by omega) t⟩,And.left⟩
    · have hn : f n = false := Bool.eq_false_iff.mpr t
      rw [hn]
      refine ⟨by change total _ n + 0 ≤ n+1; omega,?_⟩
      intro i
      rw [show false.toNat = 0 by rfl,Nat.add_zero,ih.2]
      by_cases e : i = n
      · simp [e,hn]
      · exact and_congr (by omega) Iff.rfl

namespace Diagram
variable {N : Nat}
def row (p : Diagram N) (i : Nat) := total (fun j => (p.cell i j).toNat) N

theorem mem (p : Diagram N) (i j : Nat) : j < p.row i ↔ p.cell i j = true := by
  have h := (prefixCount (p.cell i) (fun a b e => p.ideal i b i a (Nat.le_refl _) e) N).2 j
  exact h.trans ⟨And.right,fun t => ⟨(p.bound i j t).2,t⟩⟩

def rows (p : Diagram N) : Rows where
  row := p.row
  len := p.length
  mono i j h := by
    apply Classical.byContradiction
    intro e
    have t := (p.mem j (p.row i)).mp (by omega)
    have := (p.mem i (p.row i)).mpr (p.ideal j _ i _ h (Nat.le_refl _) t)
    omega
  pos i := (p.mem i 0).trans (p.star.mem 0 i).symm

theorem sizeRows (p : Diagram N) : p.rows.size = N := by
  have h : p.rows.len ≤ N :=
    (prefixCount (fun i => p.cell i 0) (fun a b e => p.ideal b 0 a 0 e (Nat.le_refl _)) N).1
  exact (p.rows.totalStable N h).symm.trans p.area

theorem rankRows (p : Diagram N) : p.rows.rank = p.rank := rfl
end Diagram

namespace Rows
theorem lenBound (p : Rows) : p.len ≤ p.size := by
  have e (n : Nat) (h : n ≤ p.len) : n ≤ total p.row n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have := (p.pos n).mpr h
      specialize ih (by omega)
      rw [total]
      omega
  exact e _ (Nat.le_refl _)

theorem rowBound (p : Rows) (i : Nat) : p.row i ≤ p.size := by
  have e (n : Nat) : p.row 0 ≤ total p.row (n+1) := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total]; omega
  have t := e p.len
  rw [p.totalStable _ (by omega)] at t
  exact Nat.le_trans (p.mono 0 i (by omega)) t

theorem countLt (k n : Nat) (h : k ≤ n) :
    total (fun i => (decide (i < k)).toNat) n = k := by
  have e := prefixCount (fun i => decide (i < k)) (by
    intro i j l t
    simp at t ⊢
    omega) n
  let m := total (fun i => (decide (i < k)).toNat) n
  have a := e.2 m
  have b := e.2 k
  change (m < m ↔ _) at a
  change (k < m ↔ _) at b
  simp at a b
  exact Nat.le_antisymm (by omega) (by omega)

def diagram (p : Rows) {N : Nat} (h : p.size = N) : Diagram N where
  cell i j := decide (j < p.row i)
  ideal i j a b hi hj e := by
    simp at e ⊢
    have := p.mono a i hi
    omega
  bound i j e := by
    simp at e
    have t := (p.pos i).mp (by omega)
    have := p.rowBound i
    have := p.lenBound
    omega
  area := by
    have hrow : (fun i => total (fun j => (decide (j < p.row i)).toNat) N) = p.row :=
      funext fun i => countLt _ _ (by rw [← h]; exact p.rowBound i)
    rw [hrow,p.totalStable _ (by rw [← h]; exact p.lenBound),h]

theorem roundtrip (p : Rows) {N : Nat} (h : p.size = N) : (p.diagram h).rows = p :=
  extRow _ _ (fun i => countLt (p.row i) N (by rw [← h]; exact p.rowBound i))
end Rows

theorem Diagram.roundtrip {N : Nat} (p : Diagram N) : p.rows.diagram p.sizeRows = p := by
  have e : (p.rows.diagram p.sizeRows).cell = p.cell := by
    funext i j
    change decide (j < p.row i) = p.cell i j
    simp [p.mem]
  generalize p.rows.diagram p.sizeRows = q at *
  cases p; cases q; cases e; rfl

end Seven
#print axioms Seven.Rows.roundtrip
#print axioms Seven.Diagram.roundtrip
