import Folded
import Finite
namespace Seven

theorem Listed.sigma {A : Type} {B : A → Type} (ha : Listed A) (hb : ∀ a, Listed (B a)) :
    Listed ((a : A) × B a) := by
  obtain ⟨l,h⟩ := ha
  let f (a : A) := Classical.choose (hb a)
  refine ⟨l.flatMap (fun a => (f a).map (Sigma.mk a)),?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,h a,List.mem_map.mpr
    ⟨b,Classical.choose_spec (hb a) b,rfl⟩⟩

theorem Grid.radius (g : Grid) (r l w v floor : Int)
    (atNode : w-g.M*g.b r*r = v-g.M*g.b r*l)
    (bound : floor ≤ v-g.a l) :
    -(w-g.a r-floor) ≤ l-r ∧ l-r ≤ w-g.a r-floor := by
  have hp := g.epsPos
  have h (n : Nat) : (n:Int) ≤ g.eps*n := by
    have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g.eps by omega)
      (show (0:Int) ≤ n by omega)
    rwa [Int.one_mul] at e
  by_cases e : r ≤ l
  · have d := (g.distance r (l-r).toNat).1
    rw [show r+↑(l-r).toNat = l by omega] at d
    have := h (l-r).toNat
    unfold cost at d
    omega
  · have d := (g.distance r (r-l).toNat).2
    rw [show r-↑(r-l).toNat = l by omega] at d
    have := h (r-l).toNat
    unfold cost at d
    omega

theorem Grid.localCharges {K : Type} (g : Grid) (r w floor : Int) (l v : K → Int)
    (inj : ∀ j k, l j = l k → j = k)
    (atNode : ∀ k, w-g.M*g.b r*r = v k-g.M*g.b r*l k)
    (bound : ∀ k, floor ≤ v k-g.a (l k)) : Listed K := by
  let R := (w-g.a r-floor).toNat
  have h : Listed (Fin (2*R+1)) := ⟨List.finRange _,by simp⟩
  let code (k : K) : Fin (2*R+1) := ⟨(l k-r+R).toNat,by
    have := g.radius _ _ _ _ _ (atNode k) (bound k)
    unfold R
    omega⟩
  apply h.emb code
  intro j k e
  apply inj
  have a := g.radius _ _ _ _ _ (atNode k) (bound k)
  have b := g.radius _ _ _ _ _ (atNode j) (bound j)
  have c : (l j-r+R).toNat = (l k-r+R).toNat := congrArg Fin.val e
  unfold R at c
  omega

theorem Grid.localNode {A K : Type} {B : K → Type} (g : Grid) (r w floor : Int)
    (l v : K → Int) (inj : ∀ j k, l j = l k → j = k)
    (atNode : ∀ k, w-g.M*g.b r*r = v k-g.M*g.b r*l k)
    (bound : ∀ k, floor ≤ v k-g.a (l k))
    (anchor : Listed A) (fibers : ∀ k, Listed (B k)) :
    Listed (Sum A ((k : K) × B k)) :=
  anchor.sum ((g.localCharges r w floor l v inj atNode bound).sigma fibers)

end Seven
#print axioms Seven.Grid.localNode
