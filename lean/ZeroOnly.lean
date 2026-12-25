import LogProduct
namespace Seven.Reduction.Kernel
open Packet Iso Gaussian Exit.Differential Exit.Concrete
theorem vFinite (a c d e : Int) : Proper (V a c d e).wt :=
  (proper a).add ((proper c).add ((proper d).add (proper e)))
theorem sumFinite {k j : Nat} (s : Spec k j) : Proper s.summand.marked.wt :=
  markedProper (p:=s.summand) ((vFinite s.a s.c s.d s.e).add (s.denom.finite.add (outsideFinite k j)))
abbrev kept (c d e : Int) := (D 0).times ((U c).times ((U d).times (U e)))
theorem kFinite (c d e : Int) : Proper (kept c d e).wt :=
  (dFinite 0).add ((proper c).add ((proper d).add (proper e)))

noncomputable def firstOnly (c d e : Int) : Rel (V 0 c d e).marked (kept c d e) := by
  let p := (J c).times ((J d).times (J e))
  have m := spectator (zeroSum 0 (.inl rfl)) p.marked
  let b := addCancelled m (reflRel (kept c d e))
  exact through (swapRel (leibniz (J 0) p))
    (transport (Readout.swapPlus _ _) (idIso _) b)
    (markedProper (p:=V 0 c d e) (vFinite _ _ _ _))
    ((kFinite c d e).union ((proper 0).add (prodFinite c d e))) (kFinite c d e)

noncomputable def missing (c d : Int) : Cancel (V 0 c d 7).marked :=
  follow (underneath (D 0) (underneath (U c) (underneath (U d) (zeroSum 7 (.inr rfl)))))
    (swapRel (firstOnly c d 7)) (kFinite c d 7)
    (markedProper (p:=V 0 c d 7) (vFinite _ _ _ _)) (fun _ => rfl)

noncomputable def loss02 : Cancel s02.summand.marked :=
  (beside _ _ s02.staticZero).pull (spectator (missing 1 3) _)
noncomputable def loss11 : Cancel s11.summand.marked :=
  (beside _ _ s11.staticZero).pull (spectator (missing 2 3) _)
noncomputable def loss22 : Cancel s22.summand.marked :=
  (beside _ _ s22.staticZero).pull (spectator (missing 1 5) _)
end Seven.Reduction.Kernel
