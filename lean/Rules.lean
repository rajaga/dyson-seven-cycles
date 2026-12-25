import Emit
namespace Seven.Quint.Rows7.Normalize
open Packet Iso Wiring
noncomputable def ruleII (s : Bool) (i : Nat) :
    Rel (raw s Packet.one Packet.one i) (out [(s,i,0,0)]) :=
  emitOne (a:=0) (b:=0) (words [] []) s i

noncomputable def ruleIA (s : Bool) (i : Nat) :
    Rel (raw s Packet.one WA i) (out [(s,i,1,0)]) :=
  emitOne (a:=1) (b:=0) (words [] [x1,x1,x1,x2]) s i

noncomputable def ruleIB (s : Bool) (i : Nat) :
    Rel (raw s Packet.one WB i) (out [(s,i,0,1)]) :=
  emitOne (a:=0) (b:=1) (words [] [x1,x3,x3,x3]) s i

noncomputable def ruleIC (s : Bool) (i : Nat) :
    Rel (raw s Packet.one WC i) (out [(s,i,0,1),(s,i,1,0)]) :=
  emitTwo (a:=0) (b:=1) (c:=1) (d:=0) (withC Packet.one) (words [] [x1,x3,x3,x3]) (words [] [x1,x1,x1,x2]) s i

noncomputable def ruleAI (s : Bool) (i : Nat) :
    Rel (raw s WA Packet.one i) (out [(s,i,1,0)]) :=
  emitOne (a:=1) (b:=0) (words [x1,x1,x1,x2] []) s i

noncomputable def ruleAB (s : Bool) (i : Nat) :
    Rel (raw s WA WB i) (out [(s,i,1,1)]) :=
  emitOne (a:=1) (b:=1) (words [x1,x1,x1,x2] [x1,x3,x3,x3]) s i

noncomputable def ruleBI (s : Bool) (i : Nat) :
    Rel (raw s WB Packet.one i) (out [(s,i,0,1)]) :=
  emitOne (a:=0) (b:=1) (words [x1,x3,x3,x3] []) s i

noncomputable def ruleBC (s : Bool) (i : Nat) :
    Rel (raw s WB WC i) (out [(s,i,0,2),(s,i,1,1)]) :=
  emitTwo (a:=0) (b:=2) (c:=1) (d:=1) (withC WB) (words [x1,x3,x3,x3] [x1,x3,x3,x3]) (swapBA.thenIso (words [x1,x1,x1,x2] [x1,x3,x3,x3])) s i

noncomputable def ruleCI (s : Bool) (i : Nat) :
    Rel (raw s WC Packet.one i) (out [(s,i,0,1),(s,i,1,0)]) :=
  emitTwo (a:=0) (b:=1) (c:=1) (d:=0) (fromC Packet.one) (words [x1,x3,x3,x3] []) (words [x1,x1,x1,x2] []) s i

noncomputable def ruleCA (s : Bool) (i : Nat) :
    Rel (raw s WC WA i) (out [(s,i,1,1),(s,i,2,0)]) :=
  emitTwo (a:=1) (b:=1) (c:=2) (d:=0) (fromC WA) (swapBA.thenIso (words [x1,x1,x1,x2] [x1,x3,x3,x3])) (words [x1,x1,x1,x2] [x1,x1,x1,x2]) s i
end Seven.Quint.Rows7.Normalize
