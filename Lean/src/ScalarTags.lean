import ScalarNetwork
import ScalarCost

/- Label actual circuit inputs by their extension multiplicities
and indicator leaves, and actual residual outputs by extension and
core excess. These lists are independent of the cutoff. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {S J X : Type}

abbrev Tag (J S : Type) := (J → ℕ) × (S → ℕ)

def decode (tag : S → J) (D : (J → ℕ) → X → ℕ) (Z : ℕ) (p : Tag J S) :
    S ⊕ X → ℕ := Sum.elim (fun s => p.1 (tag s) + Z*p.2 s) (D p.1)

namespace Phase
variable (P : Phase S J X)

def inTags (w k : ℕ) : List (Tag J S) :=
  (List.range k).map (fun i => (P.packet w i,0))
def outTags (w k : ℕ) : List (Tag J S) :=
  (List.range k).map (fun i => (P.packet w i,P.excess w i))

theorem inputs_eq (w k Z : ℕ) :
    (P.inTags w k).map (decode P.tag P.D Z) = P.feeds w k := by
  rw [inTags,List.map_map,feeds]
  exact congrArg (fun f => (List.range k).map f) (funext (fun i => by
    funext z; cases z <;> simp [decode,fresh]))

theorem outputs_eq (w k : ℕ) :
    (P.outTags w k).map (decode P.tag P.D 1) = P.outputs w k := by
  rw [outTags,List.map_map,outputs]
  exact congrArg (fun f => (List.range k).map f) (funext (fun i => by
    funext z; cases z <;> simp [decode,spare,fresh]))

end Phase
namespace Flow
variable (P : Flow S J X)

def inList (w k : ℕ) := P.inTags w k ++ P.lower.inTags w k
def outList (w k : ℕ) := P.outTags w k ++ P.lower.outTags w k ++ [(P.base,0)]

theorem in_eq (w k Z : ℕ) :
    (P.inList w k).map (decode P.tag P.D Z) = P.inputs w k := by
  rw [inList,List.map_append,P.toPhase.inputs_eq]
  exact congrArg (fun ts => P.feeds w k ++ ts) (P.lower.inputs_eq w k Z)

theorem out_eq (w k : ℕ) :
    (P.outList w k).map (decode P.tag P.D 1) = P.residues w k := by
  have he : decode P.tag P.D 1 (P.base,0) = P.outlet := by
    funext z
    cases z <;> simp [decode,outlet]
  rw [outList,List.map_append,List.map_append,List.map_singleton,he,P.toPhase.outputs_eq]
  exact congrArg (fun ts => P.outputs w k ++ ts ++ [P.outlet]) (P.lower.outputs_eq w k)

end Flow
namespace Request
variable (R : Request S J X)

def inList (w k : ℕ) : List (Tag J S) :=
  [(0,1),(R.H,0),(R.L,R.flag)] ++ R.first.inList w k ++ R.second.inList w k
def outList (w k : ℕ) := R.first.outList w k ++ R.second.outList w k

theorem inputs_eq (w k : ℕ) :
    (R.inList w k).map (decode R.tag R.D R.Z) = R.inputs w k := by
  have h1 : decode R.tag R.D R.Z (0,1) = R.coreZ := by
    funext z
    cases z <;> simp [decode,coreZ,R.zero]
  have h2 : decode R.tag R.D R.Z (R.H,0) = R.highPacket := by
    funext z
    cases z <;> simp [decode,highPacket]
  have h3 : decode R.tag R.D R.Z (R.L,R.flag) = R.lowPacket := by
    funext z
    cases z <;> simp [decode,lowPacket,flag_id]
  have ha : (R.first.inList w k).map (decode R.tag R.D R.Z) = R.first.inputs w k :=
    R.first.in_eq w k R.Z
  have hb : (R.second.inList w k).map (decode R.tag R.D R.Z) = R.second.inputs w k :=
    R.second.in_eq w k R.Z
  simp only [inList,List.map_append,List.map_cons,List.map_nil,h1,h2,h3,ha,hb,inputs]

theorem outputs_eq (w k : ℕ) :
    (R.outList w k).map (decode R.tag R.D 1) = R.residues w k := by
  rw [outList,List.map_append]
  exact congrArg₂ List.append (R.first.out_eq w k) (R.second.out_eq w k)

end Request
end
end Erdos137.Scalar.Sink
