import Erdos137.ClassSplitTile
import Erdos137.ClassPlans

namespace Erdos137

def DirectPart : Prop :=
  ∀ p ∈ corePlans, ∀ b ∈ p.tiles, b.P = 0 → b.Done p.c p.mask

def SplitPart : Prop :=
  ∀ p ∈ corePlans, ∀ b ∈ p.tiles, 0 < b.P →
    CubePart (p.c*(unit6 b.lo)^3) b.R p.mask b.P

def splitReady (p : Plan) : Bool :=
  p.tiles.all (fun b => if b.P = 0 then true else b.splitOK p.c p.mask)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem splitPlansChecked : corePlans.all splitReady = true := by decide +kernel

theorem splitPlanOK (p : Plan) (hp : p ∈ corePlans) (b : Tile) (hb : b ∈ p.tiles)
    (hP : 0 < b.P) : b.splitOK p.c p.mask = true := by
  have h := List.all_eq_true.mp splitPlansChecked p hp
  unfold splitReady at h
  have hs := List.all_eq_true.mp h b hb
  rwa [ite_eq_right hP.ne'] at hs

theorem planResultsOfParts (direct : DirectPart) (split : SplitPart) : PlanResults := by
  intro p hp b hb
  rcases Nat.eq_zero_or_pos b.P with hP | hP
  · exact direct p hp b hb hP
  · exact splitTileOfOK p.c p.mask b (splitPlanOK p hp b hb hP) (split p hp b hb hP)

end Erdos137
