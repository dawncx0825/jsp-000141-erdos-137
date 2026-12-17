import Erdos137.ClassDirect
import Erdos137.ClassSplitPlans

namespace Erdos137

def Plan.splits (p : Plan) := p.tiles.filter (fun b => decide (0 < b.P))

theorem planFromRows (p : Plan) (hp : p ∈ corePlans)
    (hd : Direct.Done p.c p.mask p.tiles)
    (hs : ∀ b ∈ p.splits, CubePart (p.c*(unit6 b.lo)^3) b.R p.mask b.P) :
    p.Done := by
  intro b hb
  rcases Nat.eq_zero_or_pos b.P with h | h
  · exact hd b hb h
  · exact splitTileOfOK _ _ b (splitPlanOK p hp b hb h)
      (hs b (List.mem_filter.mpr ⟨hb,decide_eq_true h⟩))

theorem planRow {p : Plan} (hd : p.Done) (hv : p.ok = true)
    (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : p.c*t^3 ≠ 1) (hx : 1 ≤ x) (hm : p.mask.testBit (x%6) = true)
    (hw : rowBudget p.i p.j t (p.c*t^3*x^2)) : RowResult (p.c*t^3*x^2) := by
  obtain ⟨b,hb,hl,hu,hok⟩ := tilesCover p.c (cap p.i p.j) (t/3) (by omega)
    p.tiles 0 (Nat.zero_le _) hv
  have hr := b.bound p.c p.i p.j hok (t/3) x hl hu (by rwa [unit6All t hc])
    (by rwa [unit6All t hc])
  have hh := hd b hb (t/3) x hl hu hx hr hm
  rwa [unit6All t hc] at hh

end Erdos137
