import ScalarLiveCore
import ScalarCutRows
import UpList

/- Real dot products of precisely the incoming and outgoing tests used
in the arithmetic comparison. The order cap on the latter is one. -/
namespace Erdos137.Scalar.Sink
open Erdos137.Up Erdos137.Relative Erdos137.Shift.Band NumberField Module Finset
open scoped Classical
noncomputable section

namespace AtCut
variable {X M Z : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)

def pairs (z : ℕ) (ts : List (Packet J X)) (σ τ : Gal(E/ℚ)) (u v : ℝ) (t : ℝ) :=
  (ts.map (fun p =>
    (if u < t then (galRow hζ hm a act z p σ).eval u else 0) *
    (if v < t then (galRow hζ hm a act z p τ).eval v else 0))).sum

theorem signed_pairs (w k l : ℕ) (σ τ : Gal(E/ℚ)) (u v : ℝ) :
    signed hζ hm act Q w k l σ τ u v =
      pairs hζ hm (a:=a) act Z (incoming (Q.T l) (Q.D l) w k) σ τ u v Y -
      pairs hζ hm (a:=a) act 1 (outgoing (Q.T l) (Q.D l) w k) σ τ u v Y := by
  simp only [signed,total,pairs,galRow_eval,incoming,outgoing,List.map_append,List.sum_append,value]
  ring
end AtCut

namespace Cyclotomic
variable {E F : Type} [Field E] [NumberField E] {M X Z r w : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : (X:ℝ) < M-1)
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)
  (Q : Boards hζ hm hx hF Y Z)

def action (m : Clusters hζ) (j : Fiber hζ hF m) := baseEquiv hF j.val

theorem injective_action (m : Clusters hζ) : Function.Injective (action hζ hF m) :=
  fun _ _ hh => Subtype.ext ((baseEquiv hF).injective hh)

theorem orient_action (m : Clusters hζ) (j : Fiber hζ hF m) :
    (orbit hm hx m.val).side ((family hζ hm hx hF Y A hd).slice m |>.side j) =
      hζ.autToPow ℚ (action hζ hF m j) :=
  orientation_at hζ hm hx j.property

def view (r w v k : ℕ) (t : ℝ) (m : Clusters hζ) (σ τ : Gal(E/ℚ)) (x y : ℝ) :=
  ∑ l ∈ range (spanLines r (2*(r*w)) (Fintype.card ((family hζ hm hx hF Y A hd).J m))),
    AtCut.signed hζ hm (action hζ hF m) (reset (Q m) t) v k l σ τ x y

variable {hζ hm hx hF Y A hd Q} {p : (family hζ hm hx hF Y A hd).Table}
  (h : Display hζ hm hx hF Y A hd r w True p Q)

include h in
theorem Display.view_eq (v k : ℕ) (t : ℝ) (ht : (X:ℝ) ≤ t) (m : Clusters hζ)
    (σ τ : Gal(E/ℚ)) {x y : ℝ} (hx' : 0 < x) (hy' : 0 < y) :
    view hζ hm hx hF Y A hd Q r w v k t m σ τ x y =
      (reset (Q m) t).material
        (spanLines r (2*(r*w)) (Fintype.card ((family hζ hm hx hF Y A hd).J m))) v k
        (Erdos137.Up.slot (action hζ hF m) X (hζ.autToPow ℚ) σ x)
        (Erdos137.Up.slot (action hζ hF m) X (hζ.autToPow ℚ) τ y) := by
  refine sum_congr rfl fun l _ => ?_
  exact AtCut.signed_eq hζ hm _ _ (injective_action hζ hF m)
    (orient_action hζ hm hx hF Y A hd m) ht _ v k l σ τ hx' hy' (h.tags m t l).1 (h.tags m t l).2

include h in
theorem Display.view_cell (v k : ℕ) (t : ℝ) (ht : (X:ℝ) ≤ t) (m : Clusters hζ)
    (s z : Fiber hζ hF m × Cell X) {x y : ℝ} (hx' : 0 < x) (hy' : 0 < y)
    (hs : inside s.2 x) (hz : inside z.2 y) :
    view hζ hm hx hF Y A hd Q r w v k t m (action hζ hF m s.1) (action hζ hF m z.1) x y =
      live hζ hm hx hF Y A hd Q r w v k t m s z := by
  have hh := injective_action hζ hF m
  rw [h.view_eq v k t ht m _ _ hx' hy',
    slot_here _ hh _ (s:=s) hx' ⟨rfl,hs⟩,slot_here _ hh _ (s:=z) hy' ⟨rfl,hz⟩]
  rfl

include h in
theorem Display.view_exterior (v k : ℕ) (hv : 2*Z ≤ k*v)
    (t : ℝ) (ht : (X:ℝ) ≤ t) (m : Clusters hζ)
    (σ τ : Gal(E/ℚ)) {x y : ℝ} (hx' : 0 < x) (hy' : 0 < y)
    (hs : (X:ℝ) ≤ x) (hz : (X:ℝ) ≤ y) :
    view hζ hm hx hF Y A hd Q r w v k t m σ τ x y = 0 := by
  rw [h.view_eq v k t ht m σ τ hx' hy',
    AtCut.beyond hζ _ _ hx' hs,AtCut.beyond hζ _ _ hy' hz,Lines.material_ext _ _ _ _ hv]

end Cyclotomic
end
end Erdos137.Scalar.Sink
