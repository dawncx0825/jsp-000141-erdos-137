import ScalarFiber
import ShiftOrbit

/- The exterior function of each cluster is the shifted orbit rule
at its actual unit representative. -/
namespace Erdos137.Scalar.Sink.Cyclotomic
open NumberField Erdos137.Relative Erdos137.Shift.Band
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M X : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  (hm : M.Prime) (hx : (X:ℝ) < M-1)

theorem orientation (g : Gal(E/ℚ)) :
    (orbit hm hx (owner hζ g).val).side (side hζ g) = hζ.autToPow ℚ g := by
  change orient (repr hζ g) (side hζ g) = _
  cases h : side hζ g <;> simp [repr,orient,h]

theorem orientation_at {g : Gal(E/ℚ)} {m : Clusters hζ} (hg : owner hζ g = m) :
    (orbit hm hx m.val).side (side hζ g) = hζ.autToPow ℚ g := by
  subst m
  exact orientation hζ hm hx g

theorem rule_core {Y : ℝ} (hy : (X:ℝ) ≤ Y) (f : Bool × Cell X → ℕ)
    {g : Gal(E/ℚ)} {m : Clusters hζ} (hg : owner hζ g = m)
    {u : ℝ} (hu : 1 ≤ u) (hu' : u < X) (s : Cell X) (hs : inside s u) :
    (orbit hm hx m.val).extend Y f (hζ.autToPow ℚ g,u) = f (side hζ g,s) := by
  rw [← orientation_at hζ hm hx hg]
  exact Rule.core _ hy f _ hu hu' s hs

theorem rule_gap (Y : ℝ) (f : Bool × Cell X → ℕ)
    {g : Gal(E/ℚ)} {m : Clusters hζ} (hg : owner hζ g = m)
    {u : ℝ} (hu : 0 < u) (hu' : (X:ℝ) ≤ u) (hh : u < M-1) :
    (orbit hm hx m.val).extend Y f (hζ.autToPow ℚ g,u) = 0 := by
  rw [← orientation_at hζ hm hx hg]
  exact Rule.gap _ Y f _ hu hu' hh

variable {F : Type} [Field F] [NumberField F] [Algebra F E]
    [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
    (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

def family : Family Gal(E/F) E (Clusters hζ) X :=
  Family.ofPartition (fun j => owner hζ (baseEquiv hF j))
    (fun j => side hζ (baseEquiv hF j))
    (U:=fun _ => (ZMod M)ˣ × ℝ)
    (fun m => (orbit hm hx m.val).extend Y)
    (fun m => (orbit hm hx m.val).monotone Y)
    (fun m => (orbit hm hx m.val).zero Y) A hd

abbrev Fiber (m : Clusters hζ) := {j : Gal(E/F) × Bool // owner hζ (baseEquiv hF j) = m}

theorem slice_core (hy : (X:ℝ) ≤ Y) (f : Bool × Cell X → ℕ)
    (m : Clusters hζ) (j : Fiber hζ hF m) {u : ℝ} (hu : 1 ≤ u) (hu' : u < X)
    (s : Cell X) (hs : inside s u) :
    let P := (family hζ hm hx hF Y A hd).slice m
    P.D f (hζ.autToPow ℚ (baseEquiv hF j.val),u) = f (P.chart.cell (j,s)) :=
  rule_core hζ hm hx hy f j.property hu hu' s hs

theorem slice_gap (f : Bool × Cell X → ℕ)
    (m : Clusters hζ) (j : Fiber hζ hF m) {u : ℝ} (hu : 0 < u) (hu' : (X:ℝ) ≤ u)
    (hh : u < M-1) :
    let P := (family hζ hm hx hF Y A hd).slice m
    P.D f (hζ.autToPow ℚ (baseEquiv hF j.val),u) = 0 :=
  rule_gap hζ hm hx Y f j.property hu hu' hh

end
end Erdos137.Scalar.Sink.Cyclotomic
