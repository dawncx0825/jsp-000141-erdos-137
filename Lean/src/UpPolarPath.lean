import UpPolarCross
import Mathlib.Analysis.Convex.Jensen
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  {t d e m : ℝ}


variable {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
  {I : Sector} {H : ℝ}
def Slope (Q : ℝ → Probe L I Z) (H : ℝ) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} (g : ∀ i, Y → Z i),
    (∀ᶠ i in u, B.Typed I (g i)) → ∀ {d e t m : ℝ}, d ∈ Set.Icc 0 H → e ∈ Set.Icc 0 H →
    t ∈ Set.Icc (0:ℝ) 1 → m = (1-t)*d+t*e →
    Read.Interp t ((Q d).read g : Read L (fun _ => B)) ((Q e).read g) ((Q m).read g)

def link (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) := fun (i : ι) (w : X × Y) => f i w.1 + g i w.2

theorem path_cross {Q : ℝ → Probe L I Z} (hq : Slope Q H)
    (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i)
    (hf : ∀ᶠ i in u, A.Typed I (f i)) (hg : ∀ᶠ i in u, B.Typed I (g i))
    {z δ : ℝ} (hd : d ∈ Set.Icc 0 H) (he : e ∈ Set.Icc 0 H)
    (hz : z ∈ Set.Icc 0 H) (hm : z + δ = (d+e)/2) :
    Crossing (A:=A) (B:=B) ((Q d).read (link f g)) ((Q e).read (link f g))
      ((Q (z+δ)).read (link f g)) (fun x => (Q (z+x*δ)).read g) := by
  have h : Convex ℝ (Set.Icc (0:ℝ) H) := convex_Icc (0:ℝ) H
  have half : z+δ ∈ Set.Icc 0 H := by
    rw [hm,show (d+e)/2 = (1/2:ℝ) • d + (1/2:ℝ) • e by simp only [smul_eq_mul];ring]
    exact h hd he (by norm_num) (by norm_num) (by norm_num)
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : z+x*δ ∈ Set.Icc 0 H := by
    rw [show z+x*δ = (1-x) • z + x • (z+δ) by simp only [smul_eq_mul]; ring]
    exact h hz half (sub_nonneg.mpr hx.2) hx.1 (by ring)
  constructor
  · refine hq _ ?_ hd he (by norm_num) (by linarith)
    filter_upwards [hf,hg] with i hi hj
    exact fun _ _ a => congrArg₂ (·+·) (hi a.1) (hj a.2)
  · rw [one_mul]
    exact detach_read _ _ _ hf hg
  intro x y t hx hy ht
  exact hq _ hg (hh x hx) (hh y hy) ht (by ring)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.path_cross

