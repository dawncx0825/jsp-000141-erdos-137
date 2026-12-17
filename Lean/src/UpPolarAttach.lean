import UpPolarLine
import UpPolarCenter
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {X : Type} [Finite X] [Nonempty X] {A₀ : Env X}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {κ H : ℝ} {B D : Band} (C : Chart b κ B H)
  {t d e m : ℝ}

variable (c : Cut) (D : Band) (s : Jets.Slot p K) (l : ℕ)

def coupled {G : Type} [Add G] (f : X → G) (g : Y → G) (w : X × Y) :=
  f w.1 + g w.2

def ray (A : Env Y) (f : Y → 𝓞 K) (d : ℝ) : Read L (fun _ => A) :=
  (jetLine T C c D s l d).read (fun _ z => modO _ (f z))

theorem coupled_typed {G : Type} [Add G] {f : X → G} {g : Y → G}
    (hf : A₀.Typed c.J f) (hg : A.Typed c.J g) : (A₀.prod A).Typed c.J (coupled f g) :=
  fun _ _ a => congrArg₂ (·+·) (hf a.1) (hg a.2)

theorem ray_cross (hD : D ≤ B) {f : X → 𝓞 K} {g : Y → 𝓞 K}
    (hf : A₀.Typed c.J f) (hg : A.Typed c.J g)
    {z δ : ℝ} (hd : d ∈ Set.Icc 0 H) (he : e ∈ Set.Icc 0 H)
    (hz : z ∈ Set.Icc 0 H) (hm : z + δ = (d+e)/2) :
    Crossing (ray T C c D s l (A₀.prod A) (coupled f g) d)
      (ray T C c D s l (A₀.prod A) (coupled f g) e)
      (ray T C c D s l (A₀.prod A) (coupled f g) (z+δ))
      (fun x => ray T C c D s l A g (z+x*δ)) := by
  simpa only [ray,coupled,map_add] using!
    path_cross (jet_slope T C D s l (c:=c) hD)
      (fun _ z => modO _ (f z)) (fun _ z => modO _ (g z))
      (.of_forall fun _ => hf.post _) (.of_forall fun _ => hg.post _) hd he hz hm

variable {F : Type} [Finite F] [AddCommGroup F]

def gateRead (L : Series u) (A : Env Y) (g : Y → F) (d : ℝ) : Read L (fun _ => A) :=
  (gateLine L c.J F d).read (fun _ => g)

theorem gate_cross {f : X → F} {g : Y → F}
    (hf : A₀.Typed c.J f) (hg : A.Typed c.J g)
    {z δ : ℝ} (hd : d ∈ Set.Icc 0 H) (he : e ∈ Set.Icc 0 H)
    (hz : z ∈ Set.Icc 0 H) (hm : z + δ = (d+e)/2) :
    Crossing (gateRead c L (A₀.prod A) (coupled f g) d)
      (gateRead c L (A₀.prod A) (coupled f g) e)
      (gateRead c L (A₀.prod A) (coupled f g) (z+δ))
      (fun x => gateRead c L A g (z+x*δ)) :=
  path_cross (gate_slope (c:=c) (L:=L) (F:=F)) (fun _ => f) (fun _ => g)
    (.of_forall fun _ => hf) (.of_forall fun _ => hg) hd he hz hm

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.ray_cross
#print axioms Erdos137.Calibration.gate_cross

