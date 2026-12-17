import UpPolarPath
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {κ H : ℝ} {B D : Band} (C : Chart b κ B H)
  {t d e m : ℝ}


def jetLine (c : Cut) (D : Band) (s : Jets.Slot p K) (l : ℕ) (d : ℝ) :=
  ((T.jet c.J s l (C.rect D d)).pull T.lit).raw

variable (D : Band) (s : Jets.Slot p K) (l : ℕ)

theorem jet_slope (hD : D ≤ B) : Slope (jetLine T C c D s l) H := by
  intro X _ _ E f hf d e t m hd he ht hm
  have h : Curved (fun r => (T.jet c.J s l r).pull T.lit) :=
    Curved.pull (T.curved_jet c.J s l) _
  exact local_interp (c:=c) h hf (rect_chord C hD hd he ht hm)

theorem jet_sees (W : World L) (x : W.Val (fun _ => Y)) (hx : W.Assigns (fun _ => A) x)
    {f : Y → 𝓞 K} (hf : A.Typed c.J f) (hd : 0 ≤ d) :
    W.Sees ((jetLine T C c D s l d).read (fun _ z => modO _ (f z)) : Read L (fun _ => A)) x ↔
      actual T W c s (C.rect D d) l (fun i w => f (x i w)) :=
  sees_focused W _ (.of_forall fun _ => hf.post _) ((T.ceil_jet c.J s l
    (C.wants hd).1).pull hd T.lit) x hx

variable {F : Type} [Finite F] [AddCommGroup F]

def gateLine (L : Series u) (I : Sector) (F : Type) [Finite F] [AddCommGroup F] (d : ℝ) :=
  (Probe.tap (up d) : Probe L I (fun _ => F))

theorem gate_slope : Slope (gateLine L c.J F) H := by
  intro X _ _ E f hf d e t m hd he ht hm
  simpa only [gateLine,Probe.read_tap hf] using
    (Read.interp_tap (L:=L) (A:=fun _ => E) (a:=up d) (b:=up e) (c:=up m)
      (t:=t) f (by rw [hm, up_add,up_mul,up_mul]))

theorem gate_sees (W : World L) (x : W.Val (fun _ => Y)) (hx : W.Assigns (fun _ => A) x)
    {f : Y → F} (hf : A.Typed c.J f) :
    W.Sees ((gateLine L c.J F d).read (fun _ => f) : Read L (fun _ => A)) x ↔
      W.Has (gate L c d F) (fun i w => f (x i w)) := by
  rw [World.sees_read (.of_forall fun _ => hf),and_iff_right hx]
  refine (World.has_focus_iff c.le (le_refl _) (hx.typed (.of_forall fun _ => hf)) ?_).symm
  rw [sub_self]; exact World.has_zero

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.jet_sees
#print axioms Erdos137.Calibration.jet_slope
#print axioms Erdos137.Calibration.gate_sees
#print axioms Erdos137.Calibration.gate_slope

