import UpPolarSupply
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

include C in
theorem rect_chord (hD : D ≤ B) (hd : d ∈ Set.Icc 0 H) (he : e ∈ Set.Icc 0 H)
    (ht : t ∈ Set.Icc 0 1) (hm : m = (1-t)*d + t*e) :
    Strip.Chord t (C.rect D d) (C.rect D e) (C.rect D m) := by
  have hb : m ∈ Set.Icc 0 H := by
    rw [hm]
    exact convex_Icc (0:ℝ) H hd he (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have f := C.flat hD hd.1 hd.2
  have g := C.flat hD he.1 he.2
  have h := C.flat hD hb.1 hb.2
  refine ⟨ht,fun r hr => ?_⟩
  by_cases hx : r ∈ C.rel D
  · rw [h.of_mem hx,f.of_mem hx,g.of_mem hx,hm]
  rw [h.onBand hx,f.onBand hx,g.onBand hx];ring

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {f : ∀ i, Y → X i}

theorem sees_focused (W : World L) (Q : BProbe L c.J X)
    (hf : ∀ᶠ i in u, A.Typed c.J (f i)) (hQ : Q.Ceil d)
    (x : W.Val (fun _ => Y)) (hx : W.Assigns (fun _ => A) x) :
    W.Sees (Q.raw.read f : Read L (fun _ => A)) x ↔
      W.Supplies c Q (fun i z => f i (x i z)) := by
  rw [World.sees_read hf,and_iff_right hx,World.Supplies]
  refine (World.has_focus_iff c.le hQ (hx.typed hf) ?_).symm
  rw [sub_self];exact World.has_zero

theorem local_interp {Q : Strip b → BProbe L c.J X} (hQ : Curved Q)
    (hf : ∀ᶠ i in u, A.Typed c.J (f i)) {r s w : Strip b} (h : Strip.Chord t r s w) :
    Read.Interp t ((Q r).raw.read f : Read L (fun _ => A))
      ((Q s).raw.read f) ((Q w).raw.read f) := by
  have hl : ∀ᶠ i in u, A.Local (Env.atom c.J (X i)) (f i) := hf.mono fun _ hi => Env.local_atom.mpr hi
  have hu := (hQ h (fun _ => id)).comap hl
  simp only [Read.comap_read hl atom_typed, id_eq] at hu
  exact hu

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.rect_chord
#print axioms Erdos137.Calibration.sees_focused
#print axioms Erdos137.Calibration.local_interp
