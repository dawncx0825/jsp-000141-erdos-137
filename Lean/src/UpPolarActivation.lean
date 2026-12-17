import UpPolarAttached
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


open Erdos137.Scalar.Frame.Clear
variable {n : ℕ} {o : ℝ} {r : ℕ → ℝ} {k : ℕ} {i : Fin n}
  {J : Fin n → Fin n → 𝓞 K} {a : Fin n → 𝓞 K}
  {F R : Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


def viewMap {S : Type} [CommRing S] (Φ : (Fin n → S) →ₗ[S] (X → S))
    {W : World L} (x : W.Val (fun _ => X)) :
    (Fin n → S) →ₗ[S] W.Val (fun _ => S) where
  toFun r l w := Φ r (x l w)
  map_add' _ _ := by funext l w; simp
  map_smul' _ _ := by funext l w; simp

def heightGain (r : ℕ → ℝ) (k : ℕ) (i : Fin n) := (r k - r (i.val+1))/2
def mid (o : ℝ) (r : ℕ → ℝ) := o + r 0/2
def back (o : ℝ) (r : ℕ → ℝ) (i : Fin n) := o + (r 0-r (i.val+1))

structure DepthRange (o H : ℝ) (r : ℕ → ℝ) : Prop where
  start : 0 ≤ o
  nonneg : ∀ j, 0 ≤ r j
  order : Antitone r
  fits : o + r 0 ≤ H

theorem DepthRange.go (h : DepthRange o H r) (k : ℕ) :
    o+r k ∈ Set.Icc 0 H :=
  ⟨add_nonneg h.start (h.nonneg _),
    (add_le_add le_rfl (h.order (Nat.zero_le _))).trans h.fits⟩

theorem DepthRange.rev (h : DepthRange o H r) (i : Fin n) :
    back o r i ∈ Set.Icc 0 H :=
  ⟨add_nonneg h.start (sub_nonneg.mpr (h.order (Nat.zero_le _))),
    (add_le_add le_rfl (sub_le_self _ (h.nonneg _))).trans h.fits⟩

theorem DepthRange.middle (h : DepthRange o H r) : mid o r ∈ Set.Icc 0 H :=
  ⟨add_nonneg h.start (div_nonneg (h.nonneg _) (by norm_num)),
    (add_le_add le_rfl (half_le_self (h.nonneg _))).trans h.fits⟩

theorem depths_equal : mid o r + heightGain r k i = ((o+r k)+back o r i)/2 := by
  unfold mid heightGain back; ring

theorem ray_le (s : Jets.Slot p K) (l : ℕ) {f : Y → 𝓞 K}
    (hf : A.Typed c.J f) (hd : 0 ≤ d)
    (h : ∀ (W : World L) (x : W.Val (fun _ => Y)), W.Sees V x →
      actual T W c s (C.rect D d) l (fun t z => f (x t z))) :
    ray T C c D s l A f d ≤ V :=
  Read.le_iff.mpr fun W x hx =>
    (jet_sees T C D s l W x hx.assigns hf hd).mpr (h W x hx)

theorem gate_le {S : Type} [AddCommGroup S] [Finite S] {f : Y → S}
    (hf : A.Typed c.J f) (h : ∀ (W : World L) (x : W.Val (fun _ => Y)), W.Sees V x →
      W.Has (gate L c d S) (fun t z => f (x t z))) :
    gateRead c L A f d ≤ V :=
  Read.le_iff.mpr fun W x hx =>
    (gate_sees W x hx.assigns hf).mpr (h W x hx)
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.ray_le
#print axioms Erdos137.Calibration.gate_le
