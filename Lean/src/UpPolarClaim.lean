import UpPolarPool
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
  {σ : Type} [Fintype σ] [Nonempty σ] {u₀ : σ} {F R : σ → Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


theorem Pool.jet (s : Jets.Slot p K) (l : ℕ)
    (ha : retained i a) (hg : A.Typed c.J (Ψ a))
    {z δ : ℝ} (hd : 0 ≤ z + (Fintype.card σ:ℝ)⁻¹*δ)
    (hub : z + (Fintype.card σ:ℝ)⁻¹*δ ≤ t)
    (h : Attached (F u₀) (R u₀) V (fun x => ray T C c D s l A (Ψ a) (z+x*δ))) :
    Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
      (∀ j, i < j → W.HasTapMod c t 0 (fun l w => Ψ (basis j) (x l w))) →
      actual T W c s (C.rect D (z+(Fintype.card σ:ℝ)⁻¹*δ)) l
        (fun l w => Ψ (basis i) (x l w))) := by
  refine Pool.single h fun Z hZ W x hx hp => ?_
  have hu := (jet_sees T C D s l W x hx.assigns hg hd).mp (hx.mono hZ)
  exact eliminate_blank T (viewMap Ψ (W:=W) x) ha hd (C.wants hd).1
    (fun j hj => (hp j hj).mono hub) hu

variable {S : Type} [Field S] [Finite S] (ψ : (Fin n → S) →ₗ[S] (Y → S))

theorem Pool.residue {a : Fin n → S}
    (ha : First i a) (hg : A.Typed c.J (ψ a))
    {z δ : ℝ} (hub : z + (Fintype.card σ:ℝ)⁻¹*δ ≤ t)
    (h : Attached (F u₀) (R u₀) V (fun x => gateRead c L A (ψ a) (z+x*δ))) :
    Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
      (∀ j, i < j → ∀ d ≤ t, W.Has (gate L c d S) (fun l w => ψ (Pi.single j 1) (x l w))) →
      W.Has (gate L c (z+(Fintype.card σ:ℝ)⁻¹*δ) S)
        (fun l w => ψ (Pi.single i 1) (x l w))) := by
  refine Pool.single h fun Z hZ W x hx hp => ?_
  have hu := (gate_sees W x hx.assigns hg).mp (hx.mono hZ)
  exact gate_blank (viewMap ψ (W:=W) x) ha (fun j hj => hp j hj _ hub) hu

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Pool.jet
#print axioms Erdos137.Calibration.Pool.residue
