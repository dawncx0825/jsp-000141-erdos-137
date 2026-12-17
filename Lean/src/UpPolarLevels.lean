import UpPolarRows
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
  {W : World L} (M R₀ : Matrix (Fin n) (Fin n) (𝓞 K)) {a : Fin n → 𝓞 K}
  {F R : Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


def levels (L : Series u) (A : Env Y) (c : Cut) (f : Fin n → Y → 𝓞 K) (h : Fin n → ℝ) :=
  univ.sup fun j => (Read.tapMod c (h j) 0 (f j) : Read L (fun _ => A))

theorem level_le [Fact (¬ CountableInterFilter u.toFilter)] {f : Fin n → Y → 𝓞 K} {h : Fin n → ℝ}
    (hf : ∀ i, A.Typed c.I (f i)) : levels L A c f h ≤ V ↔ ∀ i, ExactAt V c (h i) (f i) := by
  constructor
  · intro hv i W x hx
    exact ((World.sees_tapMod (hf i)).mp ((World.sees_finset_sup.mp
      (hx.mono hv)).2 i (mem_univ _))).2
  intro hu
  refine Read.le_iff.mpr fun W x hx => World.sees_finset_sup.mpr ⟨hx.assigns,fun i _ => ?_⟩
  exact (World.sees_tapMod (hf i)).mpr ⟨hx.assigns,hu i W x hx⟩

theorem level_interp {f : Fin n → Y → 𝓞 K} {d e z : Fin n → ℝ} (hf : ∀ i, A.Typed c.I (f i))
    (h : ∀ j, z j = (1-t)*d j+t*e j) :
    Read.Interp t (levels L A c f d) (levels L A c f e) (levels L A c f z) :=
  Read.interp_finset_sup fun j _ => Read.interp_tapMod (hf j) (h j)

def coupleRows (M : Matrix (Fin n) (Fin n) (𝓞 K)) (j : Fin n) :=
  Φ (M j) + Ψ (basis j)

def frontRows (L : Series u) (A : Env Y) (c : Cut) (o : ℝ) (r : ℕ → ℝ) :=
  levels L A c (fun j => Φ (M j)) (fun j => o+r (j.val+1)) ⊔
    levels L A c (fun j => Ψ (basis j)) (fun _ => o+r 0)

def rearRows (L : Series u) (A : Env Y) (c : Cut) (o : ℝ) (r : ℕ → ℝ) :=
  levels L A c (coupleRows Φ Ψ M) (back o r) ⊔
    levels L A c (fun j => Ψ (basis j)) (fun _ => o)

def middleRows (L : Series u) (A : Env Y) (c : Cut) (z : ℝ) :=
  levels L A c (fun j => Φ (basis j)) (fun _ => z) ⊔
    levels L A c (fun j => Ψ (basis j)) (fun _ => z)

theorem pair_typed (hf : ∀ a, A.Typed c.I (Φ a)) (hg : ∀ a, A.Typed c.I (Ψ a)) :
    ∀ j, A.Typed c.I (coupleRows Φ Ψ M j) :=
  fun j _ _ h => congrArg₂ (·+·) (hf _ h) (hg _ h)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.level_le
#print axioms Erdos137.Calibration.level_interp

