import UpPolarMiddle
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


variable [Fact (¬ CountableInterFilter u.toFilter)]

def completedRows (L : Series u) (A : Env Y) (c : Cut) (o : ℝ) (r : ℕ → ℝ) :=
  levels L A c (coupleRows Φ Ψ M) (back o r) ⊔
    levels L A c (fun j => Φ (basis j)) (fun _ => o)

theorem complete_spare (hd : DepthRange o H r)
    (hf : ∀ a, A.Typed c.I (Φ a)) (hg : ∀ a, A.Typed c.I (Ψ a)) :
    rearRows M Φ Ψ L A c o r ≤ completedRows M Φ Ψ L A c o r := by
  unfold rearRows completedRows
  refine sup_le le_sup_left ((level_le (fun j => hg (basis j))).mpr ?_)
  intro j W x hx
  obtain ⟨hp,hy⟩ := World.sees_sup.mp hx
  have h₁ := ((World.sees_tapMod (pair_typed M Φ Ψ hf hg j)).mp
    ((World.sees_finset_sup.mp hp).2 j (mem_univ _))).2
  have h₂ := tap_sum (viewMap Φ (W:=W) x) (M j) (t:=o) (c:=c)
    (fun i _ => ((World.sees_tapMod (hf (basis i))).mp
      ((World.sees_finset_sup.mp hy).2 i (mem_univ _))).2)
  have ht : o ≤ back o r j :=
    le_add_of_nonneg_right (sub_nonneg.mpr (hd.order (Nat.zero_le _)))
  exact ((h₁.mono ht).sub h₂).congr (.of_forall fun a => funext fun w => by
    simp [coupleRows,viewMap])

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.complete_spare
