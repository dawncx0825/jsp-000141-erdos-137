import UpPolarBundle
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
variable {n : ℕ} {σ γ : Type} [Fintype γ]
  {F R : σ → Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (M R₀ : σ → Matrix (Fin n) (Fin n) (𝓞 K)) (o : γ → ℝ) (r : ℕ → ℝ) (c : γ → Cut)
  (Φ : σ → γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  [Fact (¬ CountableInterFilter u.toFilter)]

variable {M R₀ o r c Φ Ψ} {base : σ → Read L (fun _ => A₀.prod A)}
    (h : RowSet M R₀ o r c Φ Ψ F R V base H)


def tapsAt (L : Series u) (A : Env Y) (c : γ → Cut)
    (Ψ : γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) (z : γ → ℝ) :=
  univ.sup fun i => levels L A (c i) (fun j => Ψ i (basis j)) (fun _ => z i)

include h in
theorem RowSet.both (l : σ) :
    Read.Interp (1/2) (F l) (R l)
      (base l ⊔ ((tapsAt L A₀ c (Φ l) (fun i => mid (o i) r)).left (fun _ => A) ⊔
        (tapsAt L A c Ψ (fun i => mid (o i) r)).right (fun _ => A₀))) := by
  refine (h.blend l).mono le_rfl le_rfl (sup_le_sup le_rfl ?_)
  unfold tapsAt Read.left Read.right
  rw [Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
      Read.comap_finset_sup (.of_forall fun _ => Env.local_snd)]
  apply sup_le
  · refine Finset.sup_mono_fun fun i _ => ?_
    apply le_trans _ le_sup_left
    unfold levels
    rw [Read.comap_finset_sup (.of_forall fun _ => Env.local_fst)]
    refine le_of_eq (sup_congr rfl fun j _ => ?_)
    exact Read.comap_tapMod Env.local_fst ((h.active l i (basis j)).mono (c i).le)
  refine Finset.sup_mono_fun fun i _ => ?_
  apply le_trans _ le_sup_right
  unfold levels
  rw [Read.comap_finset_sup (.of_forall fun _ => Env.local_snd)]
  refine le_of_eq (sup_congr rfl fun j _ => ?_)
  exact Read.comap_tapMod Env.local_snd ((h.spare i (basis j)).mono (c i).le)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowSet.both

