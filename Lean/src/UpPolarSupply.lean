import UpPolarGate
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {K : Type} [Field K] [NumberField K] {n : ℕ}
  {F : Type} [Field F] [Finite F] {t : ℝ} {i : Fin n} {a : Fin n → F}


variable {ξ : Type} [Fintype ξ] (E : ξ → Type) [∀ i, Finite (E i)]
  [∀ i, AddCommGroup (E i)]
  {x : W.Val (fun _ => 𝓞 K)} {d : ℝ} (δ : ξ → ℝ) (f : ∀ i, 𝓞 K →+ E i)

theorem gate_supply (hx : W.HasTapMod c d 0 x)
    (hd : 0 ≤ d) (hδ : ∀ i, 0 ≤ δ i)
    (h : ∀ i, δ i ≠ 0 → W.Has (gate L c (d+δ i) (E i)) (fun l z => f i (x l z))) :
    W.Supplies c (Cold.auxTaps E L c.J d δ) (fun l z i => f i (x l z)) := by
  have ht : W.Supplies c ⊥ (fun l z i => f i (x l z) : W.Val (fun _ => ∀ i, E i)) :=
    World.supplies_bot.mpr (World.has_tap.mpr
      ⟨hx.typed.map (fun _ u i => f i u), hx.floor.map (fun _ u i => f i u)⟩)
  refine (World.supplies_finset_sup ht).mpr fun i _ => World.supplies_pull.mpr ⟨ht,?_⟩
  rw [World.Supplies,raw_tap (add_nonneg hd (hδ i))]
  by_cases hz : δ i = 0
  · rw [hz,add_zero]
    exact hx.send_exact (fun _ => f i)
  exact h i hz

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.gate_supply
