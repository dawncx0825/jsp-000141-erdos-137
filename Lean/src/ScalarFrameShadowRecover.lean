import ScalarFrameShadowBox

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {K X J S : Type} [Field K] [NumberField K]
  [Finite X] [Nonempty X] [Fintype J] [Finite S]
  {A : Env X} {c : Cut} {f : X → J → 𝓞 K}
  (b : Module.Basis S ℤ (𝓞 K)) (hf : A.Typed c.I f)
  (r : J → ℝ) (ℓ : ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {H : ℝ}


set_option maxHeartbeats 500000 in
theorem recover :
    (Read.tap (up H) (fun _ => id) : Read L.series (fun _ => Env.atom c.J (Fresh r ℓ S))).right
        (fun _ => A) ≤ (tests b hf r ℓ H).read L ⊔
      (Read.tap (up H) (fun _ => f) : Read L.series (fun _ => A)).left
        (fun _ => Env.atom c.J (Fresh r ℓ S)) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  erw [World.sees_sup,see,World.sees_left,World.sees_tap] at hz
  rw [World.sees_right,World.sees_tap]
  obtain ⟨⟨ha,hc⟩,_,hx,ht⟩ := hz
  have hy := (World.assigns_prod.mp ha).2
  refine ⟨ha,hy,?_⟩
  have hnew : W.At (up H) (fun i w => (z i w).2.val b) := by
    refine World.at_pi.mpr fun j => ?_
    have h0 : W.HasTapMod c H 0 (fun i w => f (z i w).1 j) :=
      World.hasTapMod_of_at ((hx.typed (.of_forall fun _ => hf)).map (fun _ t => t j))
        (hx.zero.map (fun _ t => f t j)) (ht.map (fun _ t => t j)) (by simp)
    have hv : W.HasTapMod c H 0 (fun i w => (z i w).2.val b j) :=
      (h0.sub (hc j)).congr (.of_forall fun _ => funext fun _ => by simp [raw])
    exact hv.at_exact ((World.assigns_atom.mp hy).1.map (fun _ t => t.val b j))
  exact hnew.of_factors (.of_forall fun i w t he => Box.val_injective b he)

theorem extension_of_ub (hH : 0 ≤ H) (δ : ℝ)
    (hu : ((tests b hf r ℓ H).read L).UB ⊥
      (Asymptotic.const L.U (c.J.mass*H*log (Nat.card (Fresh r ℓ S))+δ))) :
    Extension A Prod.fst ((tests b hf r ℓ H).read L) δ := by
  have he := recover (H:=H) b hf r ℓ L
  rw [map_add,← Read.cost_tap_id_atom_up (L:=L.series) hH] at hu
  refine ⟨Env.local_fst,fun h => ?_,fun h => ?_⟩
  · simpa using Read.ub_fresh hu he h
  simpa using Read.bound_fresh hu.bound he h

end
end Erdos137.Scalar.Frame.Cold.Shadow
