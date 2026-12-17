import ScalarFrameShadowRecover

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


def overhead (c : Cut) (n H R ℓ : ℝ) : ℝ :=
  c.J.mass * H * (n * (4 * exp (-ℓ))) + 2 * fee n H (c.I.hi-c.I.lo) R ℓ

set_option maxHeartbeats 600000 in
theorem cheap {R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ((tests b hf r ℓ H).read L).UB ⊥
      (Asymptotic.const L.U (c.J.mass*H*log (Nat.card (Fresh r ℓ S)) +
        overhead c (Nat.card (J × S)) H R ℓ)) := by
  have h0 : (ambient r ℓ A c S).Typed c.I (fun z => f z.1) := fun _ _ h => hf h.1
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ :=
    exists_cast (c:=c) L.series b le_rfl hH hR hℓ h0 hr hub (fun z => hx z.1)
  let T := Box S (fun j => r j + ℓ + ℓ)
  let v (t : Y × T) := t.2.val b - (proj t).2.val b
  have hv : (B.prod (Env.atom c.J T)).Typed c.J v := by
    intro t t' h
    unfold v
    rw [(k.loc h).2 le_rfl,h.2 le_rfl]
  have hcard : log (Set.range v).ncard ≤ log (Nat.card (Fresh r ℓ S)) +
      Nat.card (J × S) * (4 * exp (-ℓ)) := by
    have hh := log_range_sub (r:=fun j => r j + ℓ + ℓ) b (fun t : T => t.val b)
      (fun j => by specialize hr j; positivity) (fun x => x.val_bound b) hℓ
    refine le_trans (log_le_log (by exact_mod_cast (Set.ncard_pos (Set.finite_range v)).mpr (Set.range_nonempty v)) ?_) hh
    exact_mod_cast Set.ncard_le_ncard (show Set.range v ⊆ Set.range
      (fun z : T × Fresh r ℓ S => z.1.val b - z.2.val b) from by
        rintro _ ⟨t,rfl⟩; exact ⟨(t.2,(proj t).2),rfl⟩)
  rw [overhead,← add_assoc,map_add]
  refine k.ub ?_
  have hu := Read.tap_ub (L:=L.series) (up H) 0 (.of_forall fun _ => hv)
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hH,Sector.width_const,
    Asymptotic.mk_const] at hu
  rw [← mul_add]
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hcard (mul_nonneg c.J.mass_pos.le hH)))
  refine Read.le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  refine k.sees.mpr ⟨ha,(see b hf r ℓ L).mpr ⟨ha.map k.loc_ev,fun j => ?_⟩⟩
  have htv : W.HasTapMod c H 0 (fun i w => v (t i w) j) :=
    World.hasTapMod_of_at ((ha.typed (.of_forall fun _ => hv.mono c.le)).map (fun _ y => y j))
      (ha.zero.map (fun _ y => v y j)) (hat.map (fun _ y => y j)) (by simp)
  refine ((hs W t he j).add htv).congr (.of_forall fun i => funext fun w => ?_)
  simp [v,raw]

theorem extend {R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    Extension A Prod.fst ((tests b hf r ℓ H).read L)
      (overhead c (Nat.card (J × S)) H R ℓ) :=
  extension_of_ub b hf r ℓ L hH _ (cheap b hf r ℓ L hH hR hℓ hr hub hx)

end
end Erdos137.Scalar.Frame.Cold.Shadow
