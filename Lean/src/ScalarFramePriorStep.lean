import ScalarFramePriorBoth
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}
  {P : Shadow.Stage K A} (p : Product P) (Q : Shadow.Stage K (A.prod N))

variable {S S' : Read L.series (fun _ => P.env)} {D : Read L.series (fun _ => N)}
  {U : Read L.series (fun _ => Q.env)} {δ : Asymptotic L.U}

def Supply (S : Read L.series (fun _ => P.env)) (D : Read L.series (fun _ => N))
    (U : Read L.series (fun _ => Q.env)) :=
  ∀ (W : World L.series) (z : W.Val (fun _ => Q.Y × p.D)),
    W.Sees U (fun i t => (z i t).1) →
    W.Sees (P.aux.read L) (fun i t => (before p Q (z i t)).1) →
    W.Sees S (fun i t => (before p Q (z i t)).1) ∧
    W.Sees D (fun i t => (Q.proj (z i t).1).2)

theorem supplies (hu : Q.aux.read L ≤ U) (hs : Supply p Q S' D U) :
    restored p Q S' D ≤ joint p Q U := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hz
  have ha := (World.sees_comap (.of_forall fun _ => Env.local_fst) |>.mp h₁).2
  have hb := (World.sees_comap (.of_forall fun _ => local_old p Q) |>.mp h₂).2
  obtain ⟨hS,hD⟩ := hs W z ha hb
  have hset := (World.sees_comap (.of_forall fun _ => local_before p Q)
    (T:=⊥) (x:=z)).mp (by
      rw [Read.comap_bot (.of_forall fun _ => local_before p Q)]
      exact hz.mono bot_le)
  refine World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => local_before p Q)).mpr
    ⟨hz.assigns,World.sees_sup.mpr ⟨?_,?_⟩⟩,?_⟩
  · exact (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨hset.2.assigns,hS⟩
  · exact (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr ⟨hset.2.assigns,hD⟩
  · exact (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨hz.assigns,ha.mono hu⟩

theorem restore_top (ht : S.UB S' δ) :
    (restored p Q S D).UB (restored p Q S' D) δ :=
  ((((ht.comap (.of_forall fun _ => Env.local_fst)).sup_right (D.right (fun _ => P.env))).comap
    (.of_forall fun _ => local_before p Q)).sup_right _)

def net (P : Shadow.Stage K A) (S : Read L.series (fun _ => P.env)) :=
  S.cost - Asymptotic.const L.U P.base

theorem step (hp : Robust P) (hq : Robust Q) (hu : Q.aux.read L ≤ U)
    (ht : S.UB S' δ) (hs : Supply p Q S' D U) :
    net P S + D.cost ≤ net Q U + Asymptotic.const L.U P.err + δ := by
  have h := (step_low p Q hq S D).trans
    (((restore_top p Q ht).mono le_rfl (supplies p Q hu hs)).cost.trans
      (add_le_add_left (step_high p Q hp U) δ))
  rw [map_add] at h
  unfold net
  calc
    _ = S.cost + D.cost + Asymptotic.const L.U Q.base -
      (Asymptotic.const L.U P.base + Asymptotic.const L.U Q.base) := by abel
    _ ≤ _ := sub_le_sub h (le_refl (Asymptotic.const L.U P.base + Asymptotic.const L.U Q.base))
    _ = _ := by abel

end
end Erdos137.Scalar.Frame.Cold.Prior
