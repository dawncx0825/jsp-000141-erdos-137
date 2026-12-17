import ScalarFramePriorSwap
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}
  {P : Shadow.Stage K A} (p : Product P) (Q : Shadow.Stage K (A.prod N))

def reindex (p : Product P) (Y : Type) : (X × Y) × p.D ≃ P.Y × Y :=
  (Robust.swap X Y p.D).trans (Equiv.prodCongr p.equiv.symm (Equiv.refl _))

omit [Nonempty Y] [Finite Y] in
theorem reindex_iso (N : Env Y) :
    ((A.prod N).prod p.env).IsIso (P.env.prod N) (reindex p Y) :=
  (Robust.swap_env A N p.env).trans (fun I _ _ => and_congr (p.iso.symm I _ _) Iff.rfl)

def before (z : Q.Y × p.D) := reindex p Y (outside Q z)

theorem proj_before (z : Q.Y × p.D) : P.proj (before p Q z).1 = (Q.proj z.1).1 := by
  rw [← p.proj]
  change (p.equiv (p.equiv.symm ((Q.proj z.1).1,z.2))).1 = _
  rw [Equiv.apply_symm_apply]

theorem local_before :
    (Q.env.prod p.env).Local (P.env.prod N) (before p Q) :=
  fun _ _ _ h => (reindex_iso p N).local (local_out Q p.env h)

theorem local_old :
    (Q.env.prod p.env).Local P.env (fun z => (before p Q z).1) :=
  fun _ _ _ h => (local_before p Q h).1

def restored (S : Read L.series (fun _ => P.env)) (D : Read L.series (fun _ => N)) :=
  (S.left (fun _ => N) ⊔ D.right (fun _ => P.env)).comap
    (B:=fun _ => Q.env.prod p.env) (fun _ => before p Q) ⊔ (Q.aux.read L).left (fun _ => p.env)

def joint (U : Read L.series (fun _ => Q.env)) :=
  U.left (fun _ => p.env) ⊔ (P.aux.read L).comap (fun _ z => (before p Q z).1)

theorem step_low (hq : Robust Q) (S : Read L.series (fun _ => P.env))
    (D : Read L.series (fun _ => N)) :
    S.cost + D.cost + Asymptotic.const L.U Q.base ≤ (restored p Q S D).cost := by
  let R := S.left (fun _ => N) ⊔ D.right (fun _ => P.env)
  have h := hq.low L p.env (R.comap (fun _ => reindex p Y))
  rw [Read.cost_comap (.of_forall fun _ => reindex_iso p N),
    Read.comap_comap (.of_forall fun _ => (reindex_iso p N).local)
      (.of_forall fun _ => local_out Q p.env)] at h
  unfold R at h
  rw [Read.cost_prod] at h
  exact h

theorem step_high (hp : Robust P) (U : Read L.series (fun _ => Q.env)) :
    (joint p Q U).cost ≤ U.cost + Asymptotic.const L.U (P.base+P.err) := by
  have h := (((hp.high L).comap (.of_forall fun _ => local_old p Q)).sup_left
    (U.left (fun _ => p.env))).cost
  rw [Read.comap_bot (.of_forall fun _ => local_old p Q),sup_bot_eq,Read.cost_left] at h
  exact h

end
end Erdos137.Scalar.Frame.Cold.Prior
