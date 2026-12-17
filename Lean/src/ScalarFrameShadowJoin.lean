import ScalarFrameShadowStage

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {A : Env X} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {a : ℝ} {W : World L.series}


namespace Stage
variable (P : Stage K A) (Q : Stage K P.env)

theorem pulled (t : Test K P.env) (ht : t.Taps) : (t.pull Q.loc).Taps := by
  induction t using Test.induct2 with
  | zero => simp [Test.Taps]
  | tap t h =>
    rw [Test.tap,Test.pull_run,Cmd.pull]
    exact Test.all_tap _ _ _
  | win w D h => exact False.elim ((Test.all_win _ _ _ _).mp ht)
  | add t u it iu =>
    rw [map_add]
    have h := (Test.all_add ..).mp ht
    exact (Test.all_add ..).mpr ⟨it h.1,iu h.2⟩

def join : Stage K A where
  Y := Q.Y
  env := Q.env
  proj := P.proj ∘ Q.proj
  loc := P.loc.comp Q.loc
  aux := P.aux.pull Q.loc + Q.aux
  taps := (Test.all_add ..).mpr ⟨pulled P Q _ P.taps,Q.taps⟩
  base := P.base+Q.base
  err := Q.err+P.err
  extn L _ ha := by
    rw [map_add,Test.read_add,← Test.pull_scale,Test.read_pull,mul_add]
    exact (P.extn L ha).comp (Q.extn L ha)
  balance L a ha V := by
    let R := V.comap (fun _ => P.proj) (B:=fun _ => P.env) ⊔ (P.aux.scale a).read L
    have h₁ := P.balance L ha V
    have h₂ := Q.balance L ha R
    have he : (V.comap (fun _ => P.proj ∘ Q.proj) ⊔
        ((P.aux.pull Q.loc + Q.aux).scale a).read L) =
        (R.comap (fun _ => Q.proj) ⊔ (Q.aux.scale a).read L) := by
      rw [map_add,Test.read_add,← Test.pull_scale,Test.read_pull]
      unfold R
      rw [Read.comap_sup (.of_forall fun _ => Q.loc),
          Read.comap_comap (.of_forall fun _ => P.loc) (.of_forall fun _ => Q.loc),sup_assoc]
      rfl
    rw [he]
    constructor
    · rw [mul_add,map_add,← add_assoc]
      exact (add_le_add_left h₁.1 _).trans h₂.1
    rw [show a*(P.base+Q.base+(Q.err+P.err)) =
      a*(P.base+P.err)+a*(Q.base+Q.err) by ring,map_add,← add_assoc]
    exact h₂.2.trans (add_le_add_left h₁.2 _)

theorem join_seen (z : W.Val (fun _ => Q.Y))
    (h : W.Sees (((P.join Q).aux.scale a).read L) z) :
    W.Sees ((P.aux.scale a).read L) (fun i w => Q.proj (z i w)) ∧
      W.Sees ((Q.aux.scale a).read L) z := by
  change W.Sees (((P.aux.pull Q.loc + Q.aux).scale a).read L) z at h
  rw [map_add,Test.read_add,← Test.pull_scale,Test.read_pull,World.sees_sup,
    World.sees_comap (.of_forall fun _ => Q.loc)] at h
  exact ⟨h.1.2,h.2⟩

end Stage

end
end Erdos137.Scalar.Frame.Cold.Shadow
