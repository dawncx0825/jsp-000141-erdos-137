import ScalarFrameCarryDeck
import ScalarFramePriorRobust
import OAI.NumberTheory.Beal.ProbeCalculus.Raise
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} {Q : Shadow.Stage K P.env}
  {s b c : ℝ}




/-- The input letters at the shift plus the elevated auxiliary tests recover the
whole shifted stage. Their incremental charge is exactly the fresh-letter term
and a separate error allowance. -/
structure Raised (P : Shadow.Stage K A) (L : ScaledModel v κ) (s b : ℝ) where
  p : Product P
  rows : Rows p.D
  env : rows.env = p.env
  U : Read L.series (fun _ => P.env)
  pay : U.UB ⊥ (Asymptotic.const L.U (charge rows (fun _ => s) + (P.base + b)))
  see : ∀ (W : World L.series) (z : W.Val (fun _ => P.Y)), W.Assigns (fun _ => P.env) z →
    ((W.shift (-up s)).Sees (P.aux.read L) z ↔
      W.At (up s) (fun i w => P.proj (z i w)) ∧ W.Sees U z)

namespace Raised

def start (K : Type) [Field K] [NumberField K] (A : Env X)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (s : ℝ) :
    Raised (Shadow.Stage.start K A) L s 0 where
  p := ⟨PUnit,Env.atom default _, (Equiv.prodPUnit X).symm,
    fun _ _ _ => ⟨fun h => ⟨h,fun _ => rfl⟩,fun h => h.1⟩,fun _ => rfl⟩
  rows := Rows.atom default PUnit
  env := Env.ext fun _ _ _ => Rows.atom_rel
  U := ⊥
  pay := by
    change (⊥ : Read L.series (fun _ => A)).UB ⊥
      (Asymptotic.const L.U (charge (Rows.atom default PUnit) (fun _ => s) + (0+0)))
    simpa [charge,Rows.atom] using (Read.ub_refl (L:=L.series) (A:=fun _ => A) ⊥)
  see W z hz := by
    change (W.shift (-up s)).Sees ((0 : Test K A).read L) z ↔
      W.At (up s) z ∧ W.Sees (⊥ : Read L.series (fun _ => A)) z
    erw [Test.read_zero,World.sees_bot,World.assigns_shift_iff hz,neg_neg,World.sees_bot,
      and_iff_left hz]

omit [Finite X] [Nonempty X] in
theorem charge_prod (x : Rows X) (y : Rows Y) (s : ℝ) :
    charge (x.prod y) (fun _ => s) = charge x (fun _ => s) + charge y (fun _ => s) := by
  change (∑ i : x.ι ⊕ y.ι, (Sum.elim x.tag y.tag i).mass *
    s * log (Nat.card (Sum.elim x.α y.α i))) = _
  rw [Fintype.sum_sum_type]
  rfl

def join (x : Raised P L s b) (y : Raised Q L s c) :
    Raised (P.join Q) L s (b+c) where
  p := Robust.combine x.p y.p
  rows := x.rows.prod y.rows
  env := by
    change _ = x.p.env.prod y.p.env
    rw [← x.env,← y.env]
    exact Env.ext fun _ _ _ => x.rows.prod_rel y.rows
  U := x.U.comap (B:=fun _ => Q.env) (fun _ => Q.proj) ⊔ y.U
  pay := by
    have hu := (x.pay.comap (.of_forall fun _ => Q.loc)).sup y.pay
    rw [Read.comap_bot (.of_forall fun _ => Q.loc),sup_bot_eq,← map_add] at hu
    refine hu.weaken (Asymptotic.const_le.mpr ?_)
    change _ ≤ charge (x.rows.prod y.rows) (fun _ => s) + (P.base + Q.base + (b+c))
    rw [charge_prod]
    exact le_of_eq (by ring)
  see W z hz := by
    change (W.shift (-up s)).Sees ((P.aux.pull Q.loc + Q.aux).read L) z ↔ _
    erw [Test.read_add,Test.read_pull,World.sees_sup,World.sees_comap (.of_forall fun _ => Q.loc),
      y.see W z hz,x.see W _ (hz.map (.of_forall fun _ => Q.loc)),
      World.assigns_shift_iff hz,neg_neg,World.sees_sup,World.sees_comap
        (.of_forall fun _ => Q.loc)]
    have hh : W.At (up s) (fun i w => Q.proj (z i w)) → W.Sees y.U z → W.At (up s) z := by
      intro h k
      have hh := ((y.see W z hz).mpr ⟨h,k⟩).assigns
      erw [World.assigns_shift_iff hz,neg_neg] at hh
      exact hh
    refine ⟨fun h => ⟨h.1.2.1,⟨hz,h.1.2.2⟩,h.2.2⟩,fun h => ?_⟩
    have he := ((x.see W _ (hz.map (.of_forall fun _ => Q.loc))).mpr
      ⟨h.1,h.2.1.2⟩).assigns
    rw [World.assigns_shift_iff (hz.map (.of_forall fun _ => Q.loc)),neg_neg] at he
    exact ⟨⟨hh he h.2.2,h.1,h.2.1.2⟩,he,h.2.2⟩
end Raised

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
