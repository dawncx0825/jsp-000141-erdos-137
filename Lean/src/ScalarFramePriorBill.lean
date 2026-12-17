import ScalarFramePriorVector
import ScalarFramePriorPrice
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} [Fintype Q] {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}



variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {y : Q → P → Y → Vec K n}
  (F : Fleet A x e H weight I d T J univ) (G : Fleet B y e H weight I d T J univ)
  (C : Q → Circuit K P n e weight I d T J)

variable {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)

def bill (M : Test K A) : Test K F.work.env :=
  M.pull F.work.loc + F.work.aux + outputs r (vector_typed F)

theorem bill_present (M : Test K A) : F.work.aux.read L ≤ (bill F r M).read L := by
  rw [bill,Test.read_add,Test.read_add]
  exact le_sup_right.trans le_sup_left

theorem bill_seen (M : Test K A) {z : W.Val (fun _ => F.work.Y)}
    (ha : W.Assigns (fun _ => F.work.env) z) :
    W.Sees ((bill F r M).read L) z ↔
      (W.Sees (M.read L) (fun i w => F.work.proj (z i w)) ∧ W.Sees (F.work.aux.read L) z)
      ∧ W.Sees ((outputs r (vector_typed F)).read L) z := by
  simp only [bill,Test.read_add,Test.read_pull,World.sees_sup,World.sees_comap
    (.of_forall fun _ => F.work.loc),ha,true_and]

theorem bill_pure (M : Test K A) (hm : M.Pure) : (bill F r M).Pure := by
  have hp : (M.pull F.work.loc).Pure := by
    have hall (t : Test K A) (p : Win K F.work.env → Prop) :
        (t.pull F.work.loc).All p ↔ t.All (fun w => p (w.pull F.work.loc)) := by
      induction t using Test.induct2 <;> simp_all
    simpa [Test.Pure,hall] using hm
  have ht : (outputs r (vector_typed F)).Taps := by simp [outputs,Test.Taps]
  exact (Test.all_add ..).mpr ⟨(Test.all_add ..).mpr ⟨hp,F.work.taps.pure⟩,ht.pure⟩

theorem rms_stage (w : Win K A) : (w.pull F.work.loc).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite F.work.Y
  have he (σ : K →+* ℂ) := F.flat.mean (fun x => ‖σ ((w.x x : K) / w.d)‖ ^ 2)
  simp only [Win.rms,Win.pull,Function.comp_apply,he]
  rfl

theorem bill_fee (M : Test K A) : (bill F r M).fee = M.fee := by
  have ht : (outputs r (vector_typed F)).Taps := by simp [outputs,Test.Taps]
  rw [bill,map_add,map_add,F.work.taps.fee,ht.fee,add_zero,add_zero]
  induction M using Test.induct2 <;> simp_all [rms_stage F]

end
end Erdos137.Scalar.Frame.Cold.Prior
