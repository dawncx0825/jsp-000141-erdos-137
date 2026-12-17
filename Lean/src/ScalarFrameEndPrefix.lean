import ScalarFrameEndPage
import ScalarFramePriorBacklink
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ α β : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
    {v : FinPlace K} {κ : ℝ} {top ε : ℝ}

variable (U : Page K (Fin G → Fin n) b J)
    (M : ScaledModel v κ) (c : Fin b → Cut) (hc : ∀ i, J ≤ (c i).J)

set_option maxHeartbeats 800000 in
theorem prefix_cost {k : ℕ} (hk : 0 < k) (ht : 0 ≤ top) :
    ((outputs (modrow c hc k top) U.typed).read M).UB ⊥
      (Asymptotic.const M.U (scale G n b J.mass * (top * Packets.prefixRate K k))) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let f := fun a : ((Fin G → Fin n) → Vec K b) => fun i => modO k (flat a i)
  have hf : Coded f (modrow c hc k top) top := fun i =>
    ⟨hk.ne',le_rfl,fun a b he => congrFun he (i.2,i.1)⟩
  have h := (named_ub (L:=M.series) (U.typed.post f) ht).mono
    (coded_le U.typed f _ (L:=M) hf) le_rfl
  refine h.weaken (Asymptotic.const_le.mpr (le_of_eq ?_))
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fin,
    Nat.card_eq_fintype_card (α:=Fin G → Fin n),ModO.card,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow,Packets.prefixRate,sum_const,card_univ,Embeddings.card,
    nsmul_eq_mul,scale]
  push_cast
  ring

theorem zero_output (k : Λ → ℕ) (ω : ℝ) (credit : Λ → ℝ) :
    (packet c hc U k top ω credit).modular top 0 =
      outputs (modrow c hc 0 top) U.typed := by
  simp only [Packets.modular,packet,outputs]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  simp only [Test.tap]
  exact congrArg (fun z => Test.run (.tap z) top)
    (Tap.ext rfl (funext fun x => single U u j x) rfl)

theorem cold_ub [Profiles] (W : WindowPrice.System K) {X : Type} [Finite X] [Nonempty X]
    {A : Env X} {T : Test K A} {a : ℝ}
    (h : ∀ L : ScaledModel W.v₀ 0, (T.read L).UB ⊥ (Asymptotic.const L.U a)) :
    W.C.cost T ≤ a := by
  simpa only [W.C_transfer.cost_zero,zero_add] using
    (W.C_transfer.cost_le_of_ub (t:=T) (t':=0) (c:=a) fun L => by
      rw [Test.read_zero]; exact h L)

end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms prefix_cost
#print axioms zero_output
#print axioms cold_ub
