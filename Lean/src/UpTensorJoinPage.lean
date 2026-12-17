import UpTensorJoinRows
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
variable (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (U : Page K ((Fin G → Fin n)) b J) (M : Fin G → Factor K n) (d : ((Fin G → Fin n)) → ℝ)
variable (k : Λ → ℕ) (top ω : ℝ) (credit : Λ → ℝ)
attribute [local instance] Erdos137.Calibration.pageFintype

def scale (G n b : ℕ) (ω : ℝ) := b * (Fintype.card (Fin G → Fin n):ℝ) * ω

abbrev packet : Packets K Λ G n b where
  Y := U.Ω
  A := U.env
  c := c
  Φ := form U
  typed := typed c hc U
  T := fun l => U.marker + outputs (modrow c hc (k l) top) U.typed
  ω := ω
  base := fun l => U.base / scale G n b ω + credit l

theorem shape (l : Λ) :
    (packet c hc U k top ω credit).T l =
      U.marker + (packet c hc U k top ω credit).modular top (k l) := by
  simp only [Packets.modular,packet,outputs]
  rw [Fintype.sum_prod_type]
  refine congrArg (_ + ·) (sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_)
  simp only [Test.tap]
  exact congrArg (fun z => Test.run (.tap z) top)
    (Tap.ext rfl (funext fun x => (single U u j x).symm) rfl)

def together (l : Λ) :=
  Sum.elim (modrow c hc (k l) top) (row (G:=G) (n:=n) c hc M d)

theorem packed [IsGalois ℚ K] [Profiles] (l : Λ) :
    U.marker + outputs (together c hc M d k top l) U.typed =
      pack (m:=fun _ : Fin G => n) M c (form U) (typed c hc U)
        ((packet c hc U k top ω credit).T l) d := by
  unfold together outputs pack batch
  rw [Fintype.sum_sum_type,← add_assoc]
  simp only [packet,outputs,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type]
  rfl

variable [IsGalois ℚ K] [Profiles] (W : WindowPrice.System K)

theorem price (l : Λ) :
    let A := packet c hc U k top ω credit
    measured (m:=fun _ : Fin G => n) M A.c A.Φ A.typed (A.T l) W A.ω (A.base l) d =
      U.net W (together c hc M d k top l) / scale G n b ω - credit l := by
  unfold measured Page.net
  rw [packed c hc U M d k top ω credit l,sub_div,sub_sub]
  rfl
end
end Erdos137.Calibration.Edge.Joint
#print axioms Erdos137.Calibration.Edge.Joint.shape
#print axioms Erdos137.Calibration.Edge.Joint.price
