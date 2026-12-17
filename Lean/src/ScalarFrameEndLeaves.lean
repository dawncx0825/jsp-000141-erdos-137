import UpTensorJoinMarks
import OAI.NumberTheory.Beal.WindowPrice.Local

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet Profile
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

open Real (log)
variable [Fintype ι] (u : Tape K ι S t) (M : ScaledModel v κ)

def Tape.leaves (r : ℝ) : Read M.series (fun _ => u.A) :=
  univ.sup fun j => Read.tap (up r) (fun _ => u.f j)

def Tape.entropy : ℝ :=
  ∑ j, (S j).mass * log (Set.range (u.f j)).ncard

def Tape.length : ℝ :=
  ∑ i, (S (u.key i)).mass * (u.bands i).len

theorem Tape.leaves_at {z : W.Val (fun _ => u.X)} (hz : W.Sees (u.leaves L h) z)
    (j : ι) : W.At (up h) (fun i w => u.f j (z i w)) :=
  (World.sees_tap.mp ((World.sees_finset_sup.mp hz).2 j (mem_univ j))).2

theorem Tape.leaves_bound (hh : 0 ≤ h) :
    (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h * u.entropy)) := by
  simp only [leaves,entropy,Finset.mul_sum,map_sum]
  refine Read.UB.mono (Read.ub_finset_sup (S:=fun _ => ⊥) ?_) le_rfl (Finset.sup_le fun _ _ => le_rfl)
  intro j _
  rw [← mul_assoc,mul_comm h]
  simpa only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hh,Sector.width_const,
    Asymptotic.mk_const] using
    Read.tap_ub (A:=fun _ => u.A) (L:=M.series) (up h) 0 (.of_forall fun _ => u.typed j)

omit [Fintype ι] in
theorem Tape.marks_bound [M.WindowLaws] (hh : ∀ i, h ≤ u.top i) :
    (u.marks.read M).UB
      (univ.sup fun i => Read.tap (up h) (fun _ x => u.act i • u.f (u.key i) x))
      (Asymptotic.const M.U (capacity S u.key u.bands u.top - h*u.length)) := by
  simp only [marks,Test.read_sum,length,capacity,Finset.mul_sum,← Finset.sum_sub_distrib,map_sum]
  refine Read.ub_finset_sup fun i _ => ?_
  let w := Win.marker _ _ ((u.typed (u.key i)).post (fun z => u.act i • z))
  rw [Prior.mark,Test.read_win,Win.slope_one (w:=w) rfl,
    show (S (u.key i)).mass * u.top i * (u.bands i).len -
      h * ((S (u.key i)).mass * (u.bands i).len) =
      (S (u.key i)).mass * (u.bands i).len * (u.top i - h) by ring]
  exact (w.read_ub M (D:=u.bands i) (s:=0) (hh i)).mono le_rfl (w.read_le_tap M le_rfl)

theorem Tape.reduced [M.WindowLaws] {R : ℝ} (hu : ∀ i, h ≤ u.top i)
    (hc : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h*R))) :
    (u.marks.read M ⊔ u.leaves M h).UB ⊥
      (Asymptotic.const M.U (capacity S u.key u.bands u.top + h*(R-u.length))) := by
  have hb : (u.marks.read M).UB (u.leaves M h)
      (Asymptotic.const M.U (capacity S u.key u.bands u.top - h*u.length)) := by
    refine (u.marks_bound M hu).mono le_rfl (Finset.sup_le fun i _ => Read.le_iff.mpr ?_)
    intro V z hz
    exact World.sees_tap.mpr ⟨hz.assigns,(u.leaves_at hz (u.key i)).map (fun _ z => u.act i • z)⟩
  have hr := hb.sup_right (u.leaves M h)
  rw [sup_idem] at hr
  rw [show capacity S u.key u.bands u.top + h*(R-u.length) =
    capacity S u.key u.bands u.top - h*u.length + h*R by ring, map_add]
  exact hr.trans hc

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms Tape.reduced
