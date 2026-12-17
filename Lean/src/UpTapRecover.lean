import UpTapRead
/- Basis inversion at zero scale, adapted from OpenAI math d8a83e95,
   NeutralSubstitution/RowRealization.lean, Apache-2.0. -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

variable {y : I → W.Val (fun _ => 𝓞 K)} [L.WindowLaws]
theorem recover [DecidableEq I] (hk : κ = 0) (b : Module.Basis I K (I → K))
    (hy : ∀ i, realizes W c D t (b i) y) (k : I) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [realizes,zero_mul,Band.lid_zero] at hy
  let a i := b.repr (Pi.single k 1) i
  refine ScaledModel.RealizesProfile.linearCombination univ (fun i => a i / (clear (b i)).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    _ = ∑ l, (Pi.single k 1 : I → K) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      refine sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : I → K) l := by
        simpa [Finset.sum_apply,a] using congrFun (b.sum_repr (Pi.single k 1)) l
      rw [← ha,sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have hd : ((clear (b i)).d : K) ≠ 0 := by exact_mod_cast (clear (b i)).ne
      rw [clear_eq,← mul_sum]
      field_simp

theorem recover_matrix [DecidableEq I] (hk : κ = 0) (M : Matrix I I K)
    (hd : M.det ≠ 0) (hy : ∀ i, realizes W c D t (M i) y) (k : I) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hd)
  apply recover hk b _ k
  simpa only [b,coe_basisOfPiSpaceOfLinearIndependent,Matrix.row] using hy

end
end Erdos137.Taps
#print axioms Erdos137.Taps.recover_matrix
