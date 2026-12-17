import ScalarFrameOutputWidth
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Real (log exp)
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h w : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype Z] (b : Module.Basis Z ℤ (𝓞 K))
    [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t)

/-- Both rates keep the actual reciprocal widths. The second one keeps the
sign of the single-window correction. -/
def accumulated (r : Sector → Band → ℝ) :=
  ∑ i, r (S (u.key i)) (u.bands i)

def additional (S : ι → Sector) (r : Sector → Band → ℝ) :=
  ∑ j, ∑ i, ∑ k, r (S j) (a.tiles.B j i k)

theorem accumulated_append (r : Sector → Band → ℝ) :
    accumulated (append u a) r = accumulated u r + additional a S r := by
  change ∑ i : Tags (U:=u.U) a.s a.tiles, r (S (Alphabet.index a.s a.tiles u.key i))
    (intervals a.s a.tiles u.bands i) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [Fintype.sum_sigma]
  rfl

def density (J : Sector) (D : Band) := J.mass * D.width
def correction (J : Sector) (D : Band) := density J D * WindowPrice.psi (D.lo/D.hi)

theorem density_nonneg : 0 ≤ accumulated u density :=
  sum_nonneg fun _ _ => mul_nonneg (Sector.mass_pos _).le (Band.width_pos _).le

theorem loss_bound :
    surcharge u a ≤ accumulated u density * (a.κ * log a.v.resPrime.val) := by
  rw [accumulated,Finset.sum_mul]
  let tr := tracks a.s S u.f u.typed u.key u.act u.bands u.top
  refine sum_le_sum fun i _ => ?_
  have hm := Track.mult_le (v:=a.v) (tr i) ((a.s (u.key i)).factor_conj_dvd (u.act i))
  change (S (u.key i)).mass * (tilt a.v a.κ (tr i).mult * (u.bands i).width) ≤
    (S (u.key i)).mass * (u.bands i).width * _
  rw [mul_assoc (S (u.key i)).mass (u.bands i).width, mul_comm (u.bands i).width]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm a.pos.le)
      (u.bands i).width_pos.le) (S _).mass_pos.le

theorem old_bound (hw : size b u ≤ w) :
    oldFee u a ≤ a.κ * ((accumulated u correction +
      accumulated u density * (w + archLoss b + log 2 / 2)) / a.v.place.weight) := by
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ a.v.place.weight_pos.le)
    a.pos.le
  rw [Track.archive,map_sum,accumulated,accumulated,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let tr := tracks a.s S u.f u.typed u.key u.act u.bands u.top i
  have hr := marker_rms tr.typed
    (add_nonneg ((size_nonneg b u).trans hw) (archLoss_nonneg b))
    (fun σ x => (arch b u (u.key i) (σ.comp (u.act i : K →+* K)) x).trans
      (Real.exp_le_exp.mpr (add_le_add hw le_rfl)))
  simp only [Track.old,mark,Test.win,Test.fee_run,Cmd.fee,correction]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hr)
    (mul_nonneg tr.sector.mass_pos.le tr.band.width_pos.le)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms accumulated_append
#print axioms loss_bound
#print axioms old_bound
