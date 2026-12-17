import PricePriorInside
import OAI.NumberTheory.Beal.JetBounds.Frobenius
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X] {A : Env X}
  {I : Sector} {x : X → 𝓞 E} {v : FinPlace E} {κ H T : ℝ} {D B : Band}
  [IsGalois ℚ E] 

theorem old_profile (lower : Lower E) (hk : 0 < κ) (hu : v.abv (discr E) = 1)
    (hT : κ * log v.resPrime.val ≤ D.lo * T)
    (hc : ∀ r : ℝ, v.resPrime.val * r ∈ D → r ∈ B)
    {L : ScaledModel v κ} {W : World L.series} {z : W.Val (fun _ => 𝓞 E)}
    (hz : L.RealizesProfile W (.full I) (B.up 0 T) z) :
    L.RealizesProfile W (.full I) (D.lid 0 0 (κ * log v.resPrime.val))
      (OAI.NumberTheory.Beal.frob v • z) := by
  have hn := mul_nonneg hk.le (log_nonneg (prime_gt v.resPrime).le)
  have ht := nonneg_of_mul_nonneg_right (hn.trans hT) D.pos
  have hp : 0 < (v.resPrime.val:ℝ) := zero_lt_one.trans (prime_gt v.resPrime)
  refine (realizesProfile_frob_iff lower hk hu (D.window_lid ..) ?_).mp ?_
  · intro r hr
    by_cases hr' : r ∈ D
    · rw [D.lid_of_mem _ _ _ hr',zero_add,max_eq_right (div_nonneg hn hr.le),
        mul_div_cancel₀ _ hr.ne']
    rw [D.lid_of_notMem _ _ _ hr',mul_zero]
    exact hn
  refine hz.mono (B.window_up ..).toRadial ((D.window_lid ..).dilate hp).toRadial
    fun r hr => ?_
  by_cases hm : v.resPrime.val * r ∈ D
  · rw [D.lid_of_mem _ _ _ hm,zero_add,B.up_of_mem _ _ (hc _ hm)]
    exact max_le_max_left _ ((div_le_iff₀' (mul_pos hp hr)).mpr
      (hT.trans (mul_le_mul_of_nonneg_right hm.1 ht)))
  rw [D.lid_of_notMem _ _ _ hm]
  by_cases hb : r ∈ B
  · rw [B.up_of_mem _ _ hb]
    exact le_max_left ..
  rw [B.up_of_notMem _ _ hb]

omit [IsGalois ℚ E] in
theorem old_fee (w : Win E A) (L : ScaledModel v κ)
    (hH : κ * log v.resPrime.val ≤ D.lo * H) (hh : 0 ≤ H) :
    (w.read L D H 0).UB (w.read L D 0 (κ * log v.resPrime.val))
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * H - κ * log v.resPrime.val * D.width))) := by
  rw [sub_eq_add_neg,← neg_mul]
  refine w.read_ub_excess L ?_ (fun r _ => (by ring : _ = _).le)
  intro r hr
  rw [neg_div,← sub_eq_add_neg,sub_nonneg,div_le_iff₀' (D.mem_pos hr)]
  exact hH.trans (mul_le_mul_of_nonneg_right hr.1 hh)

end
end Erdos137.Price
#print axioms Erdos137.Price.old_profile
#print axioms Erdos137.Price.old_fee
