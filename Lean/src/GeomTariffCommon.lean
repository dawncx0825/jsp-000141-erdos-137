import GeomTariffPool
import GeomShared
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowPrice.Existence

/- Use OpenAI's WindowProtocol on the very same Gauss.Core that
   underlies the coupled empirical estimate. Adapted from OpenAI
   math d8a83e95 (Apache 2.0), OAI/NumberTheory/Beal/WindowPrice/Existence.lean. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Gauss NumberField Newton

theorem allProfiles : Profiles := by
  have := Cone.costs
  have := bose
  exact profiles

attribute [local instance] allProfiles

structure Common (E : Type) [Field E] [NumberField E] where
  S : Gauss.System (algebraMap E (AlgebraicClosure E))
  core : Core S
  Z : Zoom S
  protocol : Z.WindowProtocol
  P : WindowPrice.System E
  cold : P.C = (Pool.frame Z P.v₀).C
  warm : P.W = (Pool.frame Z P.v₀).W

theorem common (E : Type) [Field E] [NumberField E] : Nonempty (Common E) := by
  have := Cone.costs
  have := bose
  have := univBose
  have := Degree.penaltyTheory
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  obtain ⟨S,hc,hs⟩ := shared (algebraMap E (AlgebraicClosure E))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace E 2 := Classical.ofNonempty
  have h : Z.WindowProtocol := Z.sheet hs WindowPrice.sensorFormula
  obtain ⟨P,hP,hW,hv⟩ := WindowPrice.with_frame Z v.val h
  exact ⟨S,hc,Z,h,P,by rw [hv,hP],by rw [hv,hW]⟩

end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.common
