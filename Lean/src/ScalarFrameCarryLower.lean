import ScalarFramePriorJourney
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section



open Jets
variable {K P X Q : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series} {n : ℕ}
  {e h h' : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T : Finset P} {J : Sector} {H H' : Q → ℝ} {U : Finset Q}
  {x : Q → P → X → Vec K n}

theorem branch_lower {z : P → Fin n → Observation W} {y : Observation W}
    (b : Branch W e weight I z h d T J y) (hv : h' ≤ h) :
    Branch W e weight I z h' d T J y := by
  have hl (m : ℕ) : levelTop h' m ≤ levelTop h m :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  induction b with
  | leaf l i hw => exact .leaf l i hw
  | gate a he hd _ _ ht hc ih ik => exact .gate a he hd ih ik ht (hc.mono (hl _))
  | add _ _ ih ik => exact .add ih ik
  | smul _ r ih => exact .smul ih r
  | tap ht => exact .tap (ht.mono (hl _))

theorem term_lower {z : P → Data W K n} {y : Data W K n}
    {D : Circuit K P n e weight I d T J} (t : Term W z h D y) (hv : h' ≤ h) :
    Term W z h' D y := by
  induction D generalizing y with
  | leaf => exact t
  | @gate d T T' a he hd C D M ih ik =>
    obtain ⟨u,w,hu,hw,ht,hz,hc⟩ := t
    have hl : levelTop h' d ≤ levelTop h d := mul_le_mul_of_nonneg_left hv (by positivity)
    exact ⟨u,w,ih hu,ik hw,ht,hz,fun j => (hc j).mono hl⟩

/-- Forget excess depth of a realised circuit without changing its auxiliary
tests, price, input alphabet or output. The nonpositive scale uses the tap at
the existing floor, with no extra charge. -/
def lowerFleet (f : Fleet A x e H weight I d T J U)
    (hn : ∀ q ∈ U, 0 ≤ H' q) (hle : ∀ q ∈ U, H' q ≤ H q) :
    Fleet A x e H' weight I d T J U where
  work := f.work
  flat := f.flat
  out := f.out
  typed := f.typed
  ok := by
    intro v κ L W z α hz q hq i
    rcases le_total 0 α with ha|ha
    · exact branch_lower (f.ok L W z hz q hq i) (mul_le_mul_of_nonneg_left (hle q hq) ha)
    have ht : W.Typed J (fun j w => f.out q (z j w) i) :=
      (hz.assigns.typed (.of_forall fun _ => f.typed q)).map (fun _ r => r i)
    have hf : W.At 0 (fun j w => f.out q (z j w) i) :=
      hz.assigns.zero.map (fun _ r => f.out q r i)
    have hα : levelTop (α*H' q) d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg ha (hn q hq))
    exact .tap (World.hasTapMod_of_at ht hf hf (fun r _ => by simpa using hα))

theorem lower_verified {f : Fleet A x e H weight I d T J U}
    {C : Q → Circuit K P n e weight I d T J} (hv : Verified f C)
    (hn : ∀ q ∈ U, 0 ≤ H' q) (hle : ∀ q ∈ U, H' q ≤ H q) :
    Verified (lowerFleet f hn hle) C := by
  intro v κ L W z hz q hq
  exact term_lower (hv L W z hz q hq) (hle q hq)

theorem lower_page [Fintype Q] (f : Fleet A x e H weight I d T J univ)
    (hn : ∀ q ∈ univ, 0 ≤ H' q) (hle : ∀ q ∈ univ, H' q ≤ H q)
    (M : Test K A) (b : ℝ) :
    page (lowerFleet f hn hle) M b = page f M b := rfl


end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Carry
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.branch_lower
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.term_lower
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.lowerFleet
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.lower_verified
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.lower_page
