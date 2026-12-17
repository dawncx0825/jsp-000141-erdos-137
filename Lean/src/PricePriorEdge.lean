import PricePriorSaving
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
  {I : Sector} {x : X → 𝓞 E} (hx : A.Typed I x) (v : FinPlace E) (D : Band) {H : ℝ}

theorem cold_marker (hh : 0 ≤ H) :
    WarmUB v 0 (Test.win (Win.marker I x hx) D H) 0 (I.mass * (D.len * H)) := by
  intro L
  rw [Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,Test.read_zero]
  simpa only [zero_mul,add_zero,Win.marker,Cut.full] using
    (Win.marker I x hx).read_ub_bot L (D:=D) hh le_rfl

theorem cold_extra (hh : 0 ≤ H) (G : ℕ) :
    WarmUB v 0 ((pad G).extra (Win.marker I x hx) D H) 0
      (I.mass * (2 * eps G * H)) := by
  have h := (cold_marker hx v ((pad G).left D) hh).add
    (cold_marker hx v ((pad G).right D) hh)
  rw [add_zero,((pad G).lengths D).1,((pad G).lengths D).2,
    show -log (pad G).z = eps G by simp [Calendar.pad]] at h
  rw [show I.mass * (2 * eps G * H) = I.mass * (eps G * H) + I.mass * (eps G * H) by ring]
  exact h

theorem cold_edge (B : Batch E A) (G : ℕ) (hh : 0 ≤ H) (ht : ∀ i j, B.top i j = H) :
    WarmUB v 0 (edgeTest B (pad G)) 0
      (B.ω * B.d * (B.J.N * (2 * eps G * H))) := by
  have h := WarmUB.sum (S:=univ) fun i _ => WarmUB.sum (S:=univ)
    fun j _ => cold_extra ((B.typed i).post (act (B.J.label j))) v (B.J.band j) hh G
  simp only [B.mass,sum_const_zero,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  simp only [edgeTest,ht]
  convert h using 1
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.cold_edge
