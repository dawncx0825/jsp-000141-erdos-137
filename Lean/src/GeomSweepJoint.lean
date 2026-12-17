import GeomSweepBudget
import UpPhaseUniform

/- One scalar multiplier shared by all marked packets. Its admissible
   deformation size is uniform in the zoom and in all extensions of
   the marked embedding. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite NumberField MvPolynomial
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {κ : ℝ} (hk : 0 < κ) [Fintype X] (v : InfinitePlace E)
  (n : ℕ)

abbrev Channels (D : Type) (n : ℕ) := Σ m : Mark G, Act G m D n
abbrev Domain := ∀ m : Mark G, disk G P g m hk v n

def phases (a : Domain G P g hk v n) (i : Channels G D n) := (a i.1).val i.2
def limits (i : Channels G D n) := panel G P g i.1 hk v n i.2
def nilPhase : Domain G P g hk v n := fun m => zero_disk G P g m hk v n

def compensation (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (a : Domain G P g hk v n) :=
  ∑ m, scalar G P g m hk v τ b (a m)

theorem compensation_limit (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) :
    PolyLimit (phases G P g hk v n) (compensation G P g hk v n τ b) := by
  have hz : Continuous (phases G P g hk v n) := by
    apply continuous_pi
    rintro ⟨m,i⟩
    have he : Continuous (coordinates G P g m hk v (n := n)) := continuous_subtype_val
    exact ((continuous_apply i).comp he).comp (continuous_apply m)
  refine (poly_closed hz).sum (f := fun m a => scalar G P g m hk v τ b (a m)) ?_
  intro m ε he
  obtain ⟨Q,hQ⟩ := scalar_limit G P g m hk v τ b n ε he
  refine ⟨rename (Sigma.mk m) Q, fun x => ?_⟩
  rw [eval_rename]
  exact hQ (x m)

omit [NumberField E] in
theorem extend_embedding :
    ∃ τ : AlgebraicClosure E →+* ℂ, τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding := by
  let : Algebra E ℂ := v.embedding.toAlgebra
  let τ : AlgebraicClosure E →ₐ[E] ℂ := IsAlgClosed.lift
  exact ⟨τ.toRingHom,RingHom.ext (fun x => τ.commutes x)⟩

variable [Nonempty X]

theorem joint_scalar [IsTotallyComplex E] {r : E} (hr : r^2 = 3) {ε : ℝ} (he : 0 < ε) :
    ∃ B η : ℝ, 0 < η ∧ ∀ b : ℕ, ∃ Q : MvPolynomial (Channels G D n) (𝓞 E),
      Q.constantCoeff = 0 ∧
      ∀ (τ : AlgebraicClosure E →+* ℂ), τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
      ∀ a : Domain G P g hk v n, ∀ δ : ℂ, ‖δ‖ ≤ η →
      let L := (compensation G P g hk v n τ b a).re + ε
      0 ≤ L + B ∧
        ‖1 + (1-δ)*eval₂Hom (v.embedding.comp (algebraMap (𝓞 E) E)) (phases G P g hk v n a) Q‖ ≤
          Real.exp L := by
  obtain ⟨σ,hσ⟩ := extend_embedding v
  choose B _ hB using fun m => uniform_scalar G P g m hk v n
  have hc (b : ℕ) (a : Domain G P g hk v n) :
      |(compensation G P g hk v n σ b a).re| ≤ ∑ m, B m := by
    rw [compensation,Complex.re_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => hB m b σ hσ (a m))
  obtain ⟨η,hη,h⟩ := PolyLimit.uniform_price (z := phases G P g hk v n)
    (nilPhase G P g hk v n) rfl _ (global_dense hr v.embedding)
    (limits G P g hk v n) (fun a i => (a i.1).property i.2) (∑ m, B m) he
  refine ⟨∑ m, B m,η,hη,fun b => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := h _ (compensation_limit G P g hk v n σ b)
    (by simp [compensation,nilPhase,scalar_zero]) (hc b)
  refine ⟨Q,hQ,fun τ hτ a δ hδ => ?_⟩
  have ht : compensation G P g hk v n τ b a = compensation G P g hk v n σ b a :=
    sum_congr rfl fun m _ => scalar_swap G P g m hk v σ τ b (a m) hσ hτ
  rw [ht]
  exact ⟨by linarith only [he,(abs_le.mp (hc b a)).1],hq a δ hδ⟩

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.joint_scalar
