import GeomLiveBill

/- The last noise seed is left uncentered. Its exact unit modulus
   supplies the terminal term, with no use of a mean estimate. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ)

def tipScale (p : Selected (pin G D m) n) :=
  √(Clock.p (G.mux P) g p.val (Fin.last (n+1)))

def startVector (x : ((G.mux P).grid g n).Assign b) : Vec (Selected (pin G D m) n) :=
  fun p => (tipScale G P g m p : ℂ) *
    τ (Device.lastValue (G.mux P) g x p)

omit [Fintype X] [Nonempty X] in
theorem tip_pos (p : Selected (pin G D m) n) :
    0 < Clock.p (G.mux P) g p.val (Fin.last (n+1)) :=
  div_pos ((G.mux P).win p.val.1).cut.I.mass_pos (bandAt _ _).pos

omit [Fintype X] [Nonempty X] in
theorem tip_squared (p : Selected (pin G D m) n) :
    tipScale G P g m p ^ 2 / 2 = finalCharge G P g p.val := by
  have ht : tail G P p.val.1 = 0 := by
    obtain ⟨i,hi⟩ := p.property
    change pin G D m i = p.val.1 at hi
    rw [← hi]
    rfl
  rw [tipScale,sq_sqrt (tip_pos G P g m p).le,Clock.p_last,finalCharge,ht,mul_zero,add_zero]

omit [Fintype X] [Nonempty X] in
theorem initial_energy (x : ((G.mux P).grid g n).Assign b) :
    energy (startVector G P g m τ b x) / 2 =
      ∑ p : Selected (pin G D m) n, finalCharge G P g p.val := by
  rw [energy,dot_bar,Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [startVector,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tipScale G P g m p from sqrt_nonneg _),
    Device.lastValue,Seed.norm_embedding_value,mul_one]
  exact tip_squared G P g m p

def markBill (x : ((G.mux P).grid g n).Assign b) :=
  energy (startVector G P g m τ b x) +
    ∑ q ∈ range (last (D ⊕ G.Col) n + 2), occupied G P g m hk v τ b x q

theorem mark_payment (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
    (n : ℕ) :
    (𝔼 x : ((G.mux P).grid g n).Assign b, markBill G P g m hk v τ b x) / 2 ≤
      markerDue G P g hk v n m := by
  simp only [markBill,expect_add_distrib,add_div]
  rw [expect_div,markerDue,add_comm]
  simp only [initial_energy,Fintype.expect_const]
  exact add_le_add (occupied_cost G P g m hk v τ b he n) le_rfl

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.mark_payment
