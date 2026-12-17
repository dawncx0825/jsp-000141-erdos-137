import UpTapBundle
/- The additive estimate follows OpenAI math d8a83e95, NeutralSubstitution/Gap
   and Erdos364.Relative.Neutral.increment. The set of admissible tests
   may now depend on the prime and serve any finite collection of blocks. -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos364.Relative
open NeutralSubstitution (prime_log_pos)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (P : WindowPrice.System K) (ok : Nat.Primes → Test K A → Prop)

def Cheap (u : Test K A) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ v : FinPlace K, v.abv (discr K) = 1 →
    R ≤ log v.resPrime.val → ∀ U, ok v.resPrime U → ∀ T : Test K A,
    P.C.cost (T + U + u) ≤ P.C.cost (T + U) + ε / log v.resPrime.val

variable {P ok}
theorem Cheap.zero : Cheap P ok 0 := by
  intro ε he
  refine ⟨0,fun v _ _ _ _ _ => ?_⟩
  rw [add_zero]
  exact le_add_of_nonneg_right (div_nonneg he.le (prime_log_pos _).le)

theorem Cheap.add {x y : Test K A} (hx : Cheap P ok x) (hy : Cheap P ok y) :
    Cheap P ok (x+y) := by
  intro ε he
  obtain ⟨R,hx⟩ := hx _ (half_pos he)
  obtain ⟨M,hy⟩ := hy _ (half_pos he)
  refine ⟨max R M,fun v hv hp U hu T => ?_⟩
  have h₁ := hx v hv ((le_max_left ..).trans hp) U hu T
  have h₂ := hy v hv ((le_max_right ..).trans hp) U hu (T+x)
  rw [add_right_comm T x] at h₂
  rw [← add_assoc]
  linear_combination h₁+h₂

theorem Cheap.sum (f : I → Test K A) (h : ∀ i, Cheap P ok (f i)) :
    Cheap P ok (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Cheap.add) Cheap.zero fun i _ => h i

variable (P ok) [Profiles] [IsGalois ℚ K] [JetAPI K]
namespace Bundle
variable (Y : Bundle K I A)

def supplied (p : Nat.Primes) (U : Test K A) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (D : Gal(K/ℚ) → J → Band),
    (∀ σ, Neutral.OrbitCover (Fintype.card Gal(K/ℚ)) p (D σ)) ∧
    ∀ L : ScaledModel P.v₀ 0, ∀ k, Neutral.HasWindows Y.cut L D Y.top (Y.arg k).x U

theorem low_cost (h : ∀ p U, ok p U → Y.supplied P p U) :
    Cheap P ok (Y.taps 0) := by
  unfold taps
  apply Cheap.sum
  intro i ε he
  obtain ⟨R,hR⟩ := Neutral.increment Y.cut P (Y.arg i).typed Y.pos he
  refine ⟨R, fun v hv hp U hu T => ?_⟩
  obtain ⟨J,inst,D,hc,hw⟩ := h v.resPrime U hu
  rw [sub_zero]
  apply hR hv hp (D:=D) hc
  intro L W a ha σ j
  rw [Test.read_add, World.sees_sup] at ha
  exact hw L i W a ha.2 σ j

end Bundle
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Cheap.add
#print axioms Erdos137.Taps.Bundle.low_cost
