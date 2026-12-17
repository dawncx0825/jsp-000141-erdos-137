import GeomPainted
import GeomPairs

/- The Archimedean realization of the same polynomial recurrence.
   Inverting a seed represents its complex conjugate at every extension
   of the marked embedding. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField MvPolynomial
open scoped Classical ComplexConjugate

variable {K F X D I : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ}
    {c : I ↪ D} (P : Mux K A Unit D 1) (g : Factor)
    (e : K →+* F) (σ : K →+* ℂ) (τ : F →+* ℂ)
    {l : ℝ} (x : (P.grid g n).Assign l) (z : Option (Axes c n) → ℂ)

def conjugator (R : Type) [Field R] [NumberField R] [IsTotallyReal R] [Algebra R K]
    [IsGalois R K] (σ : K →+* ℂ) : K →+* K :=
  (selected_conjugation R σ).exists.choose.toRingEquiv.toRingHom

omit [NumberField K] in
theorem conjugator_eq (R : Type) [Field R] [NumberField R] [IsTotallyReal R] [Algebra R K]
    [IsGalois R K] (σ : K →+* ℂ) (a : K) : σ (conjugator R σ a) = conj (σ a) :=
  (selected_conjugation R σ).exists.choose_spec.eq a

namespace Device
variable (B : Device K c n)

def input (p : Socket c n q) :=
  σ (((P.grid g n).win p.val.1.val.1.val).x (x.1 ((P.grid g n).page p.val.1.val.1.val p.val.2))) +
    τ (Seed.value F (x.2 (tapAt c P g p.val.1 p.val.2)))

def digit (t : Socket c n q × Bool) : ℂ :=
  if t.2 then conj (input P g σ τ x t.1) else input P g σ τ x t.1

def observed (i : Selected c n) (j : ℕ) :=
  eval₂Hom τ z (B.node P g e x i j)

omit [NumberField K] in
theorem conjugate (he : τ.comp e = σ)
    (hf : ∀ a, σ (B.conj a) = conj (σ a)) (t : Socket c n q × Bool) :
    τ (B.localValue P g e x t) = digit P g σ τ x t := by
  have hh (a : K) : τ (e a) = σ a := RingHom.congr_fun he _
  rcases t with ⟨p,_|_⟩ <;>
    simp [localValue,twist,signSeed,digit,input,hh,hf,
      Complex.inv_eq_conj (Seed.norm_embedding_value F τ _)]

omit [NumberField K] in
theorem base_at (he : τ.comp e = σ) (p : Socket c n q) :
    τ (base P g e x p.val.1) = input P g σ τ x p := by
  have hh (a : K) : τ (e a) = σ a := RingHom.congr_fun he _
  have hj : p.val.1.val.2 = p.val.2.succ := Fin.ext p.property
  rw [base,hj,Fin.cases_succ]
  simp [letterAt,hh,input,tapAt]

omit [NumberField K] in
theorem end_observed (i : Selected c n) :
    B.observed P g e τ x z i (n+2) = τ (lastValue P g x i) := by
  rw [observed,node_tail,eval₂Hom_C]

omit [NumberField K] in
theorem move (he : τ.comp e = σ)
    (hf : ∀ a, σ (B.conj a) = conj (σ a)) (p : Live c n q) :
    B.observed P g e τ x z p.val.1 p.val.2.val = τ (base P g e x p) +
      (∑ j, eval₂Hom σ z (B.side q p j) * digit P g σ τ x j) +
      ∑ k, eval₂Hom σ z (B.wire q p k) * B.observed P g e τ x z k.val.1 (k.val.2.val+1) := by
  rw [observed,B.advance _ _ _ _ p]
  simp only [emit,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_map_hom,he,
    B.conjugate P g e σ τ x he hf,observed]

end Device

omit [NumberField K] in
theorem Echo.result (Y : Echo K c n) (B : Device K c n) (he : τ.comp e = σ)
    (hf : ∀ a, σ (B.conj a) = conj (σ a)) (i : Selected c n) :
    eval₂Hom τ z (Y.final B P g e x i) = B.observed P g e τ x z i 0 +
      ∑ q ∈ range (beginAt c i), ((∑ j, eval₂Hom σ z (Y.add q i j) * Device.digit P g σ τ x j) +
        ∑ k, eval₂Hom σ z (Y.send q i k) * B.observed P g e τ x z k.val.1 (k.val.2.val+1)) := by
  simp only [final,changeAt,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_map_hom,he,
    B.conjugate P g e σ τ x he hf,Device.observed]

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.conjugator_eq
#print axioms Erdos137.Relative.Multiplex.Clock.Device.move
#print axioms Erdos137.Relative.Multiplex.Clock.Echo.result
