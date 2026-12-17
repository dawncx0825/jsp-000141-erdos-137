import ScalarFramePriorPrefix
import UpTensorFreshAssembly
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {K Q X P Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Z] [Fintype Q] {A : Env X}
  {n d : ℕ} {J : Sector} {weight : P → ℝ} {I : P → Fin n → Sector}
  {T : Finset P} {H : Q → ℝ} {e ℓ ht : ℝ}
  {x : Q → P → X → Vec K n}

structure Factory (K : Type) [Field K] (Z Q : Type) [Fintype Z] (n : ℕ)
    (e : ℝ) (H : Q → ℝ) (weight : P → ℝ) (I : P → Fin n → Sector)
    (d : ℕ) (T : Finset P) (J : Sector) where
  b : Module.Basis Z ℤ (𝓞 K)
  D : Q → Circuit K P n e weight I d T J
  ℓ : ℝ
  pos : ∀ q, 0 ≤ H q
  slack : 0 ≤ ℓ

namespace Factory
variable (F : Factory K Z Q n e H weight I d T J)
  (hx : ∀ q l i, A.Typed (I l i) (fun u => x q l u i))

def size (x : Q → P → X → Vec K n) (q : Q) :=
  (F.D q).width F.b (fun l => radius F.b (x q l)) F.ℓ

def allowance (x : Q → P → X → Vec K n) :=
  ∑ q, (gateCount (F.D q):ℝ) * rate (Nat.card (Fin n × Z))
    (levelTop (H q) (d+T.card)) (F.size x q) F.ℓ

def run : Fleet A x e H weight I d T J univ :=
  (Verified.assemble_separated F.b F.D hx F.pos F.slack (fun q l => radius F.b (x q l))
    (fun _ _ => radius_nonneg ..) (fun q l => Shadow.fits F.b (x q l)) univ).choose

theorem spec : Robust (F.run hx).work ∧ Verified (F.run hx) F.D ∧
    (F.run hx).work.err ≤ F.allowance x ∧
    ∀ q ∈ univ, ∀ t i, Within F.b (F.size x q) ((F.run hx).out q t i) :=
  (Verified.assemble_separated F.b F.D hx F.pos F.slack (fun q l => radius F.b (x q l))
    (fun _ _ => radius_nonneg ..) (fun q l => Shadow.fits F.b (x q l)) univ).choose_spec.2

/-- The selected assembly keeps its coordinate decomposition. -/
theorem separated [Nonempty Q] (hT : 1 < T.card) : Separated (F.run hx).out :=
  (Verified.assemble_separated F.b F.D hx F.pos F.slack (fun q l => radius F.b (x q l))
    (fun _ _ => radius_nonneg ..) (fun q l => Shadow.fits F.b (x q l)) univ).choose_spec.1
    inferInstance hT

variable {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}
  {y : Q → P → X × Y → Vec K n}
  (hy : ∀ q l i, (A.prod N).Typed (I l i) (fun u => y q l u i))

theorem twins (h : ∀ q, ht ≤ levelTop (H q) d) :
    Twins (F.run hx) (F.run hy) F.D ht :=
  ⟨(F.spec hx).1,(F.spec hy).1,(F.spec hx).2.1,(F.spec hy).2.1,hx,hy,F.pos,h⟩
end Factory

end
end Erdos137.Scalar.Frame.Cold.Prior

#print axioms Erdos137.Scalar.Frame.Cold.Prior.Factory.separated
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Factory.spec
