import PricePriorAssembly
import PriceGround
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
namespace Assembly
variable {hζ V U fee D A} {P : WindowPrice.System E} {N : ℕ} [NeZero N]
  (p : Assembly P A G N)

abbrev Labels := (p.B.J × I) × Fin (batch G)
def xmod (z : p.Y.Y) (i : p.Labels) :=
  modO N (Prior.flat (Prior.vector p.F (p.Y.proj z)) i)

variable {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series}

omit [IsTotallyComplex E] in
theorem xmod_at {z : W.Val (fun _ => p.Y.Y)}
    (hz : W.Sees ((primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T).read L) z) :
    W.At (up p.T) (fun i w => p.xmod (z i w)) := by
  have hh : W.Sees ((rawPrefix p.B p.F p.Y N p.T).read L) z :=
    (World.sees_sup.mp (by rw [← Test.read_add]; exact hz)).2
  rw [← raw_tray,Test.read_pull] at hh
  have h := ((World.sees_comap (.of_forall fun _ => p.Y.loc)).mp hh).2
  exact (World.sees_tap.mp (h.mono (Prior.prefix_le ((Prior.vector_typed p.F).post Prior.flat)))).2

omit [IsTotallyComplex E] in
theorem aux_seen {Q₁ : Test E p.signals.env} {z : W.Val (fun _ => p.signals.S)}
    (hz : W.Sees ((p.aux Q₁).read L) z) :
    W.At (up p.T) (fun i w => p.xmod (z i w).1) ∧
      W.Sees (p.U₁.read L) (fun i w => (z i w).2) ∧ W.Sees (Q₁.read L) z := by
  let Q' : Test E ((loaded p.B p.F p.Y p.flatY).env.prod p.A₁) := Q₁
  change W.Sees ((withSide p.U₁ Q'
    (primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T)).read L) z at hz
  rw [withSide,Test.read_add,Test.read_add,Test.read_pull,Test.read_pull] at hz
  obtain ⟨h1,h2⟩ := World.sees_sup.mp hz
  obtain ⟨h3,h4⟩ := World.sees_sup.mp h2
  exact ⟨p.xmod_at ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h1).2,
    ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp h3).2,h4⟩
end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.aux_seen
