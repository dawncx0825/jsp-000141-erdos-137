import PricePriorFoot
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
  (p : Assembly P A G N) {J β : Type} [Fintype J] [Fintype β]
  {c : J → Cut} {x : J → p.signals.S → β → 𝓞 E} (hx : ∀ i,p.signals.env.Typed (c i).I (x i))
  (d : J → ℝ) {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)

set_option maxHeartbeats 1300000 in
omit [IsTotallyComplex E] in
theorem footing_le {Q : Type} [Finite Q] (g : p.Y₁ → Q)
    (hy : Read.tap (up p.T) (fun _ => g) ≤ p.U₁.read L)
    (hc : ∀ u w : p.signals.S, p.xmod u.1 = p.xmod w.1 → g u.2 = g w.2 →
      ∀ i j, modO N (x i u j) = modO N (x i w j)) :
    (footing hx d p.T N).read L ≤ (p.aux (basal hx d)).read L := by
  rw [footing,Test.read_add]
  refine sup_le (Read.le_iff.mpr fun _ _ hz => (p.aux_seen hz).2.2) ?_
  rw [Test.read_sum]
  refine Finset.sup_le fun i _ => Read.le_iff.mpr fun W z hz => ?_
  have ha := hz.assigns
  obtain ⟨hx',hy',_⟩ := p.aux_seen hz
  have hv := hx'.pair (World.sees_tap.mp (hy'.mono hy)).2
  refine (stamp_iff (hx i) ha _ _).mpr fun j => ?_
  have hmod : W.At (up p.T) (fun n y => modO N (x i (z n y) j)) := by
    refine hv.of_factors (.of_forall fun n a b h => ?_)
    exact hc (z n a) (z n b) (congrArg Prod.fst h) (congrArg Prod.snd h) i j
  have ht : W.Typed (c i).I (fun n y => x i (z n y) j) := ha.typed (.of_forall fun _ => (hx i).post (fun r => r j))
  have h₀ := ha.zero.map (fun _ a => x i a j)
  have ht' : W.HasTapMod (.full (c i).I) p.T N (fun n y => x i (z n y) j) := by
    rw [World.hasTapMod_iff_mod (c:=.full (c i).I) ht h₀]
    simp only [Cut.full,Probe.mask_self]
    exact World.has_tap.mpr ⟨ht.map _,hmod⟩
  exact ht'.change ht (c i).le
end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.footing_le
