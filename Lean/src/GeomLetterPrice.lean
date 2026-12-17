import GeomNoiseCost
import GeomSeed
import GeomTriangular

/- Specialization to the seed alphabet of the power probes. The same
   nominal charge works for every extension of the chosen embedding. -/
noncomputable section
namespace Erdos137.Relative.Joint.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice NumberField Finset Hermite
open scoped Classical BigOperators
variable {E F : Type} [Field E] [NumberField E] [Field F] [CharZero F] [IsAlgClosed F]
  {X : Type} {A : Env X} [Finite X] [Nonempty X] (B : Batch E A) {κ : ℝ}
  {b : ℝ} [Fintype (Seed b)]

def signalMean (i : Fin B.d) (j : Fin B.J.N) :=
  letI := Fintype.ofFinite X
  𝔼 x : X, B.J.label j (B.signal i x : E)

def center (b : ℝ) (i : Fin B.d) (j : Fin B.J.N) :=
  B.signalMean i j + (Nat.card (Seed b) : E)⁻¹

omit [Nonempty X] in
theorem center_image (i : Fin B.d) (j : Fin B.J.N) (σ : E →+* ℂ) (τ : F →+* ℂ)
    (x : X) (u : Seed b) :
    B.J.centered σ (B.signal i) x j + Noise.center (fun t : Seed b => τ (Seed.value F t)) u =
    σ (B.J.label j (B.signal i x : E)) + τ (Seed.value F u) - σ (B.center b i j) := by
  let : Fintype X := Fintype.ofFinite X
  have he : σ (B.signalMean i j) = 𝔼 y : X, σ (B.J.label j (B.signal i y : E)) := by
    simp [signalMean,expect,NNRat.smul_def]
  rw [Noise.seed_center,center,map_add,he,map_inv₀,map_natCast,map_sub,map_inv₀,map_natCast]
  dsimp only [Pieces.centered]
  ring

def seedPrice (hk : 0 < κ) (b : ℝ) [Fintype (Seed b)] (i : Fin B.d)
    (v : InfinitePlace E) (τ : F →+* ℂ) :=
  B.realized hk i v (fun _ (t : Seed b) => τ (Seed.value F t))

theorem seed_price_le (hk : 0 < κ) (i : Fin B.d) (v : InfinitePlace E)
    (τ : F →+* ℂ) :
    B.seedPrice hk b i v τ ≤ B.nodePrice hk i v.embedding :=
  B.realized_le hk i v _ (fun _ _ => Seed.norm_embedding_value F τ _)

theorem seed_cost (hk : 0 < κ) (hb : B.Admissible)
    (τ : Fin B.d → InfinitePlace E → F →+* ℂ) :
    B.ω * (∑ i, 𝔼 σ : E →+* ℂ,
      B.seedPrice hk b i (InfinitePlace.mk σ) (τ i (InfinitePlace.mk σ))) ≤
      B.cost κ Erdos137.Up.loose :=
  B.realized_cost hk hb (fun i v _ (t : Seed b) => τ i v (Seed.value F t))
    (fun i v _ t => Seed.norm_embedding_value F (τ i v) t)

end Erdos137.Relative.Joint.Batch
#print axioms Erdos137.Relative.Joint.Batch.center_image
#print axioms Erdos137.Relative.Joint.Batch.seed_cost
