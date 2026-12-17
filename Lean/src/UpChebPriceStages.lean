import UpChebPriceGraph
import PriceActualBatch
import PriceExtension
namespace Erdos137.Up
open NumberField Module Filter Finset Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band Erdos137.Price Erdos137.Scalar.Frame
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
open Erdos364.Relative
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
  {r : 𝓞 F} (hr : r^2=3) (hF : finrank ℚ F = 2)
  (a : ℕ) (x : K) (i : FinitePlace K → Fin 12)
  {X M Z r₀ b k w : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {t : ℝ}

section
variable {α : Type} [Fintype α] {m : α → ℕ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (N : ℕ) (o : Option (Whole m k) → ℕ)
  (rows : ℕ → Whole m k → Coordinates (2*N) (Whole m k) → E)

/-- Sufficient construction goal. The eventual row threshold is independent of
the later denominator, graph and place data. The place set may be enlarged
before the common spacing parameter and the modulus shift are chosen. -/
def prepareStages : Prop :=
  ∀ leaves : ∀ j, LeafData hζ t X Z (V j) (fee j), ∀ᶠ l in atTop,
  ∀ (d : Whole m k → ℕ)
    (H : Coordinates (2*N) (Whole m k) → Coordinates (2*N) (Whole m k) → 𝓞 E),
    (∀ j, 0 < d j) → ∀ hi : ∀ j c, IsIntegral ℤ ((d j:E)*rows l j c),
    ∀ (P : Joint.Common E) (A : Arrangement hζ V U fee leaves) (η : ℝ), 0 < η →
    ∀ B : Finset (FinPlace E), ∃ T : Finset (FinPlace E), B ⊆ T ∧
      StageRun.GraphTrials (a:=a) (q:=x) (i:=i) (o:=o) (A:=A) hr P T η (rows l) d H hi
end

set_option quotPrecheck false
local notation "y₀" => algebraMap K E x
local notation "C₀" => family hζ hm hf hF X (markMatrix y₀) (mark_nonzero y₀)
local notation "act₀" => fun j (b : (C₀).J j) => baseEquiv hF (((C₀).slice j).label b)
local notation "n₀" => 2*(r₀*b)
local notation "h₀" => topRoot (E:=E) hr
variable {p : ((family hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x)))).Table} {Q : Boards hζ hm hf hF X Z}
  (d₀ : Display hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x)) r₀ b True p Q)
  (hw : 2*Z ≤ k*w) (ht : (X:ℝ) ≤ t) (hX : 9 ≤ X)
  (P : Frame.Layout (Z:=Z) (Y:=(X:ℝ)) (h:=fun j : Clusters hζ => j.val)
      (hm:=hm) (hf:=hf) (family hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x))) Q r₀ b w k t
      (Frame.mainMeter (2*(r₀*b)) (algebraMap F E (r:F))) (Frame.mainMeter_det (topRoot (E:=E) hr) (2*(r₀*b))))
local notation "V₀" => entry hζ hm hf C₀ (fun j => j.val) act₀ Q r₀ n₀ w k t
local notation "U₀" => exitRow hζ hm hf C₀ (fun j => j.val) act₀ Q r₀ n₀ w k t
local notation "o₀" => Frame.sequence (hu:=h₀) P
local notation "I₀" => Frame.Inputs C₀ r₀ n₀ k
local notation "det₀" => Frame.total (hu:=h₀) P

set_option maxHeartbeats 5000000 in
include hg hu d₀ hw ht hX in
theorem charges_of_stages
    (hfit : ∀ z : Fin 2 → K, z 0 ≠ 0 → z 1 = z 0*x →
      ∀ v, (mixedFlag a r hr x i v).Fits r v z)
    (s : Finset (FinitePlace K)) (fee : I₀ → ℝ)
    (h : prepareStages hr a x i hζ (t:=t) (X:=X) (Z:=Z) V₀ U₀ fee (r₀*b) o₀ (Frame.rows P)) :
    let : DecidableEq (Clusters hζ) := Classical.typeDecidableEq _
    prepareCharges hr a x i hζ (Y:=X) (Z:=Z) V₀ U₀ t fee (r₀*b) o₀ (Frame.rows P) det₀ s := by
  intro instClusters
  intro leaves z D X₀ hz hq B _ hb hy₀ ht₀
  have hx : 1 ≤ X := by omega
  have he := fun v : FinPlace E => roster_excess d₀ w k t ht
    (by exact_mod_cast hx) v (levelsFor_rows X t v.resPrime)
  obtain ⟨S,hS,X',hint,hval⟩ :=
    extend_lines hr a x i hfit hζ hm hg hu hx V₀ U₀ t n₀ hF z D X₀ he hz hq B hb hy₀ ht₀
  filter_upwards [h leaves] with l hl
  refine ⟨S,hS,?_⟩
  intro d H hd hi g Q₀ W A ε hε
  have unit : ∀ᶠ v : FinPlace E in cofinite, ∀ j, v.abv (d j) = 1 :=
    eventually_all.mpr fun j => Place.eventually_iff_fin.mp
      (Place.eventually_one (Nat.cast_ne_zero.mpr (hd j).ne' : (d j:E) ≠ 0))
  obtain ⟨S₁,hs₁⟩ := Frame.multiplier_support (hu:=h₀) P l act₀
  let S₂ := (eventually_cofinite.mp unit).toFinset
  obtain ⟨T,hT,hst⟩ := hl d H hd hi W A ε hε (S ∪ S₁ ∪ S₂)
  have h₁ : S ⊆ T := (subset_union_left.trans subset_union_left).trans hT
  have h₂ : S₁ ⊆ T := (subset_union_right.trans subset_union_left).trans hT
  have hu₀ (j : I₀) (v : FinPlace E) (hv : v ∉ T) : v.abv (d j) = 1 := by
    have hu' : v ∉ S₂ := fun h => hv (hT (mem_union_right _ h))
    simp only [S₂,Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] at hu'
    exact hu' j
  let σ := fun j => packet hζ 1 t ((V₀) j)
  have hd' := Frame.graphDet_metric (hu:=h₀) P l act₀ T (hs₁ T h₂) σ d hd hu₀ g Q₀ 1
  have hc := fun j τ u (h : 0 < u) => counted d₀ w k t ht τ h j
  refine StageRun.scheduled_trials (a:=a) (q:=x) (i:=i) (o:=o₀) (A:=A)
    hr W z (Frame.rows P l) d H hi hm hg hu (hb.trans (hS.trans h₁))
    (ht₀.trans (hS.trans h₁)) hε (hval T h₁) hd' ?_ ?_ (fun j τ u hu => (hc j τ u hu).1) hst
  · intro η hη v _
    refine ⟨(D v.resPrime).Q,(D v.resPrime).liftsQ,?_⟩
    refine Frame.actual_batch (hu:=h₀) d₀ hw ht P hg hu l z hz hq (fun _ => rfl) v hr
      (all_fits hr a x i hfit (fun j => (z j:E)) hz hq v) (X' v) (by exact_mod_cast hX)
      hη d (graphRows (Frame.rows P l) d H hi) Sum.inl Sum.inl_injective ?_ ?_
      A.m A.exit (fun j τ u hu => (hc j τ u hu).2) (fun j τ u hu => (hc j τ u hu).1) (hint v)
    · intro j
      change algebraMap (𝓞 E) E (d j) ≠ 0
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr (hd j).ne'
    · intro j c
      change (d j:E)*Frame.rows P l j c = algebraMap (𝓞 E) E (d j) * _
      rw [map_natCast]
  · intro j
    exact galRow_zero hζ hm _ _ _ _

end
end Erdos137.Up
#print axioms Erdos137.Up.charges_of_stages

namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

open Erdos364.Relative
def StageRoute : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois ℚ K] [IsTotallyComplex K] [IsTotallyReal F]
    [IsGalois F K] {r : 𝓞 F} (hr : r^2=3) (hF : finrank ℚ F = 2)
    (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    (s : Finset (FinitePlace K)),
    (∀ v : FinitePlace K, v ∉ s → v q ≤ 1) →
    (∀ x : Fin 2 → K, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag a r hr q i v).Fits r v x) →
    StableBase F a q i →
    ∀ (X : ℕ), 9 ≤ X → ∀ (ε : ℝ), 0 < ε →
    ∀ (c : Choice K X ε) [NeZero c.M]
      {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
      (ζ : E) (hζ : IsPrimitiveRoot ζ c.M), IntermediateField.adjoin K ({ζ} : Set E) = ⊤ →
    let : DecidableEq (Clusters hζ) := Classical.typeDecidableEq _
    let u := algebraMap F E (r:F)
    let y := algebraMap K E q
    let C := family hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y)
    let act := fun j (b : C.J j) => baseEquiv hF ((C.slice j).label b)
    ∀ k b z Z w : ℕ, 0 < k → 0 < 2*(c.r*b) → 0 < z → Z+1=2^z →
      32*(c.r*b) ≤ Z → 2*Z ≤ k*w →
      ∀ p, ∀ Q : Boards hζ c.prime c.far hF X Z,
        BuiltDisplay hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y) c.r b True p Q →
      ∀ t : ℝ, (X:ℝ) < t →
      let n := 2*(c.r*b)
      let S := sheet hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
        (smallLeaves (Bool × Cell X) Z)
      ∀ P : Frame.Layout (Z:=Z) (Y:=(X:ℝ)) (h:=fun i : Clusters hζ => i.val)
        (hm:=c.prime) (hf:=c.far) C Q c.r b w k t
        (Frame.mainMeter n u) (Frame.mainMeter_det (topRoot (E:=E) hr) n),
      let R := entry hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
      let W := exitRow hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
      prepareStages hr a q i hζ (X:=X) (Z:=Z) (t:=t) R W S.leaf (c.r*b) (Frame.sequence (hu:=topRoot (E:=E) hr) P)
        (Frame.rows P)

end
end Erdos137.Up
