import UpChebPriceDebit
import UpChebPriceCharges
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}
namespace StageRun
variable (u : StageRun W A o Z G N s top R)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c

variable {δ : Type} [Fintype δ] (T : Finset (FinPlace E)) (d : δ → Band)
  (r' : δ → Parts X Y) (C ξ θ : ℝ)

def Settled (G : ℕ) :=
    ∃ T' : Finset (FinPlace E), Disjoint T T' ∧
    ∀ {Z : Type} [Fintype Z] {τ : ℕ} {W : WindowPrice.System E}
      {top : Option (Whole m k) → ℝ} {R : ℝ} (S : Signals (Whole m k) E X Y G)
      (b : ℕ → ℕ) [∀ n, NeZero (b n)]
      (u : ∀ j : Fin (τ+1), StageRun W A o Z G N (b j) top R),
      (∀ j, (u j).p.signals = S) →
      (∀ j, Nonempty ((u j).Budget C)) →
      (∀ j, Nonempty (OldLayout hζ V U fee D A d r' θ (u j).p)) →
      oldRate hζ V fee D S.pastMean - ξ ≤
        (𝔼 j, lossOn (Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L (u j).c) W T')

open Real
set_option maxHeartbeats 3200000 in
theorem settled (hT : baseSupport E a ⊆ T) (hξ : 0 < ξ) :
    ∀ᶠ G : ℕ in atTop, ∀ {δ : Type} [Fintype δ] (d : δ → Band) (r' : δ → Parts X Y),
      (∑ i, (d i).len) + Fintype.card δ * (log t + 3) ≤ (G:ℝ)^80 →
    ∀ᶠ θ : ℝ in atTop,
      Settled (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L T d r' C ξ θ G := by
  filter_upwards [physical_average (a:=a) (q:=q) (i:=i) (o:=o) hr hζ V U fee D A L C hξ]
    with G hg δ _ d r' hd
  filter_upwards [hg T hT d r' hd] with θ ht
  obtain ⟨T',hs,hpay⟩ := ht
  refine ⟨T',hs,?_⟩
  intro Z _ τ W top R S b _ u he hb hl
  apply hpay (Z:=Z)
  intro j
  obtain ⟨e⟩ := hb j
  have he' : S.pastMean = (u j).p.B.pastMean := by rw [← he j]; rfl
  obtain ⟨h₁,h₂⟩ := historic_debt hζ V U fee D A (u j).p e.height e.nonneg e.raw
  exact ⟨b j.val,inferInstance,(u j).p,(u j).c,(u j).d,_,_,_,_,e.F₁,rfl,he',e.full,rfl,
    e.hf₁,e.height,e.roof,e.floor,e.rows,hl j,h₁,h₂⟩

open Erdos137.Scalar.Frame.Cold.Prior
omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem cold_sum {τ : ℕ} {flags ε ξ : ℝ}
    (B : FinPlace E → ℝ) (c : Fin (τ+1) → FinPlace E → ℝ)
    (hb : (∑ v ∈ T, v.place.weight * B v) = flags)
    (hc : ∀ v ∈ T, (𝔼 j, c j v) ≤ B v + ε)
    (he : (∑ v ∈ T, v.place.weight) * ε ≤ ξ) :
    (𝔼 j, ∑ v ∈ T, v.place.weight * c j v) ≤ flags + ξ := by
  simp only [expect_sum_comm,← mul_expect]
  refine (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hc v hv)
    v.place.weight_pos.le).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hb]
  exact add_le_add le_rfl he

variable {T d r' C ξ θ}
set_option maxHeartbeats 3500000 in
omit [Fintype δ] in
theorem bills {gain₀ det₀ flags ε η ε' radius w err : ℝ} {l τ : ℕ}
    (value det bill : FinPlace E → ℝ)
    (hpaid : Paid (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L T
      (fun v => value v - det v - ε) radius C η w R l G)
    (hsettled : Settled (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L T d r' C ξ θ G)
    (hsupp : costSet E M 1 t ⊆ T)
    (hv : gain₀ ≤ ∑ v ∈ T, v.place.weight * value v)
    (hd : det₀ = ∑ v ∈ T, v.place.weight * det v)
    (hb : (∑ v ∈ T, v.place.weight * bill v) = flags)
    (hε : (∑ v ∈ T, v.place.weight) * ε' ≤ ξ)
    (herr : (∑ v ∈ T, v.place.weight) * (ε+η) + 3*ξ ≤ err)
    (S : Signals (Whole m k) E X Y G) (b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (res : ReserveSteps W τ T S.κ S.scale ξ b)
    (u : ∀ j : Fin (τ+1), StageRun W A o Z G N (b j) top R)
    (hS : ∀ j, (u j).p.signals = S)
    (hp : Pace o top R w)
    (hshift : ∀ j : Fin (τ+1), b j * (Carry.support T)^l ∣ b (j.val+res.a))
    (hlog : ∀ j : Fin (τ+1), log (b j) ≤ radius * (G:ℝ)^40)
    (hunit : ∀ j : Fin (τ+1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1)
    (home : ∀ j, Nonempty ((u j).Budget C))
    (inputs : ∀ j, Nonempty (u j).Input)
    (hl : ∀ j, Nonempty (OldLayout hζ V U fee D A d r' θ (u j).p))
    (hres : ∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val+res.a)) v)
    (hc : ∀ v ∈ T, (𝔼 j, cold (a:=a) (q:=q) (i:=i) hr L (u j) v) ≤ bill v + ε') :
    ∃ B : Bills hζ V fee D W S
      (fun j => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L (u j).c) b
      gain₀ det₀ flags err, B.T = T := by
  obtain ⟨T',hdis,hpay⟩ := hsettled
  refine ⟨⟨T,T',hdis,hsupp,fun _ => inferInstance,hunit,value,det,
    (fun j v => cold (a:=a) (q:=q) (i:=i) hr L (u j) v),ε,η,ξ,res,hv,hd,?_,
    cold_sum T bill _ hb hc hε,hpay S b u hS home hl,herr⟩,rfl⟩
  intro j v hv
  rw [hres j v hv]
  exact hpaid hp (hshift j) (hlog j) (u j) (home j).some (inputs j).some v hv
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.settled
#print axioms Erdos137.Price.StageRun.bills
